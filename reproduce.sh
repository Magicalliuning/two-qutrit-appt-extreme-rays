#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"

mkdir -p "$ROOT/bin" "$ROOT/logs"

export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export RAYON_NUM_THREADS=1
export PYTHONHASHSEED=0

PY="${PYTHON:-python3}"
CC_BIN="${CC:-clang}"
REBUILD_TREE=0
WITH_V1_Z2=0

for arg in "$@"; do
  case "$arg" in
    --rebuild-tree) REBUILD_TREE=1 ;;
    --with-v1-z2) WITH_V1_Z2=1 ;;
    *) echo "Usage: $0 [--rebuild-tree] [--with-v1-z2]" >&2; exit 1 ;;
  esac
done

echo "=== [0/9] Toolchain & Mandatory SHA-256 Verification (CORE + AUDIT) ==="
"$PY" --version
"$CC_BIN" --version | head -n 1
for manifest in CORE_SHA256SUMS.txt AUDIT_SHA256SUMS.txt; do
  if [[ ! -f "$ROOT/code/$manifest" ]]; then
    echo "ERROR: missing $ROOT/code/$manifest" >&2
    exit 1
  fi
  (cd "$ROOT/code" && shasum -a 256 -c "$manifest")
done

echo ""
echo "=== [1/9] verify_z4_and_all8.py (exact Fraction) ==="
"$PY" -B "$ROOT/code/verify_z4_and_all8.py" | tee "$ROOT/logs/verify_z4_and_all8.log"

echo ""
echo "=== [2/9] certify_bezout_z567.py (exact Fraction + 3 tamper tests) ==="
"$PY" -B "$ROOT/code/certify_bezout_z567.py" | tee "$ROOT/logs/certify_bezout_z567.log"

echo ""
echo "=== [3/9] audit_supplements.py (Sylvester minors, Prop 4, Thm 3 brackets, v1 rounding) ==="
if [[ "$WITH_V1_Z2" -eq 1 ]]; then
  "$PY" -B "$ROOT/code/audit_supplements.py" --exact-margin | tee "$ROOT/logs/audit_supplements.log"
else
  "$PY" -B "$ROOT/code/audit_supplements.py" | tee "$ROOT/logs/audit_supplements.log"
fi

echo ""
echo "=== [4/9] certify_zeta4_v3.py (Theorem 4 v3: 3-design + KKT + 419 boxes + 3 tamper tests) ==="
"$PY" -B "$ROOT/code/certify_zeta4_v3.py" | tee "$ROOT/logs/certify_zeta4_v3.log"

echo ""
echo "=== [5/9] audit_v2_supplements.py (Prop 5 Q(sqrt(2)), metrics, PSD, __int128 bounds, tree scan) ==="
"$PY" -B "$ROOT/code/audit_v2_supplements.py" | tee "$ROOT/logs/audit_v2_supplements.log"

echo ""
echo "=== [6/9] Compile certify_zeta2_dyn_int128.c (-Werror) & Hardened Machine-Code Zero-FP Audit ==="
"$CC_BIN" -O3 -Wall -Wextra -Werror "$ROOT/code/certify_zeta2_dyn_int128.c" -o "$ROOT/bin/certify_zeta2_dyn_int128"
OBJDUMP_BIN="$(command -v objdump || command -v llvm-objdump)"
"$OBJDUMP_BIN" -d "$ROOT/bin/certify_zeta2_dyn_int128" > "$ROOT/logs/certify_zeta2_dyn_int128.disasm"
"$PY" -B - "$ROOT/logs/certify_zeta2_dyn_int128.disasm" <<'PYEOF' | tee "$ROOT/logs/objdump_fp_audit.log"
import re, sys

path = sys.argv[1]
# Supports fixed-width 32-bit AArch64 AND variable-length x86-64 disassembly lines
line_re = re.compile(r"^\s*[0-9a-f]+:\s+(?:[0-9a-f]{8}|(?:[0-9a-f]{2}\s+)+)\s+(\S+)\s*(.*)$")
insns = []
for line in open(path, encoding="utf-8", errors="replace"):
    m = line_re.match(line)
    if m:
        mn, ops = m.group(1).lower(), m.group(2).lower()
        if mn in ("<unknown>", ".word", ".byte", ".long"):
            continue
        insns.append((mn, ops))
assert len(insns) > 100, f"disassembly too short: {len(insns)}"

# Comprehensive AArch64 scalar/NEON/SVE/BF16 + x86 SSE/SSE2/AVX/FMA/x87 FP opcode prefixes
fp_prefix = (
    "fadd", "fsub", "fmul", "fdiv", "fmadd", "fmsub", "fnmadd", "fnmsub", "fnmul",
    "fmla", "fmls", "fmlal", "fmlsl", "fmmla", "fmopa", "fmops",
    "fsqrt", "fcmp", "fccmp", "fcmpe", "fccmpe", "fcmgt", "fcmge", "fcmeq", "fcmlt", "fcmle",
    "facge", "facgt", "fcadd", "fcmla", "fcsel", "fcvt", "scvtf", "ucvtf", "fjcvtzs",
    "fmov", "fneg", "fabs", "fmin", "fmax", "frint", "frecp", "frsq", "fscale",
    "bfdot", "bfmmla", "bfcvt", "bfmlal",
    "addss", "subss", "mulss", "divss", "sqrtss", "minss", "maxss", "roundss", "rcpss", "rsqrtss", "comiss", "ucomiss",
    "addsd", "subsd", "mulsd", "divsd", "sqrtsd", "minsd", "maxsd", "roundsd", "comisd", "ucomisd",
    "addps", "subps", "mulps", "divps", "sqrtps", "minps", "maxps", "dpps",
    "addpd", "subpd", "mulpd", "divpd", "sqrtpd", "minpd", "maxpd", "dppd",
    "vadd", "vsub", "vmul", "vdiv", "vfmadd", "vfmsub", "vfnmadd", "vfnmsub", "vsqrt", "vmin", "vmax", "vdp",
    "cvtsi2", "cvtt", "cvtps2", "cvtpd2", "cvtdq2", "cvtss2", "cvtsd2",
    "fld", "fst", "fcom", "ficom", "fiadd", "fisub", "fimul", "fidiv", "fxch", "fdivr", "fsubr",
)
# Match ALL AArch64 FP/vector registers (s/d/h/b/q/v/z 0..31) and x86 SIMD/x87 regs (xmm/ymm/zmm/st(0..7))
fp_reg_re = re.compile(r"(?:\b[sdhbqvz](?:[0-9]|[12][0-9]|3[01])(?:\.[0-9]*[bhsdq])?\b|\b[xyz]mm\d+\b|\bst\([0-7]\))")

# Strict allowlist ONLY for non-arithmetic 128-bit integer __int128 zero/copy instructions
def is_bulk_int128_move(mn, ops):
    if mn in ("movi", "movi.2d") and re.fullmatch(r"v(?:[0-9]|[12][0-9]|3[01])(?:\.2d)?,\s*#0x?0+", ops.strip()):
        return True
    if mn in ("stp", "str", "ldp", "ldr") and re.search(r"\bq(?:[0-9]|[12][0-9]|3[01])\b", ops):
        # Ensure no scalar s/d/h/b/z/xmm/ymm/zmm/st register sneaks into the same instruction
        if not re.search(r"(?:\b[sdhbz](?:[0-9]|[12][0-9]|3[01])\b|\b[xyz]mm\d+\b|\bst\([0-7]\))", ops):
            return True
    return False

fp_insns = [(mn, ops) for mn, ops in insns if mn.startswith(fp_prefix)]
bulk_q_moves = [(mn, ops) for mn, ops in insns if fp_reg_re.search(ops) and is_bulk_int128_move(mn, ops)]
math_fp_regs = [(mn, ops) for mn, ops in insns if fp_reg_re.search(ops) and not is_bulk_int128_move(mn, ops)]

print(f"DISASM_TOTAL_INSNS={len(insns)}")
print(f"TRUE_FP_INSNS={len(fp_insns)}")
print(f"MATH_FP_REGS={len(math_fp_regs)}")
print(f"BULK_Q_MOVES={len(bulk_q_moves)}")
if fp_insns:
    print("FP_INSNS_FOUND:", fp_insns[:10], file=sys.stderr)
    sys.exit(1)
if math_fp_regs:
    print("MATH_FP_REGS_FOUND:", math_fp_regs[:10], file=sys.stderr)
    sys.exit(1)
print("[PASS] ZERO FLOATING-POINT ARITHMETIC INSTRUCTIONS & SCALAR FP REGISTERS IN TEXT SECTION!")
PYEOF

echo ""
echo "=== [7/9] Theorem 2B Full-Tree __int128 Proof + 4/4 Tamper + Pure-Python Cross-Check ==="
TREE_PATH="$ROOT/code/z2_1258_sound.bin"
if [[ "$REBUILD_TREE" -eq 1 ]]; then
  echo "--- Rebuilding proof tree from scratch via build_z2_dyn.c (~15 min on single core) ---"
  "$CC_BIN" -O3 -Wall -Wextra "$ROOT/code/build_z2_dyn.c" -lm -o "$ROOT/bin/build_z2_dyn"
  "$ROOT/bin/build_z2_dyn" 1.258 "$ROOT/bin/z2_1258_rebuilt.bin" 20000000 | tee "$ROOT/logs/build_z2_dyn_rebuild.log"
  TREE_PATH="$ROOT/bin/z2_1258_rebuilt.bin"
fi
"$ROOT/bin/certify_zeta2_dyn_int128" "$TREE_PATH" 629 500 | tee "$ROOT/logs/certify_zeta2_dyn_int128.log"
"$PY" -B "$ROOT/code/verify_z2_dyn_py_cross.py" "$TREE_PATH" 629 500 | tee "$ROOT/logs/verify_z2_dyn_py_cross.log"

if [[ "$WITH_V1_Z2" -eq 1 ]]; then
  echo ""
  echo "=== [7b/9] Optional v1 Baseline: certify_zeta2_125.py (~65s) ==="
  "$PY" -B "$ROOT/code/certify_zeta2_125.py" | tee "$ROOT/logs/certify_zeta2_125.log"
fi

echo ""
echo "=== [8/9] Independent 9x9 C Adversarial Sanity Checks (non-proof) ==="
"$CC_BIN" -O3 -Wall "$ROOT/code/verify_z4_3design_9x9.c" -lm -o "$ROOT/bin/verify_z4_3design_9x9"
"$ROOT/bin/verify_z4_3design_9x9" | tee "$ROOT/logs/verify_z4_3design_9x9.log"
"$CC_BIN" -O3 -Wall "$ROOT/code/verify_z2_thm2b_9x9.c" -lm -o "$ROOT/bin/verify_z2_thm2b_9x9"
"$ROOT/bin/verify_z2_thm2b_9x9" | tee "$ROOT/logs/verify_z2_thm2b_9x9.log"
"$CC_BIN" -O3 -Wall "$ROOT/code/verify_all_theorems_9x9.c" -lm -o "$ROOT/bin/verify_all_theorems_9x9"
"$ROOT/bin/verify_all_theorems_9x9" | tee "$ROOT/logs/verify_all_theorems_9x9.log"

echo ""
echo "=== [9/9] Strict Fail-Closed Gate Assertions ==="
"$PY" -B - "$WITH_V1_Z2" "$REBUILD_TREE" <<'PYEOF'
import pathlib, re, sys

with_v1 = int(sys.argv[1]) == 1
rebuilt = int(sys.argv[2]) == 1
logs = pathlib.Path("logs")
z4a = (logs / "verify_z4_and_all8.log").read_text()
bz  = (logs / "certify_bezout_z567.log").read_text()
sp  = (logs / "audit_supplements.log").read_text()
z43 = (logs / "certify_zeta4_v3.log").read_text()
sp2 = (logs / "audit_v2_supplements.log").read_text()
fp  = (logs / "objdump_fp_audit.log").read_text()
c2  = (logs / "certify_zeta2_dyn_int128.log").read_text()
py2 = (logs / "verify_z2_dyn_py_cross.log").read_text()
c4x = (logs / "verify_z4_3design_9x9.log").read_text()
c2x = (logs / "verify_z2_thm2b_9x9.log").read_text()
c9  = (logs / "verify_all_theorems_9x9.log").read_text()

m_c2 = re.search(
    r"ZERO-FLOAT __int128 VERIFY t=629/500 \(1258000000/10\^9\): "
    r"ok=(\d+) empty=(\d+) fail=(\d+) pos=(\d+)/(\d+) min_GB_lo=([+-]\d+)/10\^9 \[PASS\]",
    c2,
)
m_py2 = re.search(
    r"PURE PYTHON ZERO-FLOAT CROSS-CHECK \(t=629/500\): "
    r"exact EOF (\d+)/(\d+), ok=(\d+), empty=(\d+), sampled_verified=(\d+), min_sampled_GB=([+-]\d+)/10\^9 \[PASS\]!",
    py2,
)
if m_c2 and m_py2:
    c2_ok = (
        int(m_c2.group(3)) == 0
        and m_c2.group(4) == m_c2.group(5)
        and int(m_c2.group(6)) > 0
        and (rebuilt or (m_c2.group(1) == "4206381" and m_c2.group(2) == "454189" and m_c2.group(4) == "47632756" and m_c2.group(6) == "+19848"))
    )
    py2_ok = (
        m_py2.group(1) == m_py2.group(2) == m_c2.group(4)
        and m_py2.group(3) == m_c2.group(1)
        and m_py2.group(4) == m_c2.group(2)
        and int(m_py2.group(6)) > 0
        and (rebuilt or (m_py2.group(5) == "18791" and m_py2.group(6) == "+20499"))
    )
else:
    c2_ok = False
    py2_ok = False

checks = [
    ("z4a: all 8 extreme points PASS", "[PASS] All 8 two-level extreme points verified in exact Fraction!" in z4a),
    ("z4a: Thm 1 & zeta_2 PASS", "[PASS] Theorem 1 & zeta_2 comparisons verified in exact Fraction!" in z4a),
    ("z4a: Prop 4 bounds & sharpness PASS", "[PASS] zeta_4 exact bounds & tamper check passed!" in z4a),
    ("bz: zeta_5,6,7 PASS", all(f"[PASS] zeta_{k} (I_9 + t P_{k}, Bezout m={k-4} orth prod vecs):" in bz for k in (5,6,7))),
    ("bz: 3x TAMPER REJECTED", bz.count("[TAMPER REJECTED]") == 3),
    ("bz: 500/500 monotone k=5,6,7", bz.count("500/500 monotone & exact") == 3),
    ("sp: all v1 supplemental audits PASS", "[PASS] ALL SUPPLEMENTAL AUDITS PASSED!" in sp),
    ("sp: 7/7 Sylvester leading minors PASS", sp.count("Descartes unique root) [PASS]") == 7),
    ("z4v3: Wick 3-design PASS", "EXACT ZERO-FLOAT WICK CHECK (ALL 6 S_3 perms, complex asymmetric P_4):" in z43 and "[PASS]" in z43),
    ("z4v3: p=634/1000 boxes=419 PASS (same line)", bool(re.search(r"^\s*p=634/1000:\s+margin=\+[0-9.]+\s+tail=\+[0-9.]+\s+boxes=419\s+\[PASS\]$", z43, re.M))),
    ("z4v3: t_4=260161/250000 PASS", "t_4  = 260161/250000 = 1.040644" in z43),
    ("z4v3: 3/3 TAMPER REJECTED", z43.count("[TAMPER REJECTED]") == 3),
    ("z4v3: AM-GM skew & overall PASS", "ALL THEOREM 4 v3 ZERO-FLOAT GATES & TAMPER TESTS PASSED!" in z43),
    ("sp2: Prop 5 Q(sqrt(2)) 81/81 PASS", "Q(sqrt(2)) 81/81 entries match identically (0/81 diffs) [PASS]" in sp2),
    ("sp2: all v2 supplemental audits PASS", "ALL V2 SUPPLEMENTAL AUDITS PASSED!" in sp2),
    ("fp: TRUE_FP_INSNS=0 & MATH_FP_REGS=0", "TRUE_FP_INSNS=0" in fp and "MATH_FP_REGS=0" in fp and "[PASS]" in fp),
    ("z2-int128: t=629/500 full tree PASS", c2_ok),
    ("z2-int128: 4/4 tamper tests PASS", c2.count("rejected=1") == 4 and "ALL ZERO-FLOAT __int128 GATES & 4 TAMPER NEGATIVE TESTS PASSED!" in c2),
    ("z2-py: t=629/500 exact EOF & cross-check PASS", py2_ok),
    ("c4x: all 9x9 checks PASS", c4x.count("[PASS]") == 8 and "FAIL" not in c4x),
    ("c2x: Prop 5 & Thm 2B OVERALL PASS", "OVERALL: [PASS]" in c2x and "FAIL" not in c2x),
]

m_sep = re.search(r"max \|I\+tP2-sep-M\|_inf\s*=\s*([0-9.eE+-]+)", c9)
m_m1  = re.search(r"max \(M1_lb - <q1\|P4\^\(2\)\|q1>\)\s*=\s*([0-9.eE+-]+)", c9)
m_m2  = re.search(r"max \(M2_lb - \|<u2v2\|q2>\|\^2\)\s*=\s*([0-9.eE+-]+)", c9)
m_m3  = re.search(r"min \(1 - eigmax\(y1P4\+S2\)\)\s*=\s*([0-9.eE+-]+)", c9)
m_ev  = re.search(r"min eigval\(M\) \(100 full\)\s*=\s*([0-9.eE+-]+)", c9)
m_gba = re.search(r"min GB_actual\s*=\s*([0-9.eE+-]+)", c9)
m_gbf = re.search(r"min GB_formula\s*=\s*([0-9.eE+-]+)", c9)
m_gbs = re.search(r"min \(GB_act - GB_frm\)\s*=\s*([0-9.eE+-]+)", c9)
m_64  = re.search(r"64-phase asym K\(q;rho\) err\s*=\s*([0-9.eE+-]+)", c9)
checks.extend([
    ("c9: sep err < 1e-12", bool(m_sep) and float(m_sep.group(1)) < 1e-12),
    ("c9: Miracle #1/#2/#3 bounds", bool(m_m1 and m_m2 and m_m3) and float(m_m1.group(1)) <= 1e-12 and float(m_m2.group(1)) <= 1e-12 and float(m_m3.group(1)) >= -1e-12),
    ("c9: min eigval(M), GB_act, GB_frm > 0 & slack >= -1e-12", bool(m_ev and m_gba and m_gbf and m_gbs) and float(m_ev.group(1)) > 0 and float(m_gba.group(1)) > 0 and float(m_gbf.group(1)) > 0 and float(m_gbs.group(1)) >= -1e-12),
    ("c9: 64-phase asym err < 1e-12", bool(m_64) and float(m_64.group(1)) < 1e-12),
])

for zname in ("zeta_5", "zeta_6", "zeta_7"):
    mz = re.search(rf"{zname} .*?:\s*(\d+)/60 .*?min_eig\(M\)=([0-9.eE+-]+) \| min_GB=([0-9.eE+-]+)", c9)
    checks.append((f"c9: {zname} >=50/60 & min_eig>=0.9999 & min_GB>0",
                   bool(mz) and int(mz.group(1)) >= 50 and float(mz.group(2)) >= 0.9999 and float(mz.group(3)) > 0.0))

if with_v1:
    z2v1 = (logs / "certify_zeta2_125.log").read_text()
    checks.append(("sp: exact min_margin=632", "EXACT_MIN_MARGIN_INT=632, scaled=0.000000632, certified=20651, empty_in_loop=1" in sp))
    checks.append(("z2-v1: Thm 2A 20651 boxes PASS", "boxes_certified=20651" in z2v1 and "[PASS] Tamper negative test rejected invalid claim as expected!" in z2v1))

failed = [name for name, ok in checks if not ok]
for name, ok in checks:
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}")
if failed:
    print(f"FAILED CHECKS: {failed}", file=sys.stderr)
    sys.exit(1)
print("ALL_V2_GATE_ASSERTIONS_PASSED")
PYEOF

echo "REPRODUCE_ALL_OK"
