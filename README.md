# Breaking the Gurvits–Barnum Ball on All Five Open Two-Qutrit Two-Level Extreme Families

Author: **Liuning Peng** ([ORCID 0009-0004-2819-1782](https://orcid.org/0009-0004-2819-1782))

## Summary

Hildebrand's (2007) two-qutrit absolute separability conjecture ($\mathcal{APPT}_{3,3} = \mathcal{ASEP}_{3,3}$) **remains open**. Among the eight two-level extreme-point rays $\zeta_1, \dots, \zeta_8$ classified by Song and Chen (2025), three ($\zeta_1, \zeta_3, \zeta_8$) are closed by Vidal–Tarrach (1999) and the Gurvits–Barnum (GB, 2002) separable ball. This package breaks the GB separable ball on **all five** remaining open rays using strictly zero-floating-point proofs:

| Ray | Rank $k$ | APPT endpoint | GB bound | **Certified bound here** | Method |
|---|---:|---:|---:|---:|---|
| $\zeta_2$ | 2 | $\sqrt{2} \approx 1.414214$ | $\frac{1+2\sqrt{7}}{6} \approx 1.048584$ | **$\frac{629}{500} = 1.258$** (`54.78%` of Yu 2026 gap) | `__int128` zero-FP dynamic tree (`4,206,381` leaves, `TRUE_FP_INSNS=0`) + Python cross-check |
| $\zeta_4$ | 4 | $\frac{1+\sqrt{17}}{4} \approx 1.280776$ | $\frac{1+\sqrt{10}}{4} \approx 1.040569$ | **$\frac{260161}{250000} = 1.040644$** (`+0.000074585` over GB) | Complex Haar 2/3-design + KKT cubic moment + AM–GM skew + 419 exact-rational boxes |
| $\zeta_5$ | 5 | $\approx 1.709275$ | $\frac{5+4\sqrt{10}}{15} \approx 1.176607$ | **$\frac{1+\sqrt{7}}{3} \approx 1.215250$** | Unified Bézout–GB theorem ($m = 1$) |
| $\zeta_6$ | 6 | $2$ | $\frac{3}{2} = 1.500000$ | **$\frac{2+3\sqrt{2}}{4} \approx 1.560660$** | Unified Bézout–GB theorem ($m = 2$) |
| $\zeta_7$ | 7 | $2+2\sqrt{2} \approx 4.828427$ | $1+\frac{4\sqrt{7}}{7} \approx 2.511858$ | **$1+\frac{\sqrt{10}}{2} \approx 2.581139$** | Unified Bézout–GB theorem ($m = 3$) |

Also included: **Proposition 5**, an exact $\mathbb{Q}(\sqrt{2})$ 3-atom separable identity attaining the APPT endpoint $t = \sqrt{2}$ on the distinguished projection $P_2^{\mathrm{asym}}$ (`0/81` matrix entries nonzero error), and an obstruction analysis for single-product subtraction on $\zeta_4$ (`Proposition 4`). All five rays remain strictly open on their remaining upper intervals.

## Contents

- `paper/main.pdf`, `paper/main.tex` — Complete manuscript (17 pages)
- `code/` — All 13 core scripts, C verifiers, certified proof tree `z2_1258_sound.bin` (`45.4 MiB`), `audit_v2_supplements.py`, `CORE_SHA256SUMS.txt`, and `AUDIT_SHA256SUMS.txt`
- `reproduce.sh` — Full fail-closed reproduction script (verifies SHA-256 manifests, `objdump` zero-FP audit, `4,206,381` leaves, Python cross-check, 7 tamper tests, Theorem 4 v3, Theorem 3, and independent 9×9 C sanity checks)

## Reproduction

```bash
./reproduce.sh --with-v1-z2
```

Add `--rebuild-tree` to regenerate `z2_1258_sound.bin` from scratch via `code/build_z2_dyn.c`. Outputs `REPRODUCE_ALL_OK` on completion.

## AI-Assistance Disclosure

AI assistants were used during exploration, script/C-verifier authoring, LaTeX preparation, and independent adversarial review. Every certified theorem relies exclusively on zero-floating-point exact integer/rational verification (the 9×9 floating-point C checks are explicitly labeled auxiliary sanity checks only). No AI system is credited as an author.

## License

MIT License — see `LICENSE`.
