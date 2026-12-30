# Changelog

## 2026-12-30T01:40:00Z - Initial public release
- Added `SU3OrbifoldFlatness.lean` (280 lines, 10,974 bytes, SHA-256 `005932832aa147bdcf1e419a5b3636027c1dc4192ac053348e7308b8735d21f2`), standalone zero-import Lean `4.37.1` formalization reproducing Table 1 (`45/64` obstructed, `19/64` flat) of `arXiv:2612.43342v1`.
- Added `README.md`, `LICENSE` (MIT), `.github/FUNDING.yml`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1 -DautoImplicit=false` exit code `0`, `0` errors, `0` warnings, `0` `sorry`/`native_decide`, `2/8` zero-axiom + `5/8` `[propext]` + `1/8` `[propext, Classical.choice, Quot.sound]`.
