# Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# SU3OrbifoldFlatness: Exact SU(3) Yang-Mills Flatness Obstruction on T^2 / Z_3

**Author:** Jarett Dunn (`@staccoverflow`)

Standalone zero-Mathlib Lean `4.37.1` formalization (`SU3OrbifoldFlatness.lean`, `280` lines, `10,974` bytes, zero imports, zero `set_option`, zero `sorry`, zero `native_decide`, zero errors, zero warnings) reproducing the exact `SU(3)` flatness-obstruction classification on the orbifold `T^2 / Z_3` (Table 1 of `arXiv:2612.43342v1`, 27 December 2026): **`45` of `64` labeled bundles obstructed (requiring nonzero vacuum magnetic fields) and `19` flat.**

## What Is Proved

Using exact Eisenstein integers `Z[omega]` (`omega^2 + omega + 1 = 0`, exact complex conjugation `conj(a + b*omega) = (a - b) - b*omega`) and `3 x 3` matrices:
1. `Eis.omega_relations`, `Eis.mul_omegaPow_add`: exact arithmetic of `Z[omega]`.
2. `generators_in_SU3_order3`: explicit `SU(3)` unitarity, `det = 1`, and `Q^3 = I` checks for `I`, `omega I`, `omega^2 I`, `D = diag(1, omega, omega^2)`, `D^-1`, cyclic permutation `P`, `P D P^dagger`, and `P^dagger D P`.
3. `class_traces`: exact traces of all four order-3 conjugacy classes (`3, 3*omega, 3*omega^2, 0`).
4. `t0_flat_iff`: `(Z_a, Z_b, Z_c)` has product `I` iff `a + b + c = 0 (mod 3)`.
5. `t1_trace_obstruction`: for **any** matrix `Q` in the entire continuous `SU(3)` conjugacy class `[D]` (trace `0`), `tr(omega^(a+b) * Q) = 0 != 3 = tr(I)`, obstructing all `27` triples with `t = 1`.
6. `flat_witnesses_t2_t3`: explicit flat-connection witnesses for all `9` triples with `t = 2` and the unique `t = 3` triple `(D, D, D)`.
7. `su3_t2_z3_table1_exact`: exact partition of all `64 = 4^3` labeled triples (`9` flat `t=0`, `18` obstructed `t=0`, `27` obstructed `t=1`, `9` flat `t=2`, `1` flat `t=3`; `19` flat + `45` obstructed = `64`).

**Honest scope:** This formalizes the algebraic conjugacy-class classification, explicit `SU(3)` witnesses, trace obstruction, and `19 + 45 = 64` count. Continuous bundle equivalence and minimum vacuum-energy formulas (`V_min / V_3`) from `arXiv:2612.43342v1` remain external.

## Lean 4 Verification and Axioms

Verified with Lean `4.37.1` (`lean -DautoImplicit=false SU3OrbifoldFlatness.lean`): `RC=0`, `0` errors, `0` warnings.
- **Zero axioms (2/8):** `Eis.omega_relations`, `su3_t2_z3_table1_exact`.
- **`[propext]` (5/8):** `Eis.mul_omegaPow_add`, `generators_in_SU3_order3`, `class_traces`, `flat_witnesses_t2_t3`, `t0_flat_iff`.
- **`[propext, Classical.choice, Quot.sound]` (1/8):** `t1_trace_obstruction`.

## Reproduce

```bash
lean -DautoImplicit=false SU3OrbifoldFlatness.lean
shasum -a 256 -c SHA256SUMS.txt
```

## Prior Art and Credits

- *"Flatness obstruction and magnetized vacua in Yang-Mills theories on two-dimensional orbifolds"*, `arXiv:2612.43342v1` (27 December 2026).

## AI Disclosure

This Lean 4 formalization and README were drafted and checked with AI assistance under the author's direction. Every theorem was verified by the Lean `4.37.1` kernel with zero imports, zero `sorry`, and zero `native_decide`.
