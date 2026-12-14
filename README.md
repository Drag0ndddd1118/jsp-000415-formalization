# JSP-000415 — Lean 4 Formalization of Erdős Problem #518

This repository contains a standalone, first-party, clean-room Lean 4 formalization of the **Erdős–Gyárfás monochromatic path cover conjecture** ([Erdős Problem #518](https://www.erdosproblems.com/518) / `JSP-000415`), proving that for all sufficiently large $n$ ($n > 20^{40}$), the vertices of every 2-edge-colored complete graph $K_n$ can be covered by at most $\sqrt{n}$ monochromatic paths, all sharing the same color—and proving the matching tight lower bound $\lfloor\sqrt{n}\rfloor \le f(n)$, so that $f(n) = \lfloor\sqrt{n}\rfloor$ exactly for all $n > 20^{40}$.

The proof follows:

- **Alexey Pokrovskiy, Leo Versteegen, and Ella Williams**, [*A proof of a conjecture of Erdős and Gyárfás on monochromatic path covers*](https://arxiv.org/abs/2409.03623), `arXiv:2409.03623v2` (2024).
- **L. Gerencsér and A. Gyárfás**, *On Ramsey-type problems*, *Ann. Univ. Sci. Budapest. Eötvös Sect. Math.* 10 (1967), 167–170.
- **P. Erdős and A. Gyárfás**, *Vertex covering with monochromatic paths*, *Math. Pannon.* 6 (1995), 7–10.

This formalization depends **only on Mathlib** (no external Lean packages or vendored third-party Lean code).

## Main Theorems

Verified in [`Proof.lean`](Proof.lean) with **0 errors, 0 warnings, 0 `sorry`**, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`):

| Theorem | Statement |
| --- | --- |
| `JSP415.erdos_518` | `∀ n, 20 ^ 40 < n → ∀ χ : EdgeColoring (Fin n), ∃ γ P, (P.card : ℝ) ≤ Real.sqrt n ∧ IsMonoPathCover χ γ P` |
| `JSP415.erdos_518_exact_cover_number` | `∀ n, 20 ^ 40 < n → monoCoverNum n = Nat.sqrt n` |
| `JSP415.erdos_518_simpleGraph` | Equivalent formulation using Mathlib's `SimpleGraph.Walk.IsPath` for any finite type `V` with `20 ^ 40 < Fintype.card V` |
| `JSP415.erdos_gyarfas_lower_bound` | `∀ n, 1 ≤ n → Nat.sqrt n ≤ monoCoverNum n` (tight lower bound) |
| `JSP415.monoCoverNum_one` | `monoCoverNum 1 = 1` (non-vacuity check) |
| `JSP415.prop_additive_bound` | `∀ n, (monoCoverNum n : ℝ) < Real.sqrt n + 20 ^ 4` (Proposition 3.4) |
| `JSP415.gerencser_gyarfas_partition` | Every 2-edge-colored complete graph partitions into a red path and a blue path (Gerencsér–Gyárfás 1967) |
| `JSP415.erdos_518_eventually` | Canonical threshold-free `Filter.atTop` statement of `erdos_518` |
| `JSP415.erdos_518_exact_eventually` | `∀ᶠ n in Filter.atTop, monoCoverNum n = Nat.sqrt n` |
| `JSP415.erdos_518_simpleGraph_eventually` | Canonical `SimpleGraph` `Filter.atTop` formulation |
| `JSP415.erdos_gyarfas_linear_sqrt_all_n` | Unconditional all-`n` bound (`∀ n : ℕ`, no threshold): some color covers all vertices using at most `4 * √n` monochromatic paths |
| `JSP415.monoCoverNum_le_four_sqrt` | `∀ n : ℕ, (monoCoverNum n : ℝ) ≤ 4 * Real.sqrt n` |
| `JSP415.monoCoverNum_isTheta_sqrt` | `(fun n => (monoCoverNum n : ℝ)) =Θ[Filter.atTop] (fun n => Real.sqrt n)` |

## Repository Structure

- [`JSP415/Defs.lean`](JSP415/Defs.lean): 2-edge-colorings, monochromatic paths, Mathlib `SimpleGraph.Walk.IsPath` equivalence bridge (`isMonoPath_iff_exists_walk_isPath`), `monoCoverNumOn`, `monoCoverNum`, Gerencsér–Gyárfás (1967) partition theorem and half-path corollary, and the tight lower bound `erdos_gyarfas_lower_bound`.
- [`JSP415/Bipartite.lean`](JSP415/Bipartite.lean): Complete bipartite path/cover builders, a self-contained constructive `2N`-step DFS midpoint bipartite path Ramsey theorem (`bip_ramsey_even`), and Lemmas 2.2–2.4 (`bipartite_long_path`, `bipartite_decomposition`, `bipartite_decomposition_Y0`).
- [`JSP415/Section3.lean`](JSP415/Section3.lean): Lemmas 3.1–3.3 (`lemma_reduction_ne`, `lemma_reduction_single`, `lemma_long_path`, `lemma_Y_bound`) and Proposition 3.4 (`prop_additive_bound`).
- [`JSP415.lean`](JSP415.lean): Main theorems `erdos_518`, `erdos_518_exact_cover_number`, and `erdos_518_simpleGraph`.
- [`Proof.lean`](Proof.lean): Entry-point verification script running `#check` and `#print axioms` on all exported theorems.

## Reproduction

- Lean toolchain: `leanprover/lean4:v4.34.1` (`lean-toolchain`)
- Mathlib commit: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lake-manifest.json`)

```bash
lake exe cache get
lake build
lake env lean Proof.lean
```

Expected axiom output:

```text
'JSP415.gerencser_gyarfas_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP415.erdos_gyarfas_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP415.monoCoverNum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP415.prop_additive_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP415.erdos_518' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP415.erdos_518_exact_cover_number' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP415.erdos_518_simpleGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) for mathematical attribution.
