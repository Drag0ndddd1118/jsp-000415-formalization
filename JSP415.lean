/-
JSP-000415 / Erdős Problem #518 — Main Theorems

Clean-room Lean 4 formalization of:
  Alexey Pokrovskiy, Leo Versteegen, and Ella Williams,
  "A proof of a conjecture of Erdős and Gyárfás on monochromatic path covers",
  arXiv:2409.03623v2 (2024).

Main exported results:
- `JSP415.erdos_518`: For all `n > 20^40`, every 2-edge-coloring of `K_n` has a monochromatic
  path cover (all paths sharing one color) of size at most `√n`.
- `JSP415.erdos_518_exact_cover_number`: For all `n > 20^40`, `monoCoverNum n = Nat.sqrt n`.
- `JSP415.erdos_518_simpleGraph`: Equivalent `SimpleGraph` / `SimpleGraph.Walk.IsPath`
  statement for any finite vertex type `V` with `|V| > 20^40`.
- `JSP415.erdos_gyarfas_lower_bound`: Tight lower bound `Nat.sqrt n ≤ monoCoverNum n` (`n ≥ 1`).
- `JSP415.prop_additive_bound`: Uniform additive bound `monoCoverNum n < √n + 20^4` for all `n`.
- `JSP415.gerencser_gyarfas_partition`: Gerencsér–Gyárfás (1967) 2-path partition theorem.
-/
import JSP415.Section3

namespace JSP415

private lemma erdos_518_arith_setup {n C : ℝ} (hC : C = 20 ^ 4)
    (hC10_lt : C ^ 10 < n) (hs_sq : Real.sqrt n ^ 2 = n)
    (h4_sq : Real.sqrt (Real.sqrt n) ^ 2 = Real.sqrt n)
    (_hs_pos : 0 < Real.sqrt n) (h4_pos : 0 < Real.sqrt (Real.sqrt n)) :
    C ^ 2 * 400 < Real.sqrt (Real.sqrt n) ∧
    (10 ^ 4 : ℝ) * (C - 0 + 1) ^ 4 < n ∧
    11 * C / Real.sqrt (Real.sqrt n) < 1 / 100 ∧
    (2 : ℝ) < (11 * C / Real.sqrt (Real.sqrt n)) / 2 * Real.sqrt n ∧
    (1 - 2 * (11 * C / Real.sqrt (Real.sqrt n))) * Real.sqrt n > 0 ∧
    (1 + 11 * C / Real.sqrt (Real.sqrt n)) * Real.sqrt n < n / 2 := by
  subst hC
  have h1 : (20 ^ 4 : ℝ) ^ 5 < Real.sqrt n := by nlinarith
  have h2 : (20 ^ 4 : ℝ) ^ 2 * 400 < Real.sqrt (Real.sqrt n) := by
    have hsq : ((20 ^ 4 : ℝ) ^ 2 * 400) ^ 2 = (20 ^ 4 : ℝ) ^ 5 := by norm_num
    nlinarith
  have h3 : (10 ^ 4 : ℝ) * ((20 ^ 4 : ℝ) - 0 + 1) ^ 4 < n := by norm_num at hC10_lt ⊢; linarith
  have h4 : 11 * (20 ^ 4 : ℝ) / Real.sqrt (Real.sqrt n) < 1 / 100 := by
    rw [div_lt_iff₀ h4_pos]; norm_num at h2 ⊢; nlinarith
  have hα_mul : (11 * (20 ^ 4 : ℝ) / Real.sqrt (Real.sqrt n)) * Real.sqrt n =
      11 * (20 ^ 4 : ℝ) * Real.sqrt (Real.sqrt n) := by
    calc (11 * (20 ^ 4 : ℝ) / Real.sqrt (Real.sqrt n)) * Real.sqrt n
        = (11 * (20 ^ 4 : ℝ) / Real.sqrt (Real.sqrt n)) * (Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n)) := by
            congr 1; rw [← sq, h4_sq]
      _ = 11 * (20 ^ 4 : ℝ) * Real.sqrt (Real.sqrt n) := by field_simp
  have h5 : (2 : ℝ) < (11 * (20 ^ 4 : ℝ) / Real.sqrt (Real.sqrt n)) / 2 * Real.sqrt n := by
    have : (11 * (20 ^ 4 : ℝ) / Real.sqrt (Real.sqrt n)) / 2 * Real.sqrt n =
        11 * (20 ^ 4 : ℝ) * Real.sqrt (Real.sqrt n) / 2 := by linarith
    rw [this]; norm_num at h2 ⊢; nlinarith
  have h6 : (1 - 2 * (11 * (20 ^ 4 : ℝ) / Real.sqrt (Real.sqrt n))) * Real.sqrt n > 0 := by
    nlinarith
  have h7 : (1 + 11 * (20 ^ 4 : ℝ) / Real.sqrt (Real.sqrt n)) * Real.sqrt n < n / 2 := by
    nlinarith
  exact ⟨h2, h3, h4, h5, h6, h7⟩

private lemma erdos_518_mul_gap {n C α X0 X1 Y0 Y1 : ℝ} (hC : C = 20 ^ 4)
    (h4th_gt : C ^ 2 * 400 < Real.sqrt (Real.sqrt n))
    (hs_sq : Real.sqrt n ^ 2 = n)
    (h4_sq : Real.sqrt (Real.sqrt n) ^ 2 = Real.sqrt n)
    (hs_pos : 0 < Real.sqrt n) (h4_pos : 0 < Real.sqrt (Real.sqrt n))
    (hα_small : α < 1 / 100) (hα_pos : 0 < α)
    (hX0_lb : n - (1 + α) * Real.sqrt n - 67 * C ^ 2 * Real.sqrt n * Real.sqrt (Real.sqrt n) ≤ X0)
    (hX1_nn : 0 ≤ X1)
    (hX1_ub : X1 ≤ 67 * C ^ 2 * Real.sqrt n * Real.sqrt (Real.sqrt n))
    (hY1_nn : 0 ≤ Y1)
    (hY1_ub : Y1 ≤ 33 * C * Real.sqrt (Real.sqrt n))
    (hY0_lb : (1 - 2 * α) * Real.sqrt n ≤ Y0) :
    2 * X1 * Y1 < X0 * Y0 := by
  subst hC
  have hlhs : 2 * X1 * Y1 ≤ 2 * 67 * 33 * (20 ^ 4 : ℝ) ^ 3 * (Real.sqrt n) ^ 2 := by
    calc 2 * X1 * Y1
        ≤ 2 * (67 * (20 ^ 4 : ℝ) ^ 2 * Real.sqrt n * Real.sqrt (Real.sqrt n)) *
          (33 * (20 ^ 4 : ℝ) * Real.sqrt (Real.sqrt n)) := by gcongr
      _ = 2 * 67 * 33 * (20 ^ 4 : ℝ) ^ 3 * Real.sqrt n * (Real.sqrt (Real.sqrt n) ^ 2) := by ring
      _ = 2 * 67 * 33 * (20 ^ 4 : ℝ) ^ 3 * (Real.sqrt n) ^ 2 := by rw [h4_sq]; ring
  have hsqrt_eq : Real.sqrt n = Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) := by
    rw [← sq, h4_sq]
  have hX0_half : n / 2 ≤ X0 := by
    have h1 : (1 + α) * Real.sqrt n ≤ n / 4 := by
      have : (2 : ℝ) * 4 ≤ Real.sqrt n := by nlinarith
      nlinarith
    have h2 : 67 * (20 ^ 4 : ℝ) ^ 2 * Real.sqrt n * Real.sqrt (Real.sqrt n) ≤ n / 4 := by
      have : 268 * (20 ^ 4 : ℝ) ^ 2 ≤ Real.sqrt (Real.sqrt n) := by linarith
      nlinarith
    linarith
  have hY0_half : Real.sqrt n / 2 ≤ Y0 := by nlinarith
  have hrhs : n * Real.sqrt n / 4 ≤ X0 * Y0 := by nlinarith
  have hgap : 2 * 67 * 33 * (20 ^ 4 : ℝ) ^ 3 * (Real.sqrt n) ^ 2 < n * Real.sqrt n / 4 := by
    rw [hs_sq]
    have : 8 * 2 * 67 * 33 * (20 ^ 4 : ℝ) ^ 3 < Real.sqrt n := by
      norm_num at h4th_gt ⊢; nlinarith
    nlinarith
  linarith

/-- **Theorem 1.3 (Pokrovskiy–Versteegen–Williams, arXiv:2409.03623v2):**
For all `n > 20^40`, the vertex set of every 2-edge-colored complete graph `K_n`
can be covered by at most `√n` monochromatic paths, all of the same color. -/
theorem erdos_518 (n : ℕ) (hn : 20 ^ 40 < n) (χ : EdgeColoring (Fin n)) :
    ∃ (γ : Bool) (P : Finset (List (Fin n))),
      (P.card : ℝ) ≤ Real.sqrt n ∧ IsMonoPathCover χ γ P := by
  suffices h : (monoCoverNumOn χ : ℝ) ≤ Real.sqrt n by
    obtain ⟨γ, P, hcard, hcov⟩ := exists_cover_eq_monoCoverNumOn χ
    exact ⟨γ, P, (by exact_mod_cast hcard : (P.card : ℝ) ≤ (monoCoverNumOn χ : ℝ)).trans h, hcov⟩
  by_contra hbad; push Not at hbad
  let C : ℝ := 20 ^ 4
  have hC_pos : 0 < C := by norm_num [C]
  have hC10_lt : C ^ 10 < (n : ℝ) := by
    have : (20 ^ 40 : ℕ) < n := hn
    have : ((20 ^ 40 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast this
    have heq : C ^ 10 = ((20 ^ 40 : ℕ) : ℝ) := by norm_num [C]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have h4th_pos : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr hsqrt_pos
  have h4th_sq : Real.sqrt (Real.sqrt n) ^ 2 = Real.sqrt n := Real.sq_sqrt (le_of_lt hsqrt_pos)
  obtain ⟨hC2_lt_4th, h10_4, hα_small, h4_gap, hY0_pos_rhs, hY_half_lt⟩ :=
    erdos_518_arith_setup rfl hC10_lt hsqrt_sq h4th_sq hsqrt_pos h4th_pos
  clear hn hC10_lt
  have hIH : ∀ m < n, (monoCoverNum m : ℝ) < Real.sqrt m + C := fun m _ => prop_additive_bound m
  obtain ⟨γ, P, hP, hY_le_raw, hdeg_le⟩ :=
    lemma_long_path hC_pos le_rfl (le_of_lt hC_pos) h10_4 hIH χ (by linarith : Real.sqrt n + 0 ≤ (monoCoverNumOn χ : ℝ))
  let α : ℝ := 11 * C / Real.sqrt (Real.sqrt n)
  have hα_pos : 0 < α := by positivity
  have hα_mul : α * Real.sqrt n = 11 * C * Real.sqrt (Real.sqrt n) := by
    simp only [α]
    calc (11 * C / Real.sqrt (Real.sqrt n)) * Real.sqrt n
        = (11 * C / Real.sqrt (Real.sqrt n)) * (Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n)) := by
            congr 1; rw [← sq, h4th_sq]
      _ = 11 * C * Real.sqrt (Real.sqrt n) := by field_simp
  let X := P.toFinset
  let Y := Finset.univ \ X
  let Y0 := Y.filter (fun y => ∀ x ∈ X, χ s(x, y) ≠ γ)
  let Y1 := Y \ Y0
  have hY0_le_Y : Y0.card ≤ Y.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hY_split : Y0.card + Y1.card = Y.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => ∀ x ∈ X, χ s(x, y) ≠ γ) Y)
    change Y1.card + Y0.card = Y.card at this; omega
  have hY_le : (Y.card : ℝ) ≤ (1 + α) * Real.sqrt n := by
    have h1 : 10 * (C - 0 + 1) * Real.sqrt (Real.sqrt n) ≤ 11 * C * Real.sqrt (Real.sqrt n) := by
      have : 10 * (C + 1) ≤ 11 * C := by norm_num [C]
      nlinarith
    linarith
  have hYb := lemma_Y_bound χ γ P hP
  change monoCoverNumOn χ ≤ 1 + (Y1.card + 1) / 2 + Y0.card at hYb
  -- First eliminate |Y| ≤ √n - 1 using the integer bound 1 + |Y| ≤ √n
  have hY_gt : Real.sqrt n - 1 < (Y.card : ℝ) := by
    by_contra hle; push Not at hle
    have h1 : (Y1.card + 1) / 2 ≤ Y1.card := by omega
    have h2 : monoCoverNumOn χ ≤ 1 + Y.card := by omega
    have h2R : (monoCoverNumOn χ : ℝ) ≤ 1 + (Y.card : ℝ) := by exact_mod_cast h2
    linarith
  -- Next eliminate |Y0| ≤ (1 - 2α) * √n using Lemma 3.3
  have hY0_gt : (1 - 2 * α) * Real.sqrt n < (Y0.card : ℝ) := by
    by_contra hle; push Not at hle
    have h1 : (monoCoverNumOn χ : ℝ) ≤ 1 + (((Y1.card + 1) / 2 : ℕ) : ℝ) + (Y0.card : ℝ) := by
      exact_mod_cast hYb
    have h2 : (((Y1.card + 1) / 2 : ℕ) : ℝ) ≤ ((Y1.card : ℝ) + 1) / 2 := by
      have : 2 * ((Y1.card + 1) / 2) ≤ Y1.card + 1 := Nat.mul_div_le _ 2
      have : 2 * (((Y1.card + 1) / 2 : ℕ) : ℝ) ≤ (Y1.card : ℝ) + 1 := by exact_mod_cast this
      linarith
    have h3 : (Y0.card : ℝ) + (Y1.card : ℝ) = (Y.card : ℝ) := by exact_mod_cast hY_split
    have h4 : (2 : ℝ) < α / 2 * Real.sqrt n := by
      simpa only [α, C] using h4_gap
    linarith
  have hY0_ne : Y0.Nonempty := Finset.card_pos.mp (by
    have hpos_rhs : (1 - 2 * α) * Real.sqrt n > 0 := by simpa only [α, C] using hY0_pos_rhs
    have : (0 : ℝ) < (Y0.card : ℝ) := by linarith
    exact_mod_cast this)
  have hXY_sum : X.card + Y.card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]
    have : X.card ≤ n := by simpa using Finset.card_le_univ X
    omega
  have hY_lt_X : Y.card < X.card := by
    have : (Y.card : ℝ) < (X.card : ℝ) := by
      have : (X.card : ℝ) + (Y.card : ℝ) = (n : ℝ) := by exact_mod_cast hXY_sum
      have hhalf : (1 + α) * Real.sqrt n < (n : ℝ) / 2 := by simpa only [α, C] using hY_half_lt
      linarith
    exact_mod_cast this
  -- Define bipartite graph H of (!γ)-edges between X and Y
  let adj : Fin n → Fin n → Prop := fun u v => χ s(u, v) = !γ
  let X0 := X.filter (fun x => ∀ y ∈ Y, adj x y)
  let X1 := X \ X0
  have hX0_any : ∀ (inst : DecidablePred (fun x => ∀ y ∈ Y, adj x y)),
      @Finset.filter (Fin n) (fun x => ∀ y ∈ Y, adj x y) inst X = X0 := by
    intro inst; ext x; simp only [X0, Finset.mem_filter]
  have hY0_any : ∀ (inst : DecidablePred (fun y => ∀ x ∈ X, adj x y)),
      @Finset.filter (Fin n) (fun y => ∀ x ∈ X, adj x y) inst Y = Y0 := by
    intro inst; ext y; simp only [Y0, Finset.mem_filter, adj]
    constructor
    · rintro ⟨hy, h⟩; refine ⟨hy, fun x hx => ?_⟩; have hc := h x hx
      cases hcol : χ s(x, y) <;> cases γ <;> simp [hcol] at hc ⊢
    · rintro ⟨hy, h⟩; refine ⟨hy, fun x hx => ?_⟩; have hc := h x hx
      cases hcol : χ s(x, y) <;> cases γ <;> simp [hcol] at hc ⊢
  let Y0H := Y.filter (fun y => ∀ x ∈ X, adj x y)
  let Y1H := Y \ Y0H
  have hY0_eq : Y0H = Y0 := by
    ext y
    simp only [Y0H, Y0, Finset.mem_filter, adj]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨hy, fun x hx => ?_⟩
      have hc := h x hx
      cases hcol : χ s(x, y) <;> cases γ <;> simp [hcol] at hc ⊢
    · rintro ⟨hy, h⟩
      refine ⟨hy, fun x hx => ?_⟩
      have hc := h x hx
      cases hcol : χ s(x, y) <;> cases γ <;> simp [hcol] at hc ⊢
  have hY1_eq : Y1H = Y1 := by simp [Y1H, Y1, hY0_eq]
  have hY1_bound : (Y1.card : ℝ) < 33 * C * Real.sqrt (Real.sqrt n) := by
    have h1 : (Y0.card : ℝ) + (Y1.card : ℝ) = (Y.card : ℝ) := by exact_mod_cast hY_split
    linarith
  have hX1_bound : (X1.card : ℝ) ≤ 2 * (C + 1) * Real.sqrt n * (Y1.card : ℝ) := by
    have hsub : X1 ⊆ Y1.biUnion (fun y => X.filter (fun x => χ s(x, y) = γ)) := by
      intro x hx
      have hxX := (Finset.mem_sdiff.mp hx).1
      have hnot := (Finset.mem_sdiff.mp hx).2
      simp only [X0, Finset.mem_filter, not_and, not_forall] at hnot
      obtain ⟨y, hyY, hnotadj⟩ := hnot hxX
      have hcol : χ s(x, y) = γ := by
        simp only [adj] at hnotadj
        cases h : χ s(x, y) <;> cases γ <;> simp [h] at hnotadj ⊢
      have hy1 : y ∈ Y1 := by
        refine Finset.mem_sdiff.mpr ⟨hyY, ?_⟩
        simp only [Y0, Finset.mem_filter, not_and, not_forall, not_not]
        intro _; exact ⟨x, hxX, hcol⟩
      exact Finset.mem_biUnion.mpr ⟨y, hy1, Finset.mem_filter.mpr ⟨hxX, hcol⟩⟩
    have hcard_le : X1.card ≤ ∑ y ∈ Y1, (X.filter (fun x => χ s(x, y) = γ)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcard_leR : (X1.card : ℝ) ≤ ∑ y ∈ Y1, ((X.filter (fun x => χ s(x, y) = γ)).card : ℝ) := by
      exact_mod_cast hcard_le
    calc (X1.card : ℝ)
        ≤ ∑ y ∈ Y1, ((X.filter (fun x => χ s(x, y) = γ)).card : ℝ) := hcard_leR
      _ ≤ ∑ _y ∈ Y1, (2 * (C + 1) * Real.sqrt n) :=
          Finset.sum_le_sum fun y hy => by simpa using hdeg_le y (Finset.mem_sdiff.mp hy).1
      _ = (Y1.card : ℝ) * (2 * (C + 1) * Real.sqrt n) := by simp
      _ = 2 * (C + 1) * Real.sqrt n * (Y1.card : ℝ) := by ring
  have hcond : (X1 = ∅ ∧ Y1H = ∅) ∨ 2 * X1.card * Y1H.card < X0.card * Y0H.card := by
    by_cases hY1e : Y1 = ∅
    · left
      refine ⟨?_, by rwa [hY1_eq]⟩
      simp [hY1e] at hX1_bound
      exact hX1_bound
    · right
      rw [hY0_eq, hY1_eq]
      have hX_split : X0.card + X1.card = X.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => ∀ y ∈ Y, adj x y) X)
        change X1.card + X0.card = X.card at this; omega
      have hX1_ub : (X1.card : ℝ) ≤ 67 * C ^ 2 * Real.sqrt n * Real.sqrt (Real.sqrt n) := by
        have h3 : 2 * (C + 1) * 33 * C ≤ 67 * C ^ 2 := by norm_num [C]
        calc (X1.card : ℝ)
            ≤ 2 * (C + 1) * Real.sqrt n * (Y1.card : ℝ) := hX1_bound
          _ ≤ 2 * (C + 1) * Real.sqrt n * (33 * C * Real.sqrt (Real.sqrt n)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hY1_bound) (by positivity)
          _ = 2 * (C + 1) * 33 * C * (Real.sqrt n * Real.sqrt (Real.sqrt n)) := by ring
          _ ≤ 67 * C ^ 2 * (Real.sqrt n * Real.sqrt (Real.sqrt n)) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = 67 * C ^ 2 * Real.sqrt n * Real.sqrt (Real.sqrt n) := by ring
      have hX0_lb : (n : ℝ) - (1 + α) * Real.sqrt n - 67 * C ^ 2 * Real.sqrt n * Real.sqrt (Real.sqrt n) ≤ (X0.card : ℝ) := by
        have h1 : (X0.card : ℝ) + (X1.card : ℝ) = (X.card : ℝ) := by exact_mod_cast hX_split
        have h2 : (X.card : ℝ) + (Y.card : ℝ) = (n : ℝ) := by exact_mod_cast hXY_sum
        linarith
      have hmul_R : 2 * (X1.card : ℝ) * (Y1.card : ℝ) < (X0.card : ℝ) * (Y0.card : ℝ) :=
        erdos_518_mul_gap rfl hC2_lt_4th hsqrt_sq h4th_sq hsqrt_pos h4th_pos hα_small hα_pos
          hX0_lb (Nat.cast_nonneg _) hX1_ub (Nat.cast_nonneg _) (le_of_lt hY1_bound) (le_of_lt hY0_gt)
      exact_mod_cast hmul_R
  obtain ⟨Rcov, hRcov_card, hRcov_valid, hRcov_cov⟩ :=
    bipartite_decomposition_Y0 (adj := adj)
      (fun u v h => by simp only [adj] at h ⊢; rwa [Sym2.eq_swap])
      X.card X Y rfl Finset.disjoint_sdiff hY_lt_X
      (by rw [hY0_any]; exact hY0_ne)
      (by
        rw [hX0_any, hY0_any]
        change (X1 = ∅ ∧ Y1 = ∅) ∨ 2 * X1.card * Y1.card < X0.card * Y0.card
        simpa only [hY0_eq, hY1_eq] using hcond)
  have hcov_all : IsMonoPathCover χ (!γ) Rcov := by
    refine ⟨fun p hp => (hRcov_valid p hp).1, fun v => hRcov_cov v ?_⟩
    by_cases hvX : v ∈ X
    · exact Finset.mem_union_left _ hvX
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩)
  have hcover_le : monoCoverNumOn χ ≤ (X.card + Y.card) / (Y.card + 1) :=
    (monoCoverNumOn_le_of_cover hcov_all).trans hRcov_card
  rw [hXY_sum] at hcover_le
  -- Integer finish: since `Y.card + 1 > √n ≥ Nat.sqrt n`, `n / (Y.card + 1) ≤ Nat.sqrt n ≤ √n`!
  have hdiv_le : n / (Y.card + 1) ≤ Nat.sqrt n := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have h1 : Nat.sqrt n ≤ Y.card := by
      have : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
        apply Real.le_sqrt_of_sq_le
        exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : (Nat.sqrt n) ^ 2 ≤ n)
      have : (Nat.sqrt n : ℝ) - 1 < (Y.card : ℝ) := by linarith
      have : Nat.sqrt n < Y.card + 1 := by
        have : (Nat.sqrt n : ℝ) < (Y.card : ℝ) + 1 := by linarith
        exact_mod_cast this
      omega
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) = Nat.sqrt n * (Nat.sqrt n + 1) + Nat.sqrt n + 1 := by ring
    have h4 : Nat.sqrt n * (Nat.sqrt n + 1) ≤ (Y.card + 1) * Nat.sqrt n := by
      rw [Nat.mul_comm (Y.card + 1)]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hfinal_nat : monoCoverNumOn χ ≤ Nat.sqrt n := hcover_le.trans hdiv_le
  have hfinal_R : (monoCoverNumOn χ : ℝ) ≤ Real.sqrt n := by
    calc (monoCoverNumOn χ : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hfinal_nat
      _ ≤ Real.sqrt n := by
          apply Real.le_sqrt_of_sq_le
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : (Nat.sqrt n) ^ 2 ≤ n)
  linarith

/-- **Exact value of `f(n)` for all `n > 20^40`:** `monoCoverNum n = Nat.sqrt n`. -/
theorem erdos_518_exact_cover_number (n : ℕ) (hn : 20 ^ 40 < n) :
    monoCoverNum n = Nat.sqrt n := by
  apply le_antisymm
  · apply csSup_le (monoCoverNum_nonempty n)
    rintro _ ⟨χ, rfl⟩
    obtain ⟨γ, P, hcard, hcov⟩ := erdos_518 n hn χ
    have hle : monoCoverNumOn χ ≤ P.card := monoCoverNumOn_le_of_cover hcov
    have hPR : (P.card : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    have hPsq : P.card * P.card ≤ n := by
      have : ((P.card * P.card : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact hle.trans (Nat.le_sqrt.mpr hPsq)
  · exact erdos_gyarfas_lower_bound n (by omega)

/-- **`SimpleGraph` formulation of Erdős Problem #518** using Mathlib's `SimpleGraph.Walk.IsPath`. -/
theorem erdos_518_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 20 ^ 40 < Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ P : Finset (List V), (P.card : ℝ) ≤ Real.sqrt (Fintype.card V) ∧
      (∀ p ∈ P, ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ w.support = p) ∧
      ∀ x : V, ∃ p ∈ P, x ∈ p) ∨
    (∃ P : Finset (List V), (P.card : ℝ) ≤ Real.sqrt (Fintype.card V) ∧
      (∀ p ∈ P, ∃ (u v : V) (w : Gᶜ.Walk u v), w.IsPath ∧ w.support = p) ∧
      ∀ x : V, ∃ p ∈ P, x ∈ p) := by
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let χ : EdgeColoring (Fin n) :=
    Sym2.lift ⟨fun i j => decide (G.Adj (e i) (e j)), by
      intro i j; simp [G.adj_comm]⟩
  obtain ⟨γ, P, hPcard, hPvalid, hPcov⟩ := erdos_518 n hV χ
  let P' : Finset (List V) := P.image (List.map e)
  have hP'_card : (P'.card : ℝ) ≤ Real.sqrt n :=
    (by exact_mod_cast Finset.card_image_le : (P'.card : ℝ) ≤ (P.card : ℝ)).trans hPcard
  have hP'_cov : ∀ x : V, ∃ p ∈ P', x ∈ p := by
    intro x
    obtain ⟨q, hq, hxq⟩ := hPcov (e.symm x)
    exact ⟨q.map e, Finset.mem_image.mpr ⟨q, hq, rfl⟩,
      List.mem_map.mpr ⟨e.symm x, hxq, e.apply_symm_apply x⟩⟩
  cases γ
  · right
    refine ⟨P', hP'_card, ?_, hP'_cov⟩
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    let χV : EdgeColoring V := Sym2.lift ⟨fun u v => decide (G.Adj u v), by intro u v; simp [G.adj_comm]⟩
    have hmqV : IsMonoPath χV false (q.map e) :=
      isMonoPath_map (χ := χV) e e.injective (hPvalid q hq)
    obtain ⟨u, v, w, hw_path, hw_sup⟩ := (isMonoPath_iff_exists_walk_isPath χV false (q.map e)).mp hmqV
    have hsub : colorGraph χV false ≤ Gᶜ := by
      intro a b hab
      refine ⟨hab.1, ?_⟩
      have := hab.2
      change decide (G.Adj a b) = false at this
      exact of_decide_eq_false this
    refine ⟨u, v, w.mapLe hsub, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map]
      simpa using hw_path.support_nodup
    · rw [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map]
      simpa using hw_sup
  · left
    refine ⟨P', hP'_card, ?_, hP'_cov⟩
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    let χV : EdgeColoring V := Sym2.lift ⟨fun u v => decide (G.Adj u v), by intro u v; simp [G.adj_comm]⟩
    have hmqV : IsMonoPath χV true (q.map e) :=
      isMonoPath_map (χ := χV) e e.injective (hPvalid q hq)
    obtain ⟨u, v, w, hw_path, hw_sup⟩ := (isMonoPath_iff_exists_walk_isPath χV true (q.map e)).mp hmqV
    have hsub : colorGraph χV true ≤ G := by
      intro a b hab
      have := hab.2
      change decide (G.Adj a b) = true at this
      exact of_decide_eq_true this
    refine ⟨u, v, w.mapLe hsub, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map]
      simpa using hw_path.support_nodup
    · rw [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map]
      simpa using hw_sup

/-! ## Canonical `Filter.atTop` theorems and unconditional all-`n` `O(√n)` / `Θ(√n)` bounds -/

/-- Canonical threshold-free `Filter.atTop` statement of Erdős Problem #518. -/
theorem erdos_518_eventually :
    ∀ᶠ n in Filter.atTop, ∀ χ : EdgeColoring (Fin n),
      ∃ (γ : Bool) (P : Finset (List (Fin n))),
        (P.card : ℝ) ≤ Real.sqrt n ∧ IsMonoPathCover χ γ P := by
  rw [Filter.eventually_atTop]
  exact ⟨20 ^ 40 + 1, fun n hn χ => erdos_518 n (by omega) χ⟩

/-- Exact value `monoCoverNum n = Nat.sqrt n` eventually as `n → ∞`. -/
theorem erdos_518_exact_eventually :
    ∀ᶠ n in Filter.atTop, monoCoverNum n = Nat.sqrt n := by
  rw [Filter.eventually_atTop]
  exact ⟨20 ^ 40 + 1, fun n hn => erdos_518_exact_cover_number n (by omega)⟩

/-- Canonical `SimpleGraph` `Filter.atTop` formulation of Erdős Problem #518. -/
theorem erdos_518_simpleGraph_eventually :
    ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      (∃ P : Finset (List (Fin n)), (P.card : ℝ) ≤ Real.sqrt n ∧
        (∀ p ∈ P, ∃ (u v : Fin n) (w : G.Walk u v), w.IsPath ∧ w.support = p) ∧
        ∀ x : Fin n, ∃ p ∈ P, x ∈ p) ∨
      (∃ P : Finset (List (Fin n)), (P.card : ℝ) ≤ Real.sqrt n ∧
        (∀ p ∈ P, ∃ (u v : Fin n) (w : Gᶜ.Walk u v), w.IsPath ∧ w.support = p) ∧
        ∀ x : Fin n, ∃ p ∈ P, x ∈ p) := by
  rw [Filter.eventually_atTop]
  refine ⟨20 ^ 40 + 1, fun n hn G => ?_⟩
  classical
  simpa using erdos_518_simpleGraph (V := Fin n) (by simpa using (show 20 ^ 40 < n by omega)) G

/-- Iterative bipartite Ramsey reduction for the unconditional all-`n` `4√n` bound. -/
private lemma four_sqrt_step {n d : ℕ} (hd_pos : 1 ≤ d) (χ : EdgeColoring (Fin n)) :
    ∀ (PR PB : Finset (List (Fin n))),
      (∀ p ∈ PR, IsMonoPath χ false p) →
      (∀ p ∈ PB, IsMonoPath χ true p) →
      PR.biUnion List.toFinset ∪ PB.biUnion List.toFinset = Finset.univ →
      PR.card * d + (Finset.univ \ PR.biUnion List.toFinset).card ≤ n + d →
      PB.card * d + (Finset.univ \ PB.biUnion List.toFinset).card ≤ n + d →
      ∃ (γ : Bool) (P : Finset (List (Fin n))),
        P.card ≤ n / d + 3 * d ∧ IsMonoPathCover χ γ P := by
  intro PR PB hPR hPB hcov hbudR hbudB
  let CR := PR.biUnion List.toFinset
  let CB := PB.biUnion List.toFinset
  let UR := Finset.univ \ CB
  let UB := Finset.univ \ CR
  suffices h : ∀ m : ℕ, ∀ (PR PB : Finset (List (Fin n))),
      (Finset.univ \ PB.biUnion List.toFinset).card + (Finset.univ \ PR.biUnion List.toFinset).card = m →
      (∀ p ∈ PR, IsMonoPath χ false p) →
      (∀ p ∈ PB, IsMonoPath χ true p) →
      PR.biUnion List.toFinset ∪ PB.biUnion List.toFinset = Finset.univ →
      PR.card * d + (Finset.univ \ PR.biUnion List.toFinset).card ≤ n + d →
      PB.card * d + (Finset.univ \ PB.biUnion List.toFinset).card ≤ n + d →
      ∃ (γ : Bool) (P : Finset (List (Fin n))),
        P.card ≤ n / d + 3 * d ∧ IsMonoPathCover χ γ P by
    exact h (UR.card + UB.card) PR PB rfl hPR hPB hcov hbudR hbudB
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro PR PB hm hPR hPB hcov hbudR hbudB
    let CR := PR.biUnion List.toFinset
    let CB := PB.biUnion List.toFinset
    let UR := Finset.univ \ CB
    let UB := Finset.univ \ CR
    have hdisj : Disjoint UR UB := by
      rw [Finset.disjoint_left]
      intro x hxR hxB
      have h1 : x ∉ CB := (Finset.mem_sdiff.mp hxR).2
      have h2 : x ∉ CR := (Finset.mem_sdiff.mp hxB).2
      have hun : x ∈ CR ∪ CB := by rw [hcov]; exact Finset.mem_univ x
      exact (Finset.mem_union.mp hun).elim h2 h1
    by_cases hUR_small : UR.card < 3 * d
    · -- Finish with blue singletons on UR
      let PB' := PB ∪ UR.image (fun v => [v])
      refine ⟨true, PB', ?_, ?_, ?_⟩
      · have hcard_le : PB'.card ≤ PB.card + UR.card := by
          calc PB'.card ≤ PB.card + (UR.image (fun v => [v])).card := Finset.card_union_le _ _
            _ ≤ PB.card + UR.card := Nat.add_le_add_left Finset.card_image_le _
        have hPB_le : PB.card ≤ n / d + 1 := by
          have hbudB' : PB.card * d + UR.card ≤ n + d := hbudB
          by_cases hp0 : PB.card = 0
          · simp [hp0]
          · have hq : (PB.card - 1) * d ≤ n := by
              have : (PB.card - 1) * d + d = PB.card * d := by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ PB.card)]
              omega
            have hle1 : PB.card - 1 ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr hq
            omega
        by_cases hUR_lt_d : UR.card < d
        · have hbound : PB.card + UR.card ≤ n / d + 3 * d := by omega
          omega
        · have hbudB' : PB.card * d + UR.card ≤ n + d := hbudB
          have hPB_le' : PB.card ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
          omega
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hPB p hp
        · rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
          exact isMonoPath_singleton χ true v
      · intro v
        by_cases hv : v ∈ CB
        · rcases Finset.mem_biUnion.mp hv with ⟨p, hp, hvp⟩
          exact ⟨p, Finset.mem_union_left _ hp, List.mem_toFinset.mp hvp⟩
        · exact ⟨[v], Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩), by simp⟩
    · by_cases hUB_small : UB.card < 3 * d
      · -- Finish with red singletons on UB
        let PR' := PR ∪ UB.image (fun v => [v])
        refine ⟨false, PR', ?_, ?_, ?_⟩
        · have hcard_le : PR'.card ≤ PR.card + UB.card := by
            calc PR'.card ≤ PR.card + (UB.image (fun v => [v])).card := Finset.card_union_le _ _
              _ ≤ PR.card + UB.card := Nat.add_le_add_left Finset.card_image_le _
          by_cases hUB_lt_d : UB.card < d
          · have hPR_le : PR.card ≤ n / d + 1 := by
              by_cases hp0 : PR.card = 0
              · simp [hp0]
              · have hq : (PR.card - 1) * d ≤ n := by
                  have : (PR.card - 1) * d + d = PR.card * d := by
                    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ PR.card)]
                  omega
                have hle1 : PR.card - 1 ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr hq
                omega
            omega
          · have hbudR' : PR.card * d + UB.card ≤ n + d := hbudR
            have hPR_le' : PR.card ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
            omega
        · intro p hp
          rcases Finset.mem_union.mp hp with hp | hp
          · exact hPR p hp
          · rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
            exact isMonoPath_singleton χ false v
        · intro v
          by_cases hv : v ∈ CR
          · rcases Finset.mem_biUnion.mp hv with ⟨p, hp, hvp⟩
            exact ⟨p, Finset.mem_union_left _ hp, List.mem_toFinset.mp hvp⟩
          · exact ⟨[v], Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩), by simp⟩
      · -- Both UR and UB have size ≥ 3 * d: apply bip_ramsey_even with N = 3 * d, a = d.
        obtain ⟨A0, hA0_sub, hA0_card⟩ := Finset.exists_subset_card_eq (s := UR) (n := 3 * d) (by omega)
        obtain ⟨B0, hB0_sub, hB0_card⟩ := Finset.exists_subset_card_eq (s := UB) (n := 3 * d) (by omega)
        have hAB_disj : Disjoint A0 B0 := hdisj.mono hA0_sub hB0_sub
        rcases bip_ramsey_even χ false A0 B0 hAB_disj (3 * d) d hA0_card hB0_card (by omega) with
          ⟨R, hR_path, hR_sub, hR_alt, hR_len⟩ | ⟨Q, hQ_path, hQ_sub, hQ_len⟩
        · -- R is a true (blue) alternating path of length ≥ 2d + 1, so |R ∩ A0| ≥ d.
          have hR_true : IsMonoPath χ true R := by simpa using hR_path
          have hdiff := (alt_chain_card_diff hAB_disj R hR_sub hR_alt).2
          have hsum_len : (R.filter (· ∈ A0)).length + (R.filter (· ∈ B0)).length = R.length := by
            have hall : ∀ x ∈ R, x ∈ A0 ∨ x ∈ B0 := fun x hx => Finset.mem_union.mp (hR_sub x hx)
            have hind : ∀ l : List (Fin n), (∀ x ∈ l, x ∈ A0 ∨ x ∈ B0) →
                (l.filter (· ∈ A0)).length + (l.filter (· ∈ B0)).length = l.length := by
              intro l hl
              induction l with
              | nil => simp
              | cons x xs ihxs =>
                have hx := hl x (by simp)
                have hxs := ihxs (fun y hy => hl y (List.mem_cons_of_mem x hy))
                by_cases hxA : x ∈ A0
                · have hxB : x ∉ B0 := Finset.disjoint_left.mp hAB_disj hxA
                  simp [hxA, hxB]; omega
                · have hxB : x ∈ B0 := hx.resolve_left hxA
                  simp [hxA, hxB]; omega
            exact hind R hall
          have hRA_len : d ≤ (R.filter (· ∈ A0)).length := by omega
          have hRA_card : d ≤ (R.toFinset ∩ A0).card := by
            have hnodup : (R.filter (· ∈ A0)).Nodup := hR_true.2.1.filter _
            have heq : (R.filter (· ∈ A0)).toFinset = R.toFinset ∩ A0 := by
              ext x; simp
            rw [← heq, List.toFinset_card_of_nodup hnodup]
            exact hRA_len
          let PB' := insert R PB
          have hPB'_card : PB'.card ≤ PB.card + 1 := Finset.card_insert_le R PB
          have hCB'_eq : PB'.biUnion List.toFinset = CB ∪ R.toFinset := by
            rw [Finset.biUnion_insert, Finset.union_comm]
          have hUR'_eq : Finset.univ \ PB'.biUnion List.toFinset = UR \ R.toFinset := by
            ext x; simp [hCB'_eq, UR, CB]
          have hUR'_card : (Finset.univ \ PB'.biUnion List.toFinset).card ≤ UR.card - d := by
            rw [hUR'_eq]
            have hsub_inter : R.toFinset ∩ A0 ⊆ UR ∩ R.toFinset := by
              intro x hx
              exact Finset.mem_inter.mpr ⟨hA0_sub (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
            have hcard_inter : d ≤ (UR ∩ R.toFinset).card := hRA_card.trans (Finset.card_le_card hsub_inter)
            have hsdiff := Finset.card_sdiff_add_card_inter UR R.toFinset
            omega
          have hcov' : PR.biUnion List.toFinset ∪ PB'.biUnion List.toFinset = Finset.univ := by
            ext x
            have hx := Finset.ext_iff.mp hcov x
            simp only [hCB'_eq, Finset.mem_union, Finset.mem_univ, iff_true] at hx ⊢
            tauto
          have hbudB' : PB'.card * d + (Finset.univ \ PB'.biUnion List.toFinset).card ≤ n + d := by
            have hmul : PB'.card * d ≤ PB.card * d + d := by
              calc PB'.card * d ≤ (PB.card + 1) * d := Nat.mul_le_mul_right d hPB'_card
                _ = PB.card * d + d := by ring
            have hbudB0 : PB.card * d + UR.card ≤ n + d := hbudB
            have hd_le_UR : d ≤ UR.card := by omega
            omega
          have hdec : (Finset.univ \ PB'.biUnion List.toFinset).card + UB.card < m := by
            have hd_le_UR : d ≤ UR.card := by omega
            have hm_eq : UR.card + UB.card = m := hm
            omega
          exact ih ((Finset.univ \ PB'.biUnion List.toFinset).card + UB.card) hdec
            PR PB' rfl hPR
            (fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact hR_true
              · exact hPB p hp)
            hcov' hbudR hbudB'
        · -- Q is a false (red) path of length ≥ 4d, so |Q ∩ B0| ≥ d.
          have hQB_card : d ≤ (Q.toFinset ∩ B0).card := by
            have hQ_card : 4 * d ≤ Q.toFinset.card := by
              rw [List.toFinset_card_of_nodup hQ_path.2.1]; omega
            have hQ_sub_union : Q.toFinset ⊆ A0 ∪ B0 := by
              intro x hx; exact hQ_sub x (List.mem_toFinset.mp hx)
            have hle : Q.toFinset.card ≤ (Q.toFinset ∩ A0).card + (Q.toFinset ∩ B0).card := by
              have hu : Q.toFinset = (Q.toFinset ∩ A0) ∪ (Q.toFinset ∩ B0) := by
                ext x; simp only [Finset.mem_union, Finset.mem_inter]
                exact ⟨fun hx => by
                  rcases Finset.mem_union.mp (hQ_sub_union hx) with hA | hB
                  · exact Or.inl ⟨hx, hA⟩
                  · exact Or.inr ⟨hx, hB⟩,
                  fun h => h.elim (fun h => h.1) (fun h => h.1)⟩
              conv_lhs => rw [hu]
              exact Finset.card_union_le _ _
            have hQA_le : (Q.toFinset ∩ A0).card ≤ 3 * d := by
              calc (Q.toFinset ∩ A0).card ≤ A0.card := Finset.card_le_card Finset.inter_subset_right
                _ = 3 * d := hA0_card
            omega
          let PR' := insert Q PR
          have hPR'_card : PR'.card ≤ PR.card + 1 := Finset.card_insert_le Q PR
          have hCR'_eq : PR'.biUnion List.toFinset = CR ∪ Q.toFinset := by
            rw [Finset.biUnion_insert, Finset.union_comm]
          have hUB'_eq : Finset.univ \ PR'.biUnion List.toFinset = UB \ Q.toFinset := by
            ext x; simp [hCR'_eq, UB, CR]
          have hUB'_card : (Finset.univ \ PR'.biUnion List.toFinset).card ≤ UB.card - d := by
            rw [hUB'_eq]
            have hsub_inter : Q.toFinset ∩ B0 ⊆ UB ∩ Q.toFinset := by
              intro x hx
              exact Finset.mem_inter.mpr ⟨hB0_sub (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
            have hcard_inter : d ≤ (UB ∩ Q.toFinset).card := hQB_card.trans (Finset.card_le_card hsub_inter)
            have hsdiff := Finset.card_sdiff_add_card_inter UB Q.toFinset
            omega
          have hcov' : PR'.biUnion List.toFinset ∪ PB.biUnion List.toFinset = Finset.univ := by
            ext x
            have hx := Finset.ext_iff.mp hcov x
            simp only [hCR'_eq, Finset.mem_union, Finset.mem_univ, iff_true] at hx ⊢
            tauto
          have hbudR' : PR'.card * d + (Finset.univ \ PR'.biUnion List.toFinset).card ≤ n + d := by
            have hmul : PR'.card * d ≤ PR.card * d + d := by
              calc PR'.card * d ≤ (PR.card + 1) * d := Nat.mul_le_mul_right d hPR'_card
                _ = PR.card * d + d := by ring
            have hbudR0 : PR.card * d + UB.card ≤ n + d := hbudR
            have hd_le_UB : d ≤ UB.card := by omega
            omega
          have hdec : UR.card + (Finset.univ \ PR'.biUnion List.toFinset).card < m := by
            have hd_le_UB : d ≤ UB.card := by omega
            have hm_eq : UR.card + UB.card = m := hm
            omega
          exact ih (UR.card + (Finset.univ \ PR'.biUnion List.toFinset).card) hdec
            PR' PB rfl
            (fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact hQ_path
              · exact hPR p hp)
            hPB hcov' hbudR' hbudB

/-- **Unconditional all-`n` multiplicative upper bound:** for every `n : ℕ` (no threshold!)
and every 2-edge-coloring `χ` of `K_n`, some color covers all vertices using at most
`4 * √n` monochromatic paths. -/
theorem erdos_gyarfas_linear_sqrt_all_n (n : ℕ) (χ : EdgeColoring (Fin n)) :
    ∃ (γ : Bool) (P : Finset (List (Fin n))),
      (P.card : ℝ) ≤ 4 * Real.sqrt n ∧ IsMonoPathCover χ γ P := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨true, ∅, by simp, fun _ h => (Finset.notMem_empty _ h).elim, fun v => Fin.elim0 v⟩
  · let d := Nat.sqrt n
    have hd_pos : 1 ≤ d := Nat.le_sqrt.mpr (by omega)
    have hd_sq_le : d * d ≤ n := Nat.sqrt_le n
    have hn_lt_succ : n < (d + 1) * (d + 1) := Nat.lt_succ_sqrt n
    have hn_le_9d2 : n ≤ 9 * (d * d) := by nlinarith
    obtain ⟨pR, pB, hR, hB, _, hcov⟩ := gerencser_gyarfas_partition χ Finset.univ
    let PR : Finset (List (Fin n)) := if pR = [] then ∅ else {pR}
    let PB : Finset (List (Fin n)) := if pB = [] then ∅ else {pB}
    have hPR_valid : ∀ p ∈ PR, IsMonoPath χ false p := by
      intro p hp
      by_cases hnil : pR = []
      · simp [PR, hnil] at hp
      · simp only [PR, ite_eq_right hnil, Finset.mem_singleton] at hp
        subst hp; exact ⟨hnil, hR⟩
    have hPB_valid : ∀ p ∈ PB, IsMonoPath χ true p := by
      intro p hp
      by_cases hnil : pB = []
      · simp [PB, hnil] at hp
      · simp only [PB, ite_eq_right hnil, Finset.mem_singleton] at hp
        subst hp; exact ⟨hnil, hB⟩
    have hcov_un : PR.biUnion List.toFinset ∪ PB.biUnion List.toFinset = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_biUnion, List.mem_toFinset]
      rcases (hcov v).mpr (Finset.mem_univ v) with hvR | hvB
      · have hnil : pR ≠ [] := by intro h; simp [h] at hvR
        exact Or.inl ⟨pR, by simp [PR, hnil], hvR⟩
      · have hnil : pB ≠ [] := by intro h; simp [h] at hvB
        exact Or.inr ⟨pB, by simp [PB, hnil], hvB⟩
    have hPR_c1 : PR.card ≤ 1 := by by_cases h : pR = [] <;> simp [PR, h]
    have hPB_c1 : PB.card ≤ 1 := by by_cases h : pB = [] <;> simp [PB, h]
    have hbudR : PR.card * d + (Finset.univ \ PR.biUnion List.toFinset).card ≤ n + d := by
      have h1 : (Finset.univ \ PR.biUnion List.toFinset).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ \ PR.biUnion List.toFinset)
      have h2 : PR.card * d ≤ d := by simpa using Nat.mul_le_mul_right d hPR_c1
      omega
    have hbudB : PB.card * d + (Finset.univ \ PB.biUnion List.toFinset).card ≤ n + d := by
      have h1 : (Finset.univ \ PB.biUnion List.toFinset).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ \ PB.biUnion List.toFinset)
      have h2 : PB.card * d ≤ d := by simpa using Nat.mul_le_mul_right d hPB_c1
      omega
    obtain ⟨γ, P, hP_le, hP_cov⟩ := four_sqrt_step hd_pos χ PR PB hPR_valid hPB_valid hcov_un hbudR hbudB
    refine ⟨γ, P, ?_, hP_cov⟩
    have hnat : d * (n / d + 3 * d) ≤ n + 3 * (d * d) := by
      have := Nat.mul_div_le n d
      linarith
    have hreal_d_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hPR_le : (P.card : ℝ) ≤ ((n / d + 3 * d : ℕ) : ℝ) := by exact_mod_cast hP_le
    have hsq_ineq : ((n : ℝ) + 3 * (d : ℝ) ^ 2) ^ 2 ≤ (4 * (d : ℝ) * Real.sqrt n) ^ 2 := by
      have hsq_n : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      have hlo : (d : ℝ) ^ 2 ≤ (n : ℝ) := by
        have : ((d * d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_sq_le
        push_cast at this; linarith
      have hhi : (n : ℝ) ≤ 9 * (d : ℝ) ^ 2 := by
        have : (n : ℝ) ≤ ((9 * (d * d) : ℕ) : ℝ) := by exact_mod_cast hn_le_9d2
        push_cast at this; linarith
      have hprod : 0 ≤ ((n : ℝ) - (d : ℝ) ^ 2) * (9 * (d : ℝ) ^ 2 - (n : ℝ)) := by nlinarith
      nlinarith
    have hlin : (n : ℝ) + 3 * (d : ℝ) ^ 2 ≤ 4 * (d : ℝ) * Real.sqrt n := by
      nlinarith [show 0 ≤ (n : ℝ) + 3 * (d : ℝ) ^ 2 by positivity,
                 show 0 ≤ 4 * (d : ℝ) * Real.sqrt n by positivity]
    have hmul_le : (d : ℝ) * (P.card : ℝ) ≤ 4 * (d : ℝ) * Real.sqrt n := by
      have h1 : (d : ℝ) * ((n / d + 3 * d : ℕ) : ℝ) ≤ (n : ℝ) + 3 * (d : ℝ) ^ 2 := by
        have hcast : ((d * (n / d + 3 * d) : ℕ) : ℝ) ≤ ((n + 3 * (d * d) : ℕ) : ℝ) := by exact_mod_cast hnat
        have hring : ((d * (n / d + 3 * d) : ℕ) : ℝ) = (d : ℝ) * ((n / d + 3 * d : ℕ) : ℝ) := by push_cast; ring
        have hring2 : ((n + 3 * (d * d) : ℕ) : ℝ) = (n : ℝ) + 3 * (d : ℝ) ^ 2 := by push_cast; ring
        linarith
      nlinarith
    nlinarith

/-- **Unconditional all-`n` bound on `monoCoverNum`:** `monoCoverNum n ≤ 4 * √n` for every `n : ℕ`. -/
theorem monoCoverNum_le_four_sqrt (n : ℕ) : (monoCoverNum n : ℝ) ≤ 4 * Real.sqrt n := by
  have hle : monoCoverNum n ≤ Nat.floor (4 * Real.sqrt n) := by
    apply csSup_le (monoCoverNum_nonempty n)
    rintro _ ⟨χ, rfl⟩
    obtain ⟨γ, P, hcard, hcov⟩ := erdos_gyarfas_linear_sqrt_all_n n χ
    have h1 : monoCoverNumOn χ ≤ P.card := monoCoverNumOn_le_of_cover hcov
    have h2 : P.card ≤ Nat.floor (4 * Real.sqrt n) := Nat.le_floor hcard
    exact h1.trans h2
  have hreal : (monoCoverNum n : ℝ) ≤ (Nat.floor (4 * Real.sqrt n) : ℝ) := by exact_mod_cast hle
  exact hreal.trans (Nat.floor_le (by positivity))

/-- **Asymptotic tight order:** `monoCoverNum n = Θ(√n)` as `n → ∞`. -/
theorem monoCoverNum_isTheta_sqrt :
    (fun n : ℕ => (monoCoverNum n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => Real.sqrt n) := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 4 ?_
    rw [Filter.eventually_atTop]
    refine ⟨0, fun n _ => ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact monoCoverNum_le_four_sqrt n
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hlo : (Nat.sqrt n : ℝ) ≤ (monoCoverNum n : ℝ) := by
      exact_mod_cast erdos_gyarfas_lower_bound n hn
    have hlt : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := by
      have h1 : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
        have hnat := Nat.lt_succ_sqrt n
        have hc : (n : ℝ) < ((Nat.sqrt n + 1) * (Nat.sqrt n + 1) : ℕ) := by exact_mod_cast hnat
        have hr : (((Nat.sqrt n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) = ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
          push_cast; ring
        linarith
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n]
    have hd1 : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast Nat.le_sqrt.mpr (by omega)
    linarith

end JSP415
