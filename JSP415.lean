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

end JSP415
