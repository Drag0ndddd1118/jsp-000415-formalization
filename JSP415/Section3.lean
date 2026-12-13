/-
JSP-000415 / Erdős Problem #518 — Section 3 Lemmas (Pokrovskiy–Versteegen–Williams, arXiv:2409.03623v2)

Implements:
- Lemma 3.1 (`lemma_reduction` & `lemma_reduction_single`) with strict inequality `<`.
- Lemma 3.2 (`lemma_long_path`).
- Lemma 3.3 (`lemma_Y_bound`).
- Proposition 3.4 (`prop_additive_bound`): `∀ n, (monoCoverNum n : ℝ) < Real.sqrt n + 20^4`.
-/
import JSP415.Bipartite

namespace JSP415

/-! ### Helper: `√n` bounds -/

private lemma sqrt_sub_le_sqrt_sub {n s d : ℝ} (hd : 0 ≤ d) (hn : d ^ 2 ≤ n)
    (hs : 2 * d * Real.sqrt n ≤ s) (_hsn : s ≤ n) :
    Real.sqrt (n - s) ≤ Real.sqrt n - d := by
  have hd_le : d ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt hn
    rwa [Real.sqrt_sq hd] at this
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith, ?_⟩
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by nlinarith)
  nlinarith

private lemma getElem_pred_succ {α : Type*} (l : List α) {i : ℕ} (hi1 : 1 ≤ i)
    (h1 : i - 1 + 1 < l.length) (h2 : i < l.length) : l[i - 1 + 1]'h1 = l[i]'h2 := by
  cases i with
  | zero => omega
  | succ k => rfl

private lemma pairwise_isChain {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, List.Pairwise R l → List.IsChain R l
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, h => by
      obtain ⟨hab, hbt⟩ := List.pairwise_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨hab b List.mem_cons_self, pairwise_isChain hbt⟩

private lemma long_path_arith_bounds {n : ℝ} {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hn : (10 ^ 4 : ℝ) * Δ ^ 4 < n) (hs : Real.sqrt n ^ 2 = n)
    (h4 : Real.sqrt (Real.sqrt n) ^ 2 = Real.sqrt n)
    (_hs_pos : 0 < Real.sqrt n) (h4_pos : 0 < Real.sqrt (Real.sqrt n)) :
    10 * Δ ≤ Real.sqrt (Real.sqrt n) ∧
    100 * Δ ^ 2 ≤ Real.sqrt n ∧
    2 * Δ * Real.sqrt n + 1 < n / 2 - 1 ∧
    (3 : ℝ) ≤ Δ * Real.sqrt n ∧
    14 * Δ * Real.sqrt n < n ∧
    14 * Δ * Real.sqrt n ≤ 16 * Δ ^ 2 * Real.sqrt n ∧
    0 < Real.sqrt n - 5 * Δ * Real.sqrt (Real.sqrt n) ∧
    n ≤ (Real.sqrt n + 10 * Δ * Real.sqrt (Real.sqrt n)) *
        (Real.sqrt n - 5 * Δ * Real.sqrt (Real.sqrt n)) := by
  have hΔ2 : Δ ≤ Δ ^ 2 := le_self_pow₀ hΔ (by norm_num)
  have hΔ4 : 1 ≤ Δ ^ 4 := one_le_pow₀ hΔ
  have h1 : (10 * Δ) ^ 2 ≤ Real.sqrt n := by nlinarith
  have h10 : 10 * Δ ≤ Real.sqrt (Real.sqrt n) := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by linarith)] at this
  have h100 : 100 * Δ ^ 2 ≤ Real.sqrt n := by nlinarith
  have hhalf : 2 * Δ * Real.sqrt n + 1 < n / 2 - 1 := by nlinarith
  have h3 : (3 : ℝ) ≤ Δ * Real.sqrt n := by nlinarith
  have h14_lt : 14 * Δ * Real.sqrt n < n := by nlinarith
  have h14_le16 : 14 * Δ * Real.sqrt n ≤ 16 * Δ ^ 2 * Real.sqrt n := by nlinarith
  have hden : 0 < Real.sqrt n - 5 * Δ * Real.sqrt (Real.sqrt n) := by nlinarith
  have hprod : n ≤ (Real.sqrt n + 10 * Δ * Real.sqrt (Real.sqrt n)) *
      (Real.sqrt n - 5 * Δ * Real.sqrt (Real.sqrt n)) := by nlinarith
  exact ⟨h10, h100, hhalf, h3, h14_lt, h14_le16, hden, hprod⟩

private lemma le_of_mul_le_sq {r y s : ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (hsy : s < y) (hry : r * y ≤ s ^ 2) : r ≤ s := by
  nlinarith

private lemma ten_4th_le_half_sqrt {n : ℝ} (h4_sq : Real.sqrt (Real.sqrt n) ^ 2 = Real.sqrt n)
    (h4_gt : 20 < Real.sqrt (Real.sqrt n)) :
    10 * Real.sqrt (Real.sqrt n) ≤ 1 / 2 * Real.sqrt n := by
  have hnn : 0 ≤ Real.sqrt (Real.sqrt n) := by linarith
  nlinarith

private lemma eleven_halves_sqrt_le {n : ℝ} (hs_sq : Real.sqrt n ^ 2 = n)
    (hs_gt : 400 < Real.sqrt n) :
    (11 / 2 : ℝ) * Real.sqrt n ≤ n - (3 / 2 : ℝ) * Real.sqrt n := by
  nlinarith

/-! ### Lemma 3.1: Reduction lemma (strict `<` form) -/

/-- Single-path version of Lemma 3.1 (with explicit `S.Nonempty` so no vacuous `S = ∅` edge case). -/
theorem lemma_reduction_ne {n : ℕ} {C1 C2 : ℝ} (hC1 : 0 < C1) (_hC2 : C2 ≤ C1)
    (hIH : ∀ m < n, (monoCoverNum m : ℝ) < Real.sqrt m + C1)
    (χ : EdgeColoring (Fin n)) (k : ℕ) (S : Finset (Fin n)) (hSne : S.Nonempty)
    (Pr Pb : Finset (List (Fin n)))
    (hPr_card : Pr.card ≤ k) (hPb_card : Pb.card ≤ k)
    (hPr_valid : ∀ p ∈ Pr, IsMonoPath χ false p)
    (hPb_valid : ∀ p ∈ Pb, IsMonoPath χ true p)
    (hPr_cov : ∀ v ∈ S, ∃ p ∈ Pr, v ∈ p)
    (hPb_cov : ∀ v ∈ S, ∃ p ∈ Pb, v ∈ p)
    (hbound : Real.sqrt ((n - S.card : ℕ) : ℝ) + C1 + (k : ℝ) ≤ Real.sqrt n + C2) :
    (monoCoverNumOn χ : ℝ) < Real.sqrt n + C2 := by
  by_cases hSall : S = Finset.univ
  · have hcov : IsMonoPathCover χ false Pr := ⟨hPr_valid, fun v => hPr_cov v (by simp [hSall])⟩
    have hle : monoCoverNumOn χ ≤ k := (monoCoverNumOn_le_of_cover hcov).trans hPr_card
    have hleR : (monoCoverNumOn χ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    have hsq0 : (0 : ℝ) ≤ Real.sqrt ((n - S.card : ℕ) : ℝ) := Real.sqrt_nonneg _
    linarith
  · let R : Finset (Fin n) := Finset.univ \ S
    let m := R.card
    have hm_eq : m = n - S.card := by
      simp [m, R, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hSle : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hm_lt : m < n := by omega
    have e : Fin m ≃ { v : Fin n // v ∈ R } := R.equivFin.symm
    let χ' : EdgeColoring (Fin m) := fun s => χ (Sym2.map (fun i => (e i).val) s)
    obtain ⟨γ, Q, hQ_card, hQ_cov⟩ := exists_cover_eq_monoCoverNumOn χ'
    let Q' : Finset (List (Fin n)) := Q.image (List.map (fun i => (e i).val))
    have hQ'_valid : ∀ p ∈ Q', IsMonoPath χ γ p := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      exact isMonoPath_map (fun i => (e i).val)
        (fun i j hij => e.injective (Subtype.ext hij)) (hQ_cov.1 q hq)
    have hQ'_cov : ∀ v ∈ R, ∃ p ∈ Q', v ∈ p := by
      intro v hv
      obtain ⟨q, hq, hmem⟩ := hQ_cov.2 (e.symm ⟨v, hv⟩)
      refine ⟨q.map (fun i => (e i).val), Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
      refine List.mem_map.mpr ⟨e.symm ⟨v, hv⟩, hmem, ?_⟩
      have := e.apply_symm_apply ⟨v, hv⟩
      simp [this]
    let P_ext : Finset (List (Fin n)) := if γ then Pb else Pr
    have hP_ext_card : P_ext.card ≤ k := by cases γ <;> simp [P_ext, hPr_card, hPb_card]
    have hP_ext_valid : ∀ p ∈ P_ext, IsMonoPath χ γ p := by
      cases γ
      · simpa [P_ext] using hPr_valid
      · simpa [P_ext] using hPb_valid
    have hP_ext_cov : ∀ v ∈ S, ∃ p ∈ P_ext, v ∈ p := by
      cases γ
      · simpa [P_ext] using hPr_cov
      · simpa [P_ext] using hPb_cov
    have hun_cov : IsMonoPathCover χ γ (Q' ∪ P_ext) := by
      refine ⟨fun p hp => ?_, fun v => ?_⟩
      · rcases Finset.mem_union.mp hp with h1 | h2
        · exact hQ'_valid p h1
        · exact hP_ext_valid p h2
      · by_cases hvS : v ∈ S
        · obtain ⟨p, hp, hvp⟩ := hP_ext_cov v hvS
          exact ⟨p, Finset.mem_union_right _ hp, hvp⟩
        · obtain ⟨p, hp, hvp⟩ := hQ'_cov v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩)
          exact ⟨p, Finset.mem_union_left _ hp, hvp⟩
    have hcover_le : monoCoverNumOn χ ≤ monoCoverNum m + k := by
      calc monoCoverNumOn χ
          ≤ (Q' ∪ P_ext).card := monoCoverNumOn_le_of_cover hun_cov
        _ ≤ Q'.card + P_ext.card := Finset.card_union_le _ _
        _ ≤ Q.card + k := add_le_add Finset.card_image_le hP_ext_card
        _ ≤ monoCoverNumOn χ' + k := Nat.add_le_add_right hQ_card k
        _ ≤ monoCoverNum m + k := Nat.add_le_add_right (monoCoverNumOn_le_monoCoverNum χ') k
    have hcover_leR : (monoCoverNumOn χ : ℝ) ≤ (monoCoverNum m : ℝ) + (k : ℝ) := by
      exact_mod_cast hcover_le
    have hIHm := hIH m hm_lt
    rw [show ((n - S.card : ℕ) : ℝ) = (m : ℝ) from by exact_mod_cast hm_eq.symm] at hbound
    linarith

theorem lemma_reduction_single {n : ℕ} {C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : C2 ≤ C1)
    (hIH : ∀ m < n, (monoCoverNum m : ℝ) < Real.sqrt m + C1)
    (χ : EdgeColoring (Fin n)) (γ : Bool) (P Q : List (Fin n))
    (hP : IsMonoPath χ γ P) (hQ : IsMonoPath χ (!γ) Q)
    (S : Finset (Fin n)) (hSP : ∀ v ∈ S, v ∈ P) (hSQ : ∀ v ∈ S, v ∈ Q)
    (hSbig : 2 * (C1 - C2 + 1) * Real.sqrt n ≤ (S.card : ℝ)) :
    (monoCoverNumOn χ : ℝ) < Real.sqrt n + C2 := by
  let Δ := C1 - C2 + 1
  have hΔ : 1 ≤ Δ := by linarith
  have hSne : S.Nonempty := by
    by_cases hn0 : n = 0
    · exfalso
      cases P with
      | nil => exact hP.1 rfl
      | cons x _ => exact Fin.elim0 (hn0 ▸ x)
    · have hpos : 0 < (S.card : ℝ) := by
        have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn0)
        nlinarith
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hSle : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hsq_le : Real.sqrt ((n - S.card : ℕ) : ℝ) + C1 + 1 ≤ Real.sqrt n + C2 := by
    have hcast : ((n - S.card : ℕ) : ℝ) = (n : ℝ) - (S.card : ℝ) := by
      rw [Nat.cast_sub hSle]
    rw [hcast]
    have hΔ_sq : Δ ^ 2 ≤ (n : ℝ) := by
      have h1 : 2 * Δ * Real.sqrt n ≤ (n : ℝ) := hSbig.trans (by exact_mod_cast hSle)
      have h2 : 2 * Δ * Real.sqrt n ≤ Real.sqrt n * Real.sqrt n := by
        rwa [← sq, Real.sq_sqrt (by positivity)]
      have hsq_pos : 0 < Real.sqrt n := by
        have : 0 < n := (Finset.card_pos.mpr hSne).trans_le hSle
        exact Real.sqrt_pos.mpr (by exact_mod_cast this)
      have h3 : 2 * Δ ≤ Real.sqrt n := by nlinarith
      have h4 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    have := sqrt_sub_le_sqrt_sub (by linarith : 0 ≤ Δ) hΔ_sq hSbig (by exact_mod_cast hSle)
    linarith
  cases γ
  · exact lemma_reduction_ne hC1 hC2 hIH χ 1 S hSne {P} {Q}
      (by simp) (by simp) (by simpa using hP) (by simpa using hQ)
      (fun v hv => ⟨P, by simp, hSP v hv⟩) (fun v hv => ⟨Q, by simp, hSQ v hv⟩)
      (by simpa using hsq_le)
  · exact lemma_reduction_ne hC1 hC2 hIH χ 1 S hSne {Q} {P}
      (by simp) (by simp) (by simpa using hQ) (by simpa using hP)
      (fun v hv => ⟨Q, by simp, hSQ v hv⟩) (fun v hv => ⟨P, by simp, hSP v hv⟩)
      (by simpa using hsq_le)

/-! ### Path reversal / subpath helpers for Lemma 3.2 and Lemma 3.3 -/

private lemma chain_reverse_sublist_bound {V : Type*} [DecidableEq V]
    {χ : EdgeColoring V} {γ : Bool} {P : List V} (hP : IsMonoPath χ γ P)
    (y : V) (hy : y ∉ P)
    (hmax : ∀ Q : List V, IsMonoPath χ γ Q → Q.length ≤ P.length) :
    ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i < j →
      (hi1 : i + 1 < P.length) → (hj1 : j + 1 < P.length) →
      χ s(P[i + 1], y) = γ → χ s(P[j + 1], y) = γ →
      χ s(P[i], P[j]) = !γ := by
  intro i j hi hj hij hi1 hj1 hiy hjy
  by_contra hne
  have hcol : χ s(P[i], P[j]) = γ := by cases h : χ s(P[i], P[j]) <;> cases γ <;> simp [h] at hne ⊢
  -- Build P₁ = P.take (i + 1), P₂ = ((P.take (j + 1)).drop (i + 1)).reverse, P₃ = [y], P₄ = P.drop (j + 1)
  let P1 := P.take (i + 1)
  let P2 := ((P.take (j + 1)).drop (i + 1)).reverse
  let P4 := P.drop (j + 1)
  have hsym : ∀ u v : V, χ s(u, v) = γ → χ s(v, u) = γ := fun u v h => by rwa [Sym2.eq_swap]
  have hP1_len : P1.length = i + 1 := by simp [P1]; omega
  have hP2_len : P2.length = j - i := by simp [P2]; omega
  have hP4_len : P4.length = P.length - (j + 1) := by simp [P4]
  have hP1_ne : P1 ≠ [] := by intro h; rw [h] at hP1_len; simp at hP1_len
  have hP2_ne : P2 ≠ [] := by intro h; rw [h] at hP2_len; simp at hP2_len; omega
  have hP4_ne : P4 ≠ [] := by intro h; rw [h] at hP4_len; simp at hP4_len; omega
  have hP1_path : IsAdjPath (fun u v => χ s(u, v) = γ) P1 :=
    ⟨hP1_ne, hP.2.1.sublist (List.take_sublist _ _), hP.2.2.take _⟩
  have hP2_path : IsAdjPath (fun u v => χ s(u, v) = γ) P2 := by
    have hsub : IsAdjPath (fun u v => χ s(u, v) = γ) ((P.take (j + 1)).drop (i + 1)) :=
      ⟨by intro h; simp [P2, h] at hP2_len; omega,
        hP.2.1.sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _)),
        (hP.2.2.take _).drop _⟩
    exact isAdjPath_reverse hsym hsub
  have hP4_path : IsAdjPath (fun u v => χ s(u, v) = γ) P4 :=
    ⟨hP4_ne, hP.2.1.sublist (List.drop_sublist _ _), hP.2.2.drop _⟩
  have hP1_last : P1.getLast hP1_ne = P[i] := by
    have := List.getLast_eq_getElem hP1_ne
    rw [this]; simp [P1, hP1_len]
  have hP2_hd : P2.head hP2_ne = P[j] := by
    rw [List.head_reverse]
    rw [List.getLast_eq_getElem]
    simp [List.getElem_drop, List.getElem_take]
    congr 1; omega
  have hP2_last : P2.getLast hP2_ne = P[i + 1] := by
    rw [List.getLast_reverse]
    rw [List.head_eq_getElem]
    simp [List.getElem_drop, List.getElem_take]
  have hP4_hd : P4.head hP4_ne = P[j + 1] := by
    rw [List.head_eq_getElem]
    simp [P4, List.getElem_drop]
  -- P1 ++ P2.reverse ++ P4 = P, so P1, P2, P4 are pairwise disjoint!
  have h12 : P1 ++ ((P.take (j + 1)).drop (i + 1)) = P.take (j + 1) := by
    have heq : P1 = (P.take (j + 1)).take (i + 1) := by
      simp [P1, List.take_take, Nat.min_eq_left (by omega : i + 1 ≤ j + 1)]
    rw [heq, List.take_append_drop]
  have hP_split : P1 ++ ((P.take (j + 1)).drop (i + 1)) ++ P4 = P := by
    rw [h12]; exact List.take_append_drop (j + 1) P
  have hnodup_split : (P1 ++ ((P.take (j + 1)).drop (i + 1)) ++ P4).Nodup := by
    rw [hP_split]; exact hP.2.1
  have hd12 : P1.Disjoint P2 := by
    have hd := (List.nodup_append.mp (List.nodup_append.mp hnodup_split).1).2.2
    intro v hv1 hv2; exact hd v hv1 v (List.mem_reverse.mp hv2) rfl
  have hP12 := isAdjPath_append hP1_path hP2_path hd12 (by rw [hP1_last, hP2_hd]; exact hcol)
  have hd12y : (P1 ++ P2).Disjoint [y] := by
    intro v hv1 hv2
    simp only [List.mem_singleton] at hv2; subst hv2
    apply hy
    rcases List.mem_append.mp hv1 with h1 | h2
    · exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_reverse.mp h2))
  have hP12y := isAdjPath_append hP12 (isAdjPath_singleton _ y) hd12y
    (by simp [List.getLast_append_of_ne_nil _ hP2_ne, hP2_last]; exact hiy)
  have hd12y4 : ((P1 ++ P2) ++ [y]).Disjoint P4 := by
    intro v hv1 hv4
    rcases List.mem_append.mp hv1 with hv12 | hvy
    · have hd := (List.nodup_append.mp hnodup_split).2.2
      rcases List.mem_append.mp hv12 with hv1' | hv2'
      · exact hd v (List.mem_append_left _ hv1') v hv4 rfl
      · exact hd v (List.mem_append_right _ (List.mem_reverse.mp hv2')) v hv4 rfl
    · simp only [List.mem_singleton] at hvy; subst hvy
      exact hy (List.mem_of_mem_drop hv4)
  have hnew := isAdjPath_append hP12y hP4_path hd12y4
    (by simp [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), hP4_hd]; rwa [Sym2.eq_swap])
  have hnew_len : (((P1 ++ P2) ++ [y]) ++ P4).length = P.length + 1 := by
    simp only [List.length_append, List.length_singleton, hP1_len, hP2_len, hP4_len]
    omega
  have := hmax (((P1 ++ P2) ++ [y]) ++ P4) hnew
  omega

/-- Lemma 3.2 of `arXiv:2409.03623v2` (with strict `f(n, χ) ≥ √n + C₂` hypothesis). -/
theorem lemma_long_path {n : ℕ} {C1 C2 : ℝ} (hC1 : 0 < C1) (_hC2_nn : 0 ≤ C2) (hC2 : C2 ≤ C1)
    (hn : (10 ^ 4 : ℝ) * (C1 - C2 + 1) ^ 4 < (n : ℝ))
    (hIH : ∀ m < n, (monoCoverNum m : ℝ) < Real.sqrt m + C1)
    (χ : EdgeColoring (Fin n)) (hbad : Real.sqrt n + C2 ≤ (monoCoverNumOn χ : ℝ)) :
    ∃ (γ : Bool) (P : List (Fin n)),
      IsMonoPath χ γ P ∧
      let Y := Finset.univ \ P.toFinset
      (Y.card : ℝ) ≤ Real.sqrt n + 10 * (C1 - C2 + 1) * Real.sqrt (Real.sqrt n) ∧
      ∀ y ∈ Y, ((P.toFinset.filter (fun x => χ s(x, y) = γ)).card : ℝ) ≤
        2 * (C1 - C2 + 1) * Real.sqrt n := by
  set Δ := C1 - C2 + 1
  have hΔ_ge1 : 1 ≤ Δ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Δ ^ 4 := one_le_pow₀ hΔ_ge1
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have h4th_pos : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr hsqrt_pos
  have h4th_sq : Real.sqrt (Real.sqrt n) ^ 2 = Real.sqrt n := Real.sq_sqrt (le_of_lt hsqrt_pos)
  obtain ⟨h10Δ_le_4th, h100Δ2_le_sqrt, h2Δ_half, h3_le_Δsq, h14_lt, h14_le16, hden_pos, hfrac_mul⟩ :=
    long_path_arith_bounds hΔ_ge1 hn hsqrt_sq h4th_sq hsqrt_pos h4th_pos
  have hn_ge2 : 2 ≤ n := by
    have h1 : (1 : ℝ) ≤ Δ ^ 4 := one_le_pow₀ hΔ_ge1
    have : (10 ^ 4 : ℝ) < (n : ℝ) := by nlinarith
    have : 10000 < n := by exact_mod_cast this
    omega
  -- Step 1: Gerencsér–Gyárfás half-path Q
  obtain ⟨γ, Q, hQ, hQlen⟩ := gerencser_gyarfas_half_path χ (by simpa using hn_ge2)
  have hQlen' : Q.length = n / 2 := by simpa using hQlen
  have hQcard : Q.toFinset.card = n / 2 := by rw [List.toFinset_card_of_nodup hQ.2.1, hQlen']
  -- Pick W ⊆ univ \ Q.toFinset of size n / 2
  let rest := Finset.univ \ Q.toFinset
  have hrest_card : rest.card = n - n / 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hQcard]
  obtain ⟨wList, hw_nd, hw_mem, hw_len⟩ := exists_nodup_sublist rest (n / 2) (by omega)
  let W := wList.toFinset
  have hWcard : W.card = n / 2 := by rw [List.toFinset_card_of_nodup hw_nd, hw_len]
  have hQW_disj : Disjoint Q.toFinset W := by
    rw [Finset.disjoint_left]; intro x hxQ hxW
    exact (Finset.mem_sdiff.mp (hw_mem x (List.mem_toFinset.mp hxW))).2 hxQ
  -- Step 2: Apply bip_ramsey_even with a = ⌈2 * Δ * √n⌉
  let a := Nat.ceil (2 * Δ * Real.sqrt n)
  have ha_ge : 2 * Δ * Real.sqrt n ≤ (a : ℝ) := Nat.le_ceil _
  have ha_lt_real : (a : ℝ) < 2 * Δ * Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
  have ha_lt : a < n / 2 := by
    have h1 : (2 * Δ * Real.sqrt n + 1) < (n / 2 : ℕ) := by
      have hhalf : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ 2 * (n / 2) + 1 := by omega
        have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      linarith
    exact_mod_cast ha_lt_real.trans h1
  have hno_long_ng : ∀ R : List (Fin n), IsMonoPath χ (!γ) R →
      (∀ v ∈ R, v ∈ Q.toFinset ∪ W) →
      R.IsChain (fun u v => (u ∈ Q.toFinset ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ Q.toFinset)) →
      2 * a + 1 ≤ R.length → False := by
    intro R hR hRsub hRalt hRlen
    have hsum : (R.filter (· ∈ Q.toFinset)).length + (R.filter (· ∈ W)).length = R.length := by
      have aux : ∀ (l : List (Fin n)), (∀ x ∈ l, x ∈ Q.toFinset ∪ W) →
          (l.filter (· ∈ Q.toFinset)).length + (l.filter (· ∈ W)).length = l.length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih' =>
          intro hsub
          have ih'' := ih' (fun z hz => hsub z (List.mem_cons_of_mem x hz))
          by_cases hxQ : x ∈ Q.toFinset
          · have hxW : x ∉ W := Finset.disjoint_left.mp hQW_disj hxQ
            simp only [List.filter_cons, decide_eq_true_eq.mpr hxQ,
              decide_eq_false_iff_not.mpr hxW, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · have hxW : x ∈ W := (Finset.mem_union.mp (hsub x List.mem_cons_self)).resolve_left hxQ
            simp only [List.filter_cons, decide_eq_false_iff_not.mpr hxQ,
              decide_eq_true_eq.mpr hxW, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
      exact aux R hRsub
    have hdiff := alt_chain_card_diff hQW_disj R hRsub hRalt
    let S := (R.filter (· ∈ Q.toFinset)).toFinset
    have hScard : S.card = (R.filter (· ∈ Q.toFinset)).length :=
      List.toFinset_card_of_nodup (hR.2.1.filter _)
    have hSa : a ≤ S.card := by omega
    have hSQ : ∀ v ∈ S, v ∈ Q := fun v hv =>
      List.mem_toFinset.mp (by simpa using (List.mem_filter.mp (List.mem_toFinset.mp hv)).2)
    have hSR : ∀ v ∈ S, v ∈ R := fun v hv =>
      (List.mem_filter.mp (List.mem_toFinset.mp hv)).1
    have hSbig : 2 * (C1 - C2 + 1) * Real.sqrt n ≤ (S.card : ℝ) :=
      ha_ge.trans (by exact_mod_cast hSa)
    have hcontra := lemma_reduction_single hC1 hC2 hIH χ γ Q R hQ hR S hSQ hSR hSbig
    linarith
  -- Step 3: Pick a maximum-length γ-path P in Fin n
  let : DecidablePred (fun k => ∃ P : List (Fin n), IsMonoPath χ γ P ∧ P.length = k) := Classical.decPred _
  let lens : Finset ℕ := (Finset.range (n + 1)).filter (fun k => ∃ P : List (Fin n), IsMonoPath χ γ P ∧ P.length = k)
  have hlens_ne : lens.Nonempty := by
    refine ⟨Q.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Q, hQ, rfl⟩⟩
    have := List.toFinset_card_of_nodup hQ.2.1
    have := Finset.card_le_univ Q.toFinset
    simp at this; omega
  let Lmax := lens.max' hlens_ne
  obtain ⟨P, hP, hPlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem lens hlens_ne)).2
  have hPmax : ∀ P' : List (Fin n), IsMonoPath χ γ P' → P'.length ≤ P.length := by
    intro P' hP'
    have hP'_le : P'.length ≤ n := by
      rw [← List.toFinset_card_of_nodup hP'.2.1]
      simpa using Finset.card_le_univ P'.toFinset
    have hmem : P'.length ∈ lens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), P', hP', rfl⟩
    have := Finset.le_max' lens P'.length hmem
    omega
  -- Check that Lmax ≥ n - 5 * Δ * √n from Step 2
  have hPlen_ge : (n : ℝ) - 5 * Δ * Real.sqrt n ≤ (P.length : ℝ) := by
    have hram := bip_ramsey_even χ γ Q.toFinset W hQW_disj (n / 2) a hQcard hWcard ha_lt
    rcases hram with ⟨R, hR, hRsub, hRalt, hRlen⟩ | ⟨Q', hQ', _, hQ'len⟩
    · exact absurd hRlen (hno_long_ng R hR hRsub hRalt)
    · have hle := hPmax Q' hQ'
      have h1 : 2 * (n / 2 - a) ≤ P.length := hQ'len.trans hle
      have hnat : n ≤ 2 * (n / 2 - a) + 2 * a + 1 := by omega
      have hcast : (n : ℝ) ≤ ((2 * (n / 2 - a) : ℕ) : ℝ) + 2 * (a : ℝ) + 1 := by
        exact_mod_cast hnat
      have h3 : ((2 * (n / 2 - a) : ℕ) : ℝ) ≤ (P.length : ℝ) := by exact_mod_cast h1
      linarith
  let X := P.toFinset
  let Y := Finset.univ \ X
  have hXcard : X.card = P.length := List.toFinset_card_of_nodup hP.2.1
  have hXY_sum : X.card + Y.card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]
    have : X.card ≤ n := by simpa using Finset.card_le_univ X
    omega
  have hY_le_5 : (Y.card : ℝ) ≤ 5 * Δ * Real.sqrt n := by
    have : (X.card : ℝ) + (Y.card : ℝ) = (n : ℝ) := by exact_mod_cast hXY_sum
    have : (X.card : ℝ) = (P.length : ℝ) := by exact_mod_cast hXcard
    linarith
  -- Step 4: Every y ∈ Y has ≤ 2 * Δ * √n γ-neighbors in X
  have hdeg_bound : ∀ y ∈ Y, ((X.filter (fun x => χ s(x, y) = γ)).card : ℝ) ≤ 2 * Δ * Real.sqrt n := by
    intro y hy
    have hy_not_P : y ∉ P := by simpa [Y, X] using hy
    by_contra hgt; push Not at hgt
    let B := X.filter (fun x => χ s(x, y) = γ)
    -- Every x ∈ B appears at index i ≥ 1 on P (since P cannot be extended at front)
    have hidx_pos : ∀ (i : ℕ) (hi : i < P.length), P[i] ∈ B → 1 ≤ i := by
      intro i hi hB
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      have hcol : χ s(y, P.head hP.1) = γ := by
        rw [List.head_eq_getElem, Sym2.eq_swap]; exact (Finset.mem_filter.mp hB).2
      have hnew := isAdjPath_append (isAdjPath_singleton _ y) hP
        (by intro v hv1 hv2; simp at hv1; subst hv1; exact hy_not_P hv2)
        (by simp; exact hcol)
      have := hPmax ([y] ++ P) hnew
      simp at this
    -- Map each index i of B to P[i - 1] ∈ B⁻ ⊆ X
    let idxs := (Finset.range P.length).filter (fun i =>
      ∃ hi : i < P.length, P[i] ∈ B)
    have hidxs_card : idxs.card = B.card := by
      apply Finset.card_bij (fun i hi => P[i]'(by
        have := (Finset.mem_filter.mp hi).1; exact Finset.mem_range.mp this))
      · intro i hi; obtain ⟨_, hmem⟩ := (Finset.mem_filter.mp hi).2; exact hmem
      · intro i hi j hj hij
        have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        exact (List.Nodup.getElem_inj_iff hP.2.1).mp hij
      · intro x hx
        have hxP : x ∈ P := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxP
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hx⟩, rfl⟩
    let predIdxs := idxs.image (fun i => i - 1)
    have hpred_card : predIdxs.card = B.card := by
      rw [Finset.card_image_of_injOn, hidxs_card]
      intro i hi j hj hij
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (Finset.mem_filter.mp hj).2
      have hp1 := hidx_pos i h1.1 h1.2
      have hp2 := hidx_pos j h2.1 h2.2
      dsimp only at hij
      omega
    let Bpred := (predIdxs.attach.image (fun p => P[p.val]'(by
      rcases Finset.mem_image.mp p.property with ⟨i, hi, hi_eq⟩
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)))
    have hBpred_card : Bpred.card = B.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach, hpred_card]
      intro p1 p2 hp
      apply Subtype.ext
      exact (List.Nodup.getElem_inj_iff hP.2.1).mp hp
    have hBpred_sub : ∀ v ∈ Bpred, v ∈ P := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
      exact List.getElem_mem _
    have hBpred_clique : ∀ u ∈ Bpred, ∀ v ∈ Bpred, u ≠ v → χ s(u, v) = !γ := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨⟨i0, hi0_mem⟩, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨⟨j0, hj0_mem⟩, _, rfl⟩
      rcases Finset.mem_image.mp hi0_mem with ⟨i1, hi1_mem, rfl⟩
      rcases Finset.mem_image.mp hj0_mem with ⟨j1, hj1_mem, rfl⟩
      obtain ⟨hi1_lt, hi1_B⟩ := (Finset.mem_filter.mp hi1_mem).2
      obtain ⟨hj1_lt, hj1_B⟩ := (Finset.mem_filter.mp hj1_mem).2
      have hi_pos := hidx_pos i1 hi1_lt hi1_B
      have hj_pos := hidx_pos j1 hj1_lt hj1_B
      have hne_idx : i1 - 1 ≠ j1 - 1 := fun heq => huv (by simp [heq])
      by_cases hlt : i1 - 1 < j1 - 1
      · have h := chain_reverse_sublist_bound hP y hy_not_P hPmax (i1 - 1) (j1 - 1)
          (by omega) (by omega) hlt (by omega) (by omega)
          (by rw [getElem_pred_succ P hi_pos (by omega) hi1_lt]; exact (Finset.mem_filter.mp hi1_B).2)
          (by rw [getElem_pred_succ P hj_pos (by omega) hj1_lt]; exact (Finset.mem_filter.mp hj1_B).2)
        exact h
      · have hgt' : j1 - 1 < i1 - 1 := by omega
        have h := chain_reverse_sublist_bound hP y hy_not_P hPmax (j1 - 1) (i1 - 1)
          (by omega) (by omega) hgt' (by omega) (by omega)
          (by rw [getElem_pred_succ P hj_pos (by omega) hj1_lt]; exact (Finset.mem_filter.mp hj1_B).2)
          (by rw [getElem_pred_succ P hi_pos (by omega) hi1_lt]; exact (Finset.mem_filter.mp hi1_B).2)
        rwa [Sym2.eq_swap]
    have hBpred_ne : Bpred.Nonempty := Finset.card_pos.mp (by
      have hpos2 : (0 : ℝ) < 2 * Δ * Real.sqrt n := by positivity
      have : (0 : ℝ) < (B.card : ℝ) := by linarith
      have : 0 < B.card := by exact_mod_cast this
      omega)
    have hQclique : IsMonoPath χ (!γ) Bpred.toList := by
      refine ⟨by simpa using hBpred_ne.ne_empty, Finset.nodup_toList _, ?_⟩
      exact pairwise_isChain ((Finset.nodup_toList Bpred).imp_of_mem fun {u v} hu hv hne =>
        ⟨hne, hBpred_clique u (Finset.mem_toList.mp hu) v (Finset.mem_toList.mp hv) hne⟩)
    have hcontra := lemma_reduction_single hC1 hC2 hIH χ γ P Bpred.toList hP hQclique Bpred
      hBpred_sub (fun v hv => Finset.mem_toList.mpr hv) (by rw [hBpred_card]; linarith)
    linarith
  -- Step 5: Apply bipartite_decomposition (Lemma 2.3) on (!γ)-edges between X and Y
  refine ⟨γ, P, hP, ?_, hdeg_bound⟩
  by_cases hYe : Y = ∅
  · change (Y.card : ℝ) ≤ _
    rw [hYe]; simp; positivity
  · have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hYe
    let m := Nat.floor (2 * Δ * Real.sqrt n)
    have hm_le : (m : ℝ) ≤ 2 * Δ * Real.sqrt n := Nat.floor_le (by positivity)
    have hdeg_ng : ∀ y ∈ Y, X.card ≤ (X.filter (fun x => χ s(x, y) = !γ)).card + m := by
      intro y hy
      have hsplit : (X.filter (fun x => χ s(x, y) = γ)).card +
          (X.filter (fun x => χ s(x, y) = !γ)).card = X.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := X) (p := fun x => χ s(x, y) = γ)]
        congr 2; ext x; simp only [Finset.mem_filter, and_congr_right_iff]
        intro _; cases χ s(x, y) <;> cases γ <;> simp
      have hB_le_m : (X.filter (fun x => χ s(x, y) = γ)).card ≤ m :=
        Nat.le_floor (hdeg_bound y hy)
      omega
    have hXge : Y.card + 2 * m ≤ X.card := by
      have : (Y.card : ℝ) + 2 * (m : ℝ) ≤ (X.card : ℝ) := by
        have : (X.card : ℝ) + (Y.card : ℝ) = (n : ℝ) := by exact_mod_cast hXY_sum
        linarith
      exact_mod_cast this
    obtain ⟨Rcov, hRcov_card, hRcov_valid, _, hRcov_uncov⟩ :=
      bipartite_decomposition (adj := fun u v => χ s(u, v) = !γ)
        (fun u v h => by rwa [Sym2.eq_swap])
        X.card X Y m rfl Finset.disjoint_sdiff hYne hXge hdeg_ng
    let Xuncov := X.filter (fun x => ∀ p ∈ Rcov, x ∉ p)
    let S := X \ Xuncov
    have hScov_R : ∀ v ∈ S, ∃ p ∈ Rcov, v ∈ p := by
      intro v hv
      have hvX := (Finset.mem_sdiff.mp hv).1
      have hnv := (Finset.mem_sdiff.mp hv).2
      simp only [Xuncov, Finset.mem_filter, not_and, not_forall, not_not] at hnv
      rcases hnv hvX with ⟨p, hp, hvp⟩
      exact ⟨p, hp, hvp⟩
    have hScov_P : ∀ v ∈ S, v ∈ P := fun v hv => List.mem_toFinset.mp (Finset.mem_sdiff.mp hv).1
    have hS_ne : S.Nonempty := by
      have : 0 < S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        have : Xuncov.card ≤ Y.card + 2 * m := hRcov_uncov
        have hY_m : (Y.card : ℝ) + 2 * (m : ℝ) < (X.card : ℝ) := by
          have : (X.card : ℝ) + (Y.card : ℝ) = (n : ℝ) := by exact_mod_cast hXY_sum
          linarith
        have : Y.card + 2 * m < X.card := by exact_mod_cast hY_m
        omega
      exact Finset.card_pos.mp this
    let k := X.card / Y.card
    have hk_pos : 1 ≤ k := Nat.div_pos (by omega) (Finset.card_pos.mpr hYne)
    have hred_fail : ¬ (Real.sqrt ((n - S.card : ℕ) : ℝ) + C1 + (k : ℝ) ≤ Real.sqrt n + C2) := by
      intro hle
      have hlt : (monoCoverNumOn χ : ℝ) < Real.sqrt n + C2 := by
        cases γ
        · exact lemma_reduction_ne hC1 hC2 hIH χ k S hS_ne {P} Rcov
            (by simpa using hk_pos) hRcov_card
            (by simpa using hP) (fun p hp => (hRcov_valid p hp).1)
            (fun v hv => ⟨P, by simp, hScov_P v hv⟩) hScov_R hle
        · exact lemma_reduction_ne hC1 hC2 hIH χ k S hS_ne Rcov {P}
            hRcov_card (by simpa using hk_pos)
            (fun p hp => (hRcov_valid p hp).1) (by simpa using hP)
            hScov_R (fun v hv => ⟨P, by simp, hScov_P v hv⟩) hle
      linarith
    push Not at hred_fail
    have hnS_le : ((n - S.card : ℕ) : ℝ) ≤ 14 * Δ * Real.sqrt n := by
      have hnS_eq : n - S.card = Y.card + Xuncov.card := by
        have hScard : S.card = X.card - Xuncov.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
        have hXunc_le : Xuncov.card ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      rw [hnS_eq]
      have : (Y.card : ℝ) + (Xuncov.card : ℝ) ≤ 2 * (Y.card : ℝ) + 2 * (m : ℝ) := by
        have : (Xuncov.card : ℝ) ≤ (Y.card : ℝ) + 2 * (m : ℝ) := by exact_mod_cast hRcov_uncov
        linarith
      push_cast
      linarith
    have hsq_le_4 : Real.sqrt ((n - S.card : ℕ) : ℝ) ≤ 4 * Δ * Real.sqrt (Real.sqrt n) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc ((n - S.card : ℕ) : ℝ)
          ≤ 14 * Δ * Real.sqrt n := hnS_le
        _ ≤ 16 * Δ ^ 2 * Real.sqrt n := h14_le16
        _ = (4 * Δ * Real.sqrt (Real.sqrt n)) ^ 2 := by ring_nf; rw [h4th_sq]
    have hk_le : (k : ℝ) ≤ (n : ℝ) / (Y.card : ℝ) := by
      have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hYne
      have : (k : ℝ) * (Y.card : ℝ) ≤ (X.card : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self X.card Y.card
      have : (X.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show X.card ≤ n by omega)
      exact (le_div_iff₀ hYpos).mpr (by linarith)
    have hsqrt_lt : Real.sqrt n < (n : ℝ) / (Y.card : ℝ) + 5 * Δ * Real.sqrt (Real.sqrt n) := by
      have hΔ_le_prod : Δ ≤ Δ * Real.sqrt (Real.sqrt n) :=
        le_mul_of_one_le_right (by linarith) (by linarith : (1 : ℝ) ≤ Real.sqrt (Real.sqrt n))
      linarith
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hYne
    have hY_lt : (Y.card : ℝ) < (n : ℝ) / (Real.sqrt n - 5 * Δ * Real.sqrt (Real.sqrt n)) := by
      have : (Y.card : ℝ) * (Real.sqrt n - 5 * Δ * Real.sqrt (Real.sqrt n)) < (n : ℝ) := by
        have := (lt_div_iff₀ hYpos).mp (by linarith : Real.sqrt n - 5 * Δ * Real.sqrt (Real.sqrt n) < (n : ℝ) / (Y.card : ℝ))
        linarith
      exact (lt_div_iff₀ hden_pos).mpr this
    have hfrac_le : (n : ℝ) / (Real.sqrt n - 5 * Δ * Real.sqrt (Real.sqrt n)) ≤
        Real.sqrt n + 10 * Δ * Real.sqrt (Real.sqrt n) := by
      rw [div_le_iff₀ hden_pos]
      exact hfrac_mul
    linarith

/-! ### Lemma 3.3: Covering `Y` using `P` and `Y₀` -/

private lemma exists_subpath_ends {V : Type*} [DecidableEq V]
    {χ : EdgeColoring V} {γ : Bool} {P : List V} (hP : IsMonoPath χ γ P)
    (x1 x2 : V) (hx1 : x1 ∈ P) (hx2 : x2 ∈ P) :
    ∃ q : List V, IsMonoPath χ γ q ∧ (∀ v ∈ q, v ∈ P) ∧
      ∃ hne : q ≠ [], q.head hne = x1 ∧ q.getLast hne = x2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx2
  by_cases hij : i ≤ j
  · let q := (P.take (j + 1)).drop i
    have hqlen : q.length = j + 1 - i := by simp [q]; omega
    have hqne : q ≠ [] := by intro h; rw [h] at hqlen; simp at hqlen; omega
    refine ⟨q, ⟨hqne, hP.2.1.sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _)),
      (hP.2.2.take _).drop _⟩,
      fun v hv => List.mem_of_mem_take (List.mem_of_mem_drop hv), hqne, ?_, ?_⟩
    · rw [List.head_eq_getElem]; simp [q, List.getElem_drop, List.getElem_take]
    · rw [List.getLast_eq_getElem]; simp [q, hqlen, List.getElem_drop, List.getElem_take]
      congr 1; omega
  · have hji : j ≤ i := by omega
    let q0 := (P.take (i + 1)).drop j
    have hq0len : q0.length = i + 1 - j := by simp [q0]; omega
    have hq0ne : q0 ≠ [] := by intro h; rw [h] at hq0len; simp at hq0len; omega
    have hq0 : IsMonoPath χ γ q0 :=
      ⟨hq0ne, hP.2.1.sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _)),
        (hP.2.2.take _).drop _⟩
    refine ⟨q0.reverse, isMonoPath_reverse hq0,
      fun v hv => List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_reverse.mp hv)),
      by simpa using hq0ne, ?_, ?_⟩
    · rw [List.head_reverse, List.getLast_eq_getElem]
      simp [q0, hq0len, List.getElem_drop, List.getElem_take]; congr 1; omega
    · rw [List.getLast_reverse, List.head_eq_getElem]
      simp [q0, List.getElem_drop, List.getElem_take]

private lemma pair_Y1_path {n : ℕ} {χ : EdgeColoring (Fin n)} {γ : Bool}
    {P : List (Fin n)} (hP : IsMonoPath χ γ P)
    (y1 y2 : Fin n) (hne : y1 ≠ y2) (hy1 : y1 ∉ P) (hy2 : y2 ∉ P)
    (hx1 : ∃ x ∈ P, χ s(x, y1) = γ) (hx2 : ∃ x ∈ P, χ s(x, y2) = γ) :
    ∃ r : List (Fin n), IsMonoPath χ γ r ∧ y1 ∈ r ∧ y2 ∈ r := by
  obtain ⟨x1, hx1P, hx1c⟩ := hx1
  obtain ⟨x2, hx2P, hx2c⟩ := hx2
  obtain ⟨q, hq, hqP, hqne, hqhd, hqlast⟩ := exists_subpath_ends hP x1 x2 hx1P hx2P
  have hd1 : [y1].Disjoint q := by
    intro v hv1 hv2; simp at hv1; subst hv1; exact hy1 (hqP v hv2)
  have h1q := isAdjPath_append (isAdjPath_singleton _ y1) hq hd1
    (by simp [hqhd]; rw [Sym2.eq_swap]; exact hx1c)
  have hd2 : ([y1] ++ q).Disjoint [y2] := by
    intro v hv1 hv2; simp at hv2; subst hv2
    rcases List.mem_append.mp hv1 with h | h
    · simp at h; exact hne h.symm
    · exact hy2 (hqP v h)
  have h1q2 := isAdjPath_append h1q (isAdjPath_singleton _ y2) hd2
    (by
      change χ s((y1 :: q).getLast h1q.1, y2) = γ
      rw [List.getLast_cons hqne, hqlast]
      exact hx2c)
  exact ⟨([y1] ++ q) ++ [y2], h1q2, by simp, by simp⟩

private lemma cover_pairs_Y1 {n : ℕ} {χ : EdgeColoring (Fin n)} {γ : Bool}
    {P : List (Fin n)} (hP : IsMonoPath χ γ P) :
    ∀ (l : List (Fin n)), l.Nodup →
      (∀ y ∈ l, y ∉ P ∧ ∃ x ∈ P, χ s(x, y) = γ) →
      ∃ Q : Finset (List (Fin n)),
        Q.card ≤ (l.length + 1) / 2 ∧
        (∀ q ∈ Q, IsMonoPath χ γ q) ∧
        (∀ y ∈ l, ∃ q ∈ Q, y ∈ q)
  | [], _, _ => ⟨∅, by simp, by simp, by simp⟩
  | [y], _, _ => ⟨{[y]}, by simp, by simp [isMonoPath_singleton], by simp⟩
  | y1 :: y2 :: rest, hnd, hall => by
    have hy1_ne_y2 : y1 ≠ y2 := fun heq => (List.nodup_cons.mp hnd).1 (by simp [heq])
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have h1 := hall y1 (by simp)
    have h2 := hall y2 (by simp)
    obtain ⟨r, hr, hy1r, hy2r⟩ := pair_Y1_path hP y1 y2 hy1_ne_y2 h1.1 h2.1 h1.2 h2.2
    obtain ⟨Q', hQ'_card, hQ'_valid, hQ'_cov⟩ :=
      cover_pairs_Y1 hP rest hrest_nd (fun y hy => hall y (List.mem_cons_of_mem y1 (List.mem_cons_of_mem y2 hy)))
    refine ⟨insert r Q', ?_, ?_, ?_⟩
    · calc (insert r Q').card ≤ Q'.card + 1 := Finset.card_insert_le _ _
        _ ≤ (rest.length + 1) / 2 + 1 := Nat.add_le_add_right hQ'_card 1
        _ = (y1 :: y2 :: rest).length.succ / 2 := by simp; omega
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hr
      · exact hQ'_valid q hq'
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨r, Finset.mem_insert_self _ _, hy1r⟩
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact ⟨r, Finset.mem_insert_self _ _, hy2r⟩
        · obtain ⟨q, hq, hyq⟩ := hQ'_cov y hy''
          exact ⟨q, Finset.mem_insert_of_mem hq, hyq⟩

/-- Lemma 3.3 of `arXiv:2409.03623v2`. -/
theorem lemma_Y_bound {n : ℕ} (χ : EdgeColoring (Fin n)) (γ : Bool) (P : List (Fin n))
    (hP : IsMonoPath χ γ P) :
    let Y := Finset.univ \ P.toFinset
    let Y0 := Y.filter (fun y => ∀ x ∈ P.toFinset, χ s(x, y) ≠ γ)
    let Y1 := Y \ Y0
    monoCoverNumOn χ ≤ 1 + (Y1.card + 1) / 2 + Y0.card := by
  intro Y Y0 Y1
  have hY1_prop : ∀ y ∈ Y1.toList, y ∉ P ∧ ∃ x ∈ P, χ s(x, y) = γ := by
    intro y hy
    have hy1 := Finset.mem_toList.mp hy
    have hyY := (Finset.mem_sdiff.mp hy1).1
    have hyNot0 := (Finset.mem_sdiff.mp hy1).2
    refine ⟨by simpa [Y] using hyY, ?_⟩
    simp only [Y0, Finset.mem_filter, not_and, not_forall, not_not] at hyNot0
    obtain ⟨x, hxP, hcol⟩ := hyNot0 hyY
    exact ⟨x, List.mem_toFinset.mp hxP, hcol⟩
  obtain ⟨Q1, hQ1_card, hQ1_valid, hQ1_cov⟩ :=
    cover_pairs_Y1 hP Y1.toList (Finset.nodup_toList Y1) hY1_prop
  let Q0 := Y0.image (fun y : Fin n => [y])
  let Cov := insert P (Q1 ∪ Q0)
  have hCov : IsMonoPathCover χ γ Cov := by
    refine ⟨fun p hp => ?_, fun v => ?_⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hP
      · rcases Finset.mem_union.mp hp' with h1 | h2
        · exact hQ1_valid p h1
        · rcases Finset.mem_image.mp h2 with ⟨y, _, rfl⟩
          exact isMonoPath_singleton χ γ y
    · by_cases hvP : v ∈ P
      · exact ⟨P, Finset.mem_insert_self _ _, hvP⟩
      · have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simpa using hvP⟩
        by_cases hv0 : v ∈ Y0
        · exact ⟨[v], Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨v, hv0, rfl⟩)), by simp⟩
        · obtain ⟨q, hq, hvq⟩ := hQ1_cov v (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hvY, hv0⟩))
          exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_union_left _ hq), hvq⟩
  calc monoCoverNumOn χ
      ≤ Cov.card := monoCoverNumOn_le_of_cover hCov
    _ ≤ (Q1 ∪ Q0).card + 1 := Finset.card_insert_le _ _
    _ ≤ Q1.card + Q0.card + 1 := Nat.add_le_add_right (Finset.card_union_le Q1 Q0) 1
    _ ≤ (Y1.card + 1) / 2 + Y0.card + 1 := by
        have hlen : Y1.toList.length = Y1.card := Finset.length_toList Y1
        have hQ0_le : Q0.card ≤ Y0.card := Finset.card_image_le
        omega
    _ = 1 + (Y1.card + 1) / 2 + Y0.card := by omega

/-! ### Proposition 3.4: Additive constant bound `f(n) < √n + 20^4` -/

theorem prop_additive_bound : ∀ n : ℕ, (monoCoverNum n : ℝ) < Real.sqrt n + (20 ^ 4 : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let C : ℝ := 20 ^ 4
    by_cases hsmall : n ≤ 20 ^ 4
    · have hle : monoCoverNum n ≤ n := monoCoverNum_le_self n
      have hleR : (monoCoverNum n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      have hnC : (n : ℝ) ≤ C := by
        have h1 : (n : ℝ) ≤ ((20 ^ 4 : ℕ) : ℝ) := by exact_mod_cast hsmall
        have h2 : ((20 ^ 4 : ℕ) : ℝ) = C := by norm_num [C]
        linarith
      by_cases h0 : n = 0
      · subst h0; simp [monoCoverNum_zero]
      · have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h0)
        linarith
    · have hbig : (20 ^ 4 : ℝ) < (n : ℝ) := by exact_mod_cast (show 20 ^ 4 < n by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
      have hsqrt_gt : (400 : ℝ) < Real.sqrt n := by nlinarith
      have h4th_sq : Real.sqrt (Real.sqrt n) ^ 2 = Real.sqrt n := Real.sq_sqrt (le_of_lt hsqrt_pos)
      have h4th_gt : (20 : ℝ) < Real.sqrt (Real.sqrt n) := by
        have hnn : 0 ≤ Real.sqrt (Real.sqrt n) := Real.sqrt_nonneg _
        nlinarith
      suffices hχ : ∀ χ : EdgeColoring (Fin n), (monoCoverNumOn χ : ℝ) < Real.sqrt n + C by
        by_contra hge; push Not at hge
        have hlt_nat : ∀ χ : EdgeColoring (Fin n), monoCoverNumOn χ < Nat.ceil (Real.sqrt n + C) := by
          intro χ
          have := hχ χ
          have hle : Real.sqrt n + C ≤ (Nat.ceil (Real.sqrt n + C) : ℝ) := Nat.le_ceil _
          exact_mod_cast this.trans_le hle
        -- Use finite range of monoCoverNumOn to attain sSup
        have hmem_sup : monoCoverNum n ∈ Set.range (monoCoverNumOn (V := Fin n)) :=
          Nat.sSup_mem (monoCoverNum_nonempty n) (monoCoverNum_bddAbove n)
        obtain ⟨χ, hχeq⟩ := hmem_sup
        have := hχ χ
        rw [hχeq] at this
        linarith
      intro χ
      by_contra hbad; push Not at hbad
      have h10_4 : (10 ^ 4 : ℝ) * (C - C + 1) ^ 4 < (n : ℝ) := by
        simp [C]; linarith
      obtain ⟨γ, P, hP, hY_le, hdeg_le⟩ :=
        lemma_long_path (by norm_num [C] : 0 < C) (by norm_num [C] : 0 ≤ C) le_rfl h10_4 ih χ hbad
      let X := P.toFinset
      let Y := Finset.univ \ X
      let Y0 := Y.filter (fun y => ∀ x ∈ X, χ s(x, y) ≠ γ)
      let Y1 := Y \ Y0
      have hY0_le_Y : Y0.card ≤ Y.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hY_split : Y0.card + Y1.card = Y.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => ∀ x ∈ X, χ s(x, y) ≠ γ) Y)
        change Y1.card + Y0.card = Y.card at this; omega
      have hY_le_32 : (Y.card : ℝ) ≤ 3 / 2 * Real.sqrt n := by
        have : 10 * Real.sqrt (Real.sqrt n) ≤ 1 / 2 * Real.sqrt n :=
          ten_4th_le_half_sqrt h4th_sq h4th_gt
        linarith
      have hYb := lemma_Y_bound χ γ P hP
      have hYbR : (monoCoverNumOn χ : ℝ) ≤ 2 + ((Y.card : ℝ) + (Y0.card : ℝ)) / 2 := by
        have h1 : (monoCoverNumOn χ : ℝ) ≤ 1 + (((Y1.card + 1) / 2 : ℕ) : ℝ) + (Y0.card : ℝ) := by
          exact_mod_cast hYb
        have h2 : (((Y1.card + 1) / 2 : ℕ) : ℝ) ≤ ((Y1.card : ℝ) + 1) / 2 := by
          have : 2 * ((Y1.card + 1) / 2) ≤ Y1.card + 1 := Nat.mul_div_le _ 2
          have : 2 * (((Y1.card + 1) / 2 : ℕ) : ℝ) ≤ (Y1.card : ℝ) + 1 := by exact_mod_cast this
          linarith
        have h3 : (Y0.card : ℝ) + (Y1.card : ℝ) = (Y.card : ℝ) := by exact_mod_cast hY_split
        linarith
      by_cases hY_small : (Y.card : ℝ) ≤ Real.sqrt n ∨ (Y0.card : ℝ) ≤ Real.sqrt n / 2
      · rcases hY_small with h1 | h2
        · have : (Y0.card : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY0_le_Y
          linarith
        · linarith
      · push Not at hY_small
        have hY_gt : Real.sqrt n < (Y.card : ℝ) := hY_small.1
        have hY0_gt : Real.sqrt n / 2 < (Y0.card : ℝ) := hY_small.2
        have hYne : Y.Nonempty := Finset.card_pos.mp (by
          have : (0 : ℝ) < (Y.card : ℝ) := by linarith
          exact_mod_cast this)
        have hXY_sum : X.card + Y.card = n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]
          have : X.card ≤ n := by simpa using Finset.card_le_univ X
          omega
        let m := Nat.floor (2 * Real.sqrt n)
        have hm_le : (m : ℝ) ≤ 2 * Real.sqrt n := Nat.floor_le (by positivity)
        have hXge : Y.card + 2 * m ≤ X.card := by
          have hsumR : (X.card : ℝ) + (Y.card : ℝ) = (n : ℝ) := by exact_mod_cast hXY_sum
          have h1 : (Y.card : ℝ) + 2 * (m : ℝ) ≤ (11 / 2 : ℝ) * Real.sqrt n := by linarith
          have h2 : (11 / 2 : ℝ) * Real.sqrt n ≤ (n : ℝ) - (3 / 2 : ℝ) * Real.sqrt n :=
            eleven_halves_sqrt_le hsqrt_sq hsqrt_gt
          have : (Y.card : ℝ) + 2 * (m : ℝ) ≤ (X.card : ℝ) := by linarith
          exact_mod_cast this
        have hdeg_ng : ∀ y ∈ Y, X.card ≤ (X.filter (fun x => χ s(x, y) = !γ)).card + m := by
          intro y hy
          have hsplit : (X.filter (fun x => χ s(x, y) = γ)).card +
              (X.filter (fun x => χ s(x, y) = !γ)).card = X.card := by
            have : ∀ x ∈ X, (χ s(x, y) = γ) ↔ ¬(χ s(x, y) = !γ) := by
              intro x _; cases χ s(x, y) <;> cases γ <;> simp
            rw [← Finset.card_filter_add_card_filter_not (s := X) (p := fun x => χ s(x, y) = γ)]
            congr 2; ext x; simp only [Finset.mem_filter, and_congr_right_iff]
            intro _; cases χ s(x, y) <;> cases γ <;> simp
          have hd := hdeg_le y hy
          have hB_le_m : (X.filter (fun x => χ s(x, y) = γ)).card ≤ m :=
            Nat.le_floor (by simpa [C] using hd)
          omega
        obtain ⟨R1, hR1_card, hR1_valid, hR1_covY, hR1_uncov⟩ :=
          bipartite_decomposition (adj := fun u v => χ s(u, v) = !γ)
            (fun u v h => by rwa [Sym2.eq_swap])
            X.card X Y m rfl Finset.disjoint_sdiff hYne hXge hdeg_ng
        let X' := X.filter (fun x => ∀ p ∈ R1, x ∉ p)
        have hX'_le : (X'.card : ℝ) ≤ (11 / 2 : ℝ) * Real.sqrt n := by
          have : (X'.card : ℝ) ≤ (Y.card : ℝ) + 2 * (m : ℝ) := by exact_mod_cast hR1_uncov
          linarith
        have hcomp : ∀ x ∈ X', ∀ y ∈ Y0, χ s(x, y) = !γ := by
          intro x hx y hy
          have hxX := (Finset.mem_filter.mp hx).1
          have hne := (Finset.mem_filter.mp hy).2 x hxX
          cases h : χ s(x, y) <;> cases γ <;> simp [h] at hne ⊢
        obtain ⟨R2, hR2_card, hR2_valid, hR2_covX'⟩ :=
          complete_bip_cover_X (adj := fun u v => χ s(u, v) = !γ)
            (fun u v h => by rwa [Sym2.eq_swap])
            X'.card X' Y0 rfl
            (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            hcomp
        have hR2_le12 : R2.card ≤ 12 := by
          have hdiv : (X'.card + Y0.card) / (Y0.card + 1) ≤ 12 := by
            have hmul : X'.card + Y0.card ≤ 12 * (Y0.card + 1) := by
              have : (X'.card : ℝ) + (Y0.card : ℝ) ≤ 12 * ((Y0.card : ℝ) + 1) := by linarith
              exact_mod_cast this
            exact Nat.div_le_of_le_mul (by omega)
          exact hR2_card.trans hdiv
        have hR1_le_sqrt : (R1.card : ℝ) ≤ Real.sqrt n := by
          have : (R1.card : ℝ) * (Y.card : ℝ) ≤ (X.card : ℝ) := by
            have h1 : R1.card * Y.card ≤ X.card :=
              (Nat.mul_le_mul_right Y.card hR1_card).trans (Nat.div_mul_le_self X.card Y.card)
            exact_mod_cast h1
          have : (X.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show X.card ≤ n by omega)
          exact le_of_mul_le_sq (by positivity) hsqrt_pos hY_gt (by rw [hsqrt_sq]; linarith)
        have hcov_all : IsMonoPathCover χ (!γ) (R1 ∪ R2) := by
          refine ⟨fun p hp => ?_, fun v => ?_⟩
          · rcases Finset.mem_union.mp hp with h1 | h2
            · exact (hR1_valid p h1).1
            · exact (hR2_valid p h2).1
          · by_cases hvY : v ∈ Y
            · obtain ⟨p, hp, hvp⟩ := hR1_covY v hvY
              exact ⟨p, Finset.mem_union_left _ hp, hvp⟩
            · have hvX : v ∈ X := by
                by_contra hn; exact hvY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hn⟩)
              by_cases hex : ∃ p ∈ R1, v ∈ p
              · obtain ⟨p, hp, hvp⟩ := hex
                exact ⟨p, Finset.mem_union_left _ hp, hvp⟩
              · push Not at hex
                obtain ⟨p, hp, hvp⟩ := hR2_covX' v (Finset.mem_filter.mpr ⟨hvX, hex⟩)
                exact ⟨p, Finset.mem_union_right _ hp, hvp⟩
        have hle_tot : (monoCoverNumOn χ : ℝ) ≤ (R1.card : ℝ) + (R2.card : ℝ) := by
          have h1 : monoCoverNumOn χ ≤ R1.card + R2.card :=
            (monoCoverNumOn_le_of_cover hcov_all).trans (Finset.card_union_le R1 R2)
          exact_mod_cast h1
        have hR2R : (R2.card : ℝ) ≤ 12 := by exact_mod_cast hR2_le12
        linarith

end JSP415
