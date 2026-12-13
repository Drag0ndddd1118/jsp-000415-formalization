/-
JSP-000415 / Erdős Problem #518 — Definitions, Gerencsér–Gyárfás (1967), and Lower Bound

Clean-room Lean 4 formalization of Pokrovskiy–Versteegen–Williams (arXiv:2409.03623v2, 2024).
-/
import Mathlib

open scoped BigOperators

namespace JSP415

/-- A 2-edge-coloring of the complete graph on `V` (`false` = red, `true` = blue). -/
abbrev EdgeColoring (V : Type*) := Sym2 V → Bool

/-- The simple graph formed by all edges of color `γ`. -/
def colorGraph {V : Type*} (χ : EdgeColoring V) (γ : Bool) : SimpleGraph V where
  Adj u v := u ≠ v ∧ χ s(u, v) = γ
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Possibly empty simple monochromatic path of color `γ`. -/
def IsMonoChain {V : Type*} (χ : EdgeColoring V) (γ : Bool) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain (fun u v => u ≠ v ∧ χ s(u, v) = γ)

/-- Nonempty simple monochromatic path of color `γ` (length-0 single-vertex paths allowed). -/
def IsMonoPath {V : Type*} (χ : EdgeColoring V) (γ : Bool) (p : List V) : Prop :=
  p ≠ [] ∧ IsMonoChain χ γ p

lemma isMonoChain_nil {V : Type*} (χ : EdgeColoring V) (γ : Bool) :
    IsMonoChain χ γ ([] : List V) :=
  ⟨List.nodup_nil, by simp⟩

lemma isMonoChain_singleton {V : Type*} (χ : EdgeColoring V) (γ : Bool) (v : V) :
    IsMonoChain χ γ [v] :=
  ⟨List.nodup_singleton v, by simp⟩

lemma isMonoPath_singleton {V : Type*} (χ : EdgeColoring V) (γ : Bool) (v : V) :
    IsMonoPath χ γ [v] :=
  ⟨List.cons_ne_nil _ _, isMonoChain_singleton χ γ v⟩

lemma isMonoChain_reverse {V : Type*} {χ : EdgeColoring V} {γ : Bool} {p : List V}
    (h : IsMonoChain χ γ p) : IsMonoChain χ γ p.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, ?_⟩
  rw [List.isChain_reverse]
  exact h.2.imp fun _ _ hxy => ⟨hxy.1.symm, by rw [Sym2.eq_swap]; exact hxy.2⟩

lemma isMonoPath_reverse {V : Type*} {χ : EdgeColoring V} {γ : Bool} {p : List V}
    (h : IsMonoPath χ γ p) : IsMonoPath χ γ p.reverse :=
  ⟨by simpa using h.1, isMonoChain_reverse h.2⟩

lemma isMonoChain_map {V W : Type*} {χ : EdgeColoring W} {γ : Bool} (e : V → W)
    (he : Function.Injective e) {p : List V}
    (h : IsMonoChain (fun s => χ (Sym2.map e s)) γ p) :
    IsMonoChain χ γ (p.map e) := by
  refine ⟨h.1.map he, ?_⟩
  rw [List.isChain_map]
  exact h.2.imp fun _ _ hxy => ⟨fun h_eq => hxy.1 (he h_eq), hxy.2⟩

lemma isMonoPath_map {V W : Type*} {χ : EdgeColoring W} {γ : Bool} (e : V → W)
    (he : Function.Injective e) {p : List V}
    (h : IsMonoPath (fun s => χ (Sym2.map e s)) γ p) :
    IsMonoPath χ γ (p.map e) :=
  ⟨by simpa using h.1, isMonoChain_map e he h.2⟩

/-- Bridge between `IsMonoPath` and Mathlib's `SimpleGraph.Walk.IsPath`. -/
private lemma isMonoPath_of_walk_aux {V : Type*} (χ : EdgeColoring V) (γ : Bool) :
    ∀ {u v : V} (w : (colorGraph χ γ).Walk u v), w.IsPath →
      IsMonoPath χ γ w.support
  | u, _, .nil, _ => isMonoPath_singleton χ γ u
  | u, _, .cons hadj w, hw => by
    have hcons : (SimpleGraph.Walk.cons hadj w).support = u :: w.support := rfl
    rw [hcons]
    have hnodup : (u :: w.support).Nodup := hw.support_nodup
    have hw_path : w.IsPath := hw.of_cons
    have ih := isMonoPath_of_walk_aux χ γ w hw_path
    refine ⟨List.cons_ne_nil _ _, hnodup, ?_⟩
    cases hs : w.support with
    | nil => exact absurd hs w.support_ne_nil
    | cons a as =>
      rw [List.isChain_cons_cons]
      refine ⟨?_, ?_⟩
      · cases w with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.cons.injEq] at hs
          rcases hs with ⟨rfl, _⟩
          exact hadj
        | cons hadj' w' =>
          simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hs
          rcases hs with ⟨rfl, _⟩
          exact hadj
      · have hch := ih.2.2
        rwa [hs] at hch

private lemma exists_walk_of_chain {V : Type*} (χ : EdgeColoring V) (γ : Bool) :
    ∀ (p : List V), p ≠ [] → IsMonoChain χ γ p →
      ∃ (u v : V) (w : (colorGraph χ γ).Walk u v), w.IsPath ∧ w.support = p
  | [], hp, _ => absurd rfl hp
  | [u], _, _ => ⟨u, u, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  | u :: a :: as, _, h => by
    have hnodup := h.1
    have hchain := h.2
    rw [List.isChain_cons_cons] at hchain
    have htail : IsMonoChain χ γ (a :: as) := ⟨(List.nodup_cons.mp hnodup).2, hchain.2⟩
    obtain ⟨u', v, w, hw_path, hw_sup⟩ := exists_walk_of_chain χ γ (a :: as) (List.cons_ne_nil _ _) htail
    have hu'_eq : u' = a := by
      have := w.head_support
      simp [hw_sup] at this
      exact this.symm
    subst hu'_eq
    have hadj : (colorGraph χ γ).Adj u u' := by
      change u ≠ u' ∧ χ s(u, u') = γ
      exact hchain.1
    have hu_not_mem : u ∉ w.support := by
      rw [hw_sup]
      exact (List.nodup_cons.mp hnodup).1
    refine ⟨u, v, .cons hadj w, ?_, ?_⟩
    · exact hw_path.cons hu_not_mem
    · simp [hw_sup]

theorem isMonoPath_iff_exists_walk_isPath {V : Type*} (χ : EdgeColoring V) (γ : Bool)
    (p : List V) :
    IsMonoPath χ γ p ↔
      ∃ (u v : V) (w : (colorGraph χ γ).Walk u v), w.IsPath ∧ w.support = p := by
  constructor
  · rintro ⟨hp, hchain⟩
    exact exists_walk_of_chain χ γ p hp hchain
  · rintro ⟨u, v, w, hw_path, rfl⟩
    exact isMonoPath_of_walk_aux χ γ w hw_path

/-- A finite family `P` of monochromatic `γ`-paths covering every vertex of `V`. -/
def IsMonoPathCover {V : Type*} (χ : EdgeColoring V) (γ : Bool) (P : Finset (List V)) : Prop :=
  (∀ p ∈ P, IsMonoPath χ γ p) ∧ ∀ v : V, ∃ p ∈ P, v ∈ p

/-- Minimum size of a monochromatic path cover (all paths sharing one color) of `(V, χ)`. -/
noncomputable def monoCoverNumOn {V : Type*} [Fintype V] [DecidableEq V]
    (χ : EdgeColoring V) : ℕ :=
  sInf { k : ℕ | ∃ (γ : Bool) (P : Finset (List V)), P.card ≤ k ∧ IsMonoPathCover χ γ P }

lemma singleton_cover_valid {V : Type*} [Fintype V] [DecidableEq V]
    (χ : EdgeColoring V) (γ : Bool) :
    IsMonoPathCover χ γ (Finset.univ.image (fun v : V => [v])) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact isMonoPath_singleton χ γ v
  · intro v
    exact ⟨[v], Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, by simp⟩

lemma monoCoverNumOn_set_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (χ : EdgeColoring V) :
    { k : ℕ | ∃ (γ : Bool) (P : Finset (List V)), P.card ≤ k ∧ IsMonoPathCover χ γ P }.Nonempty := by
  refine ⟨Fintype.card V, false, Finset.univ.image (fun v : V => [v]), ?_, singleton_cover_valid χ false⟩
  exact Finset.card_image_le.trans (by simp)

lemma monoCoverNumOn_le_of_cover {V : Type*} [Fintype V] [DecidableEq V]
    {χ : EdgeColoring V} {γ : Bool} {P : Finset (List V)}
    (hP : IsMonoPathCover χ γ P) :
    monoCoverNumOn χ ≤ P.card :=
  Nat.sInf_le ⟨γ, P, le_rfl, hP⟩

lemma monoCoverNumOn_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (χ : EdgeColoring V) :
    monoCoverNumOn χ ≤ Fintype.card V :=
  Nat.sInf_le ⟨Fintype.card V |> fun _ => false,
    Finset.univ.image (fun v : V => [v]),
    Finset.card_image_le.trans (by simp),
    singleton_cover_valid χ false⟩

lemma exists_cover_eq_monoCoverNumOn {V : Type*} [Fintype V] [DecidableEq V]
    (χ : EdgeColoring V) :
    ∃ (γ : Bool) (P : Finset (List V)), P.card ≤ monoCoverNumOn χ ∧ IsMonoPathCover χ γ P :=
  Nat.sInf_mem (monoCoverNumOn_set_nonempty χ)

lemma monoCoverNumOn_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    (χ : EdgeColoring V) (k : ℕ) :
    monoCoverNumOn χ ≤ k ↔
      ∃ (γ : Bool) (P : Finset (List V)), P.card ≤ k ∧ IsMonoPathCover χ γ P := by
  constructor
  · intro h
    obtain ⟨γ, P, hcard, hcov⟩ := exists_cover_eq_monoCoverNumOn χ
    exact ⟨γ, P, hcard.trans h, hcov⟩
  · rintro ⟨γ, P, hcard, hcov⟩
    exact (monoCoverNumOn_le_of_cover hcov).trans hcard

lemma monoCoverNumOn_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (χ : EdgeColoring W) :
    monoCoverNumOn (fun s => χ (Sym2.map e s)) = monoCoverNumOn χ := by
  apply le_antisymm
  · rw [monoCoverNumOn_le_iff]
    obtain ⟨γ, P, hcard, hcov⟩ := exists_cover_eq_monoCoverNumOn χ
    refine ⟨γ, P.image (List.map e.symm), Finset.card_image_le.trans hcard, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hqp := hcov.1 q hq
      refine ⟨by simpa using hqp.1, hqp.2.1.map e.symm.injective, ?_⟩
      rw [List.isChain_map]
      exact hqp.2.2.imp fun a b hab => by
        refine ⟨fun heq => hab.1 (e.symm.injective heq), ?_⟩
        simpa using hab.2
    · intro v
      obtain ⟨q, hq, hmem⟩ := hcov.2 (e v)
      exact ⟨q.map e.symm, Finset.mem_image.mpr ⟨q, hq, rfl⟩,
        List.mem_map.mpr ⟨e v, hmem, e.symm_apply_apply v⟩⟩
  · rw [monoCoverNumOn_le_iff]
    obtain ⟨γ, P, hcard, hcov⟩ := exists_cover_eq_monoCoverNumOn (fun s => χ (Sym2.map e s))
    refine ⟨γ, P.image (List.map e), Finset.card_image_le.trans hcard, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      exact isMonoPath_map e e.injective (hcov.1 q hq)
    · intro w
      obtain ⟨q, hq, hmem⟩ := hcov.2 (e.symm w)
      exact ⟨q.map e, Finset.mem_image.mpr ⟨q, hq, rfl⟩,
        List.mem_map.mpr ⟨e.symm w, hmem, e.apply_symm_apply w⟩⟩

/-- Worst-case monochromatic path cover number `f(n)` over all 2-edge-colorings of `K_n`. -/
noncomputable def monoCoverNum (n : ℕ) : ℕ :=
  sSup (Set.range (monoCoverNumOn (V := Fin n)))

lemma monoCoverNum_bddAbove (n : ℕ) :
    BddAbove (Set.range (monoCoverNumOn (V := Fin n))) := by
  refine ⟨n, ?_⟩
  rintro _ ⟨χ, rfl⟩
  exact (monoCoverNumOn_le_card χ).trans (by simp)

lemma monoCoverNum_nonempty (n : ℕ) :
    (Set.range (monoCoverNumOn (V := Fin n))).Nonempty :=
  ⟨monoCoverNumOn (fun _ : Sym2 (Fin n) => false), fun _ => false, rfl⟩

lemma monoCoverNumOn_le_monoCoverNum {n : ℕ} (χ : EdgeColoring (Fin n)) :
    monoCoverNumOn χ ≤ monoCoverNum n :=
  le_csSup (monoCoverNum_bddAbove n) ⟨χ, rfl⟩

lemma monoCoverNum_le_self (n : ℕ) : monoCoverNum n ≤ n := by
  apply csSup_le (monoCoverNum_nonempty n)
  rintro _ ⟨χ, rfl⟩
  exact (monoCoverNumOn_le_card χ).trans (by simp)

lemma monoCoverNum_zero : monoCoverNum 0 = 0 :=
  Nat.eq_zero_of_le_zero (monoCoverNum_le_self 0)

/-! ### Theorem 1.1: Gerencsér–Gyárfás (1967) -/

/-- Every finite subset of a 2-edge-colored complete graph is partitioned by a red path
and a blue path (each possibly empty). -/
theorem gerencser_gyarfas_partition {V : Type*} [DecidableEq V]
    (χ : EdgeColoring V) (s : Finset V) :
    ∃ pR pB : List V,
      IsMonoChain χ false pR ∧
      IsMonoChain χ true pB ∧
      pR.Disjoint pB ∧
      ∀ v : V, (v ∈ pR ∨ v ∈ pB) ↔ v ∈ s := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[], [], isMonoChain_nil χ false, isMonoChain_nil χ true,
      List.disjoint_nil_left _, by simp⟩
  | @insert v s hv ih =>
    obtain ⟨pR, pB, hR, hB, hdisj, hcov⟩ := ih
    have hvR : v ∉ pR := fun h => hv ((hcov v).mp (Or.inl h))
    have hvB : v ∉ pB := fun h => hv ((hcov v).mp (Or.inr h))
    cases pR with
    | nil =>
      refine ⟨[v], pB, isMonoChain_singleton χ false v, hB, ?_, ?_⟩
      · intro x hx hxB
        simp only [List.mem_singleton] at hx
        subst hx; exact hvB hxB
      · intro x
        simp only [List.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | hxB)
          · exact Or.inl rfl
          · exact Or.inr ((hcov x).mp (Or.inr hxB))
        · rintro (rfl | hxs)
          · exact Or.inl rfl
          · rcases (hcov x).mpr hxs with hxR | hxB
            · simp at hxR
            · exact Or.inr hxB
    | cons r rs =>
      cases pB with
      | nil =>
        refine ⟨r :: rs, [v], hR, isMonoChain_singleton χ true v, ?_, ?_⟩
        · intro x hxR hxB
          simp only [List.mem_singleton] at hxB
          subst hxB; exact hvR hxR
        · intro x
          simp only [List.mem_singleton, Finset.mem_insert]
          constructor
          · rintro (hxR | rfl)
            · exact Or.inr ((hcov x).mp (Or.inl hxR))
            · exact Or.inl rfl
          · rintro (rfl | hxs)
            · exact Or.inr rfl
            · rcases (hcov x).mpr hxs with hxR | hxB
              · exact Or.inl hxR
              · simp at hxB
      | cons b bs =>
        have hrb_ne : r ≠ b := fun h => hdisj (List.mem_cons_self) (h ▸ List.mem_cons_self)
        have hvr_ne : v ≠ r := fun h => hvR (h ▸ List.mem_cons_self)
        have hvb_ne : v ≠ b := fun h => hvB (h ▸ List.mem_cons_self)
        by_cases hrb : χ s(r, b) = false
        · by_cases hvb : χ s(v, b) = true
          · -- extend blue path with v
            refine ⟨r :: rs, v :: b :: bs, hR, ?_, ?_, ?_⟩
            · refine ⟨List.nodup_cons.mpr ⟨hvB, hB.1⟩, ?_⟩
              rw [List.isChain_cons_cons]
              exact ⟨⟨hvb_ne, hvb⟩, hB.2⟩
            · intro x hxR hxB
              simp only [List.mem_cons] at hxB
              rcases hxB with rfl | hxB
              · exact hvR hxR
              · exact hdisj hxR (List.mem_cons.mpr hxB)
            · intro x
              simp only [List.mem_cons, Finset.mem_insert]
              have hcx := hcov x
              simp only [List.mem_cons] at hcx
              tauto
          · -- move b to front of red path, prepend v
            have hvb_f : χ s(v, b) = false := by
              cases h : χ s(v, b) <;> simp_all
            have hb_not_R : b ∉ r :: rs := fun h => hdisj h (by simp)
            have hbr_f : χ s(b, r) = false := by rwa [Sym2.eq_swap]
            refine ⟨v :: b :: r :: rs, bs, ?_, ?_, ?_, ?_⟩
            · refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hb_not_R, hR.1⟩⟩, ?_⟩
              · simp [hvb_ne, hvR]
              · rw [List.isChain_cons_cons, List.isChain_cons_cons]
                exact ⟨⟨hvb_ne, hvb_f⟩, ⟨hrb_ne.symm, hbr_f⟩, hR.2⟩
            · refine ⟨(List.nodup_cons.mp hB.1).2, ?_⟩
              exact hB.2.tail
            · intro x hxR hxbs
              simp only [List.mem_cons] at hxR
              rcases hxR with rfl | rfl | hxR
              · exact hvB (List.mem_cons_of_mem b hxbs)
              · exact (List.nodup_cons.mp hB.1).1 hxbs
              · exact hdisj (List.mem_cons.mpr hxR) (List.mem_cons_of_mem b hxbs)
            · intro x
              simp only [List.mem_cons, Finset.mem_insert]
              have hcx := hcov x
              simp only [List.mem_cons] at hcx
              tauto
        · have hrb_t : χ s(r, b) = true := by
            cases h : χ s(r, b) <;> simp_all
          by_cases hvr : χ s(v, r) = false
          · -- extend red path with v
            refine ⟨v :: r :: rs, b :: bs, ?_, hB, ?_, ?_⟩
            · refine ⟨List.nodup_cons.mpr ⟨hvR, hR.1⟩, ?_⟩
              rw [List.isChain_cons_cons]
              exact ⟨⟨hvr_ne, hvr⟩, hR.2⟩
            · intro x hxR hxB
              simp only [List.mem_cons] at hxR
              rcases hxR with rfl | hxR
              · exact hvB hxB
              · exact hdisj (List.mem_cons.mpr hxR) hxB
            · intro x
              simp only [List.mem_cons, Finset.mem_insert]
              have hcx := hcov x
              simp only [List.mem_cons] at hcx
              tauto
          · -- move r to front of blue path, prepend v
            have hvr_t : χ s(v, r) = true := by
              cases h : χ s(v, r) <;> simp_all
            have hr_not_B : r ∉ b :: bs := fun h => hdisj (by simp) h
            refine ⟨rs, v :: r :: b :: bs, ?_, ?_, ?_, ?_⟩
            · exact ⟨(List.nodup_cons.mp hR.1).2, hR.2.tail⟩
            · refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hr_not_B, hB.1⟩⟩, ?_⟩
              · simp [hvr_ne, hvB]
              · rw [List.isChain_cons_cons, List.isChain_cons_cons]
                exact ⟨⟨hvr_ne, hvr_t⟩, ⟨hrb_ne, hrb_t⟩, hB.2⟩
            · intro x hxrs hxB
              simp only [List.mem_cons] at hxB
              rcases hxB with rfl | rfl | hxB
              · exact hvR (List.mem_cons_of_mem r hxrs)
              · exact (List.nodup_cons.mp hR.1).1 hxrs
              · exact hdisj (List.mem_cons_of_mem r hxrs) (List.mem_cons.mpr hxB)
            · intro x
              simp only [List.mem_cons, Finset.mem_insert]
              have hcx := hcov x
              simp only [List.mem_cons] at hcx
              tauto

/-- Consequence of Gerencsér–Gyárfás: every 2-edge-colored `K_n` (`n ≥ 2`) contains a
monochromatic path of length `⌊n / 2⌋` vertices. -/
theorem gerencser_gyarfas_half_path {V : Type*} [Fintype V] [DecidableEq V]
    (χ : EdgeColoring V) (hn : 2 ≤ Fintype.card V) :
    ∃ (γ : Bool) (Q : List V), IsMonoPath χ γ Q ∧ Q.length = Fintype.card V / 2 := by
  obtain ⟨pR, pB, hR, hB, hdisj, hcov⟩ := gerencser_gyarfas_partition χ Finset.univ
  have hlen_sum : pR.length + pB.length = Fintype.card V := by
    have hdisj_to : Disjoint pR.toFinset pB.toFinset := by
      rw [Finset.disjoint_left]
      intro x hxR hxB
      exact hdisj (List.mem_toFinset.mp hxR) (List.mem_toFinset.mp hxB)
    have hunion : pR.toFinset ∪ pB.toFinset = Finset.univ := by
      ext x
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true]
      exact (hcov x).mpr (Finset.mem_univ x)
    have hc := Finset.card_union_of_disjoint hdisj_to
    rw [hunion, Finset.card_univ, List.toFinset_card_of_nodup hR.1,
      List.toFinset_card_of_nodup hB.1] at hc
    exact hc.symm
  have hhalf_pos : 0 < Fintype.card V / 2 := by omega
  by_cases hRbig : Fintype.card V / 2 ≤ pR.length
  · refine ⟨false, pR.take (Fintype.card V / 2), ?_, ?_⟩
    · refine ⟨?_, hR.1.sublist (List.take_sublist _ _), hR.2.take _⟩
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil, Nat.min_eq_left hRbig] at this
      omega
    · rw [List.length_take, Nat.min_eq_left hRbig]
  · have hBbig : Fintype.card V / 2 ≤ pB.length := by omega
    refine ⟨true, pB.take (Fintype.card V / 2), ?_, ?_⟩
    · refine ⟨?_, hB.1.sublist (List.take_sublist _ _), hB.2.take _⟩
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil, Nat.min_eq_left hBbig] at this
      omega
    · rw [List.length_take, Nat.min_eq_left hBbig]

/-! ### Tight lower bound: `f(n) ≥ ⌊√n⌋` for all `n ≥ 1` -/

private lemma chain_filter_A_le_succ_nonA {V : Type*} (A : Finset V) [DecidableEq V] :
    ∀ (p : List V), p.IsChain (fun u v => ¬(u ∈ A ∧ v ∈ A)) →
      (p.filter (· ∈ A)).length ≤ (p.filter (· ∉ A)).length + 1
  | [], _ => by simp
  | [x], _ => by
    by_cases hx : x ∈ A <;> simp [hx]
  | x :: y :: rest, hch => by
    rw [List.isChain_cons_cons] at hch
    have ih := chain_filter_A_le_succ_nonA A (y :: rest) hch.2
    by_cases hx : x ∈ A
    · have hy : y ∉ A := fun hy => hch.1 ⟨hx, hy⟩
      have hrest : (rest.filter (· ∈ A)).length ≤ (rest.filter (· ∉ A)).length + 1 :=
        chain_filter_A_le_succ_nonA A rest (by cases rest with | nil => simp | cons z zs => exact (List.isChain_cons_cons.mp hch.2).2)
      simp [hx, hy] at hrest ⊢
      omega
    · simp [hx] at ih ⊢
      omega

theorem erdos_gyarfas_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    Nat.sqrt n ≤ monoCoverNum n := by
  let m := Nat.sqrt n
  have hm_pos : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm_sq : m * m ≤ n := Nat.sqrt_le n
  let B : Finset (Fin n) := Finset.univ.filter (fun i => i.val < m - 1)
  let A : Finset (Fin n) := Bᶜ
  have hB_card : B.card = m - 1 := by
    have heq : B.card = (Finset.range (m - 1)).card := by
      apply Finset.card_bij (fun i _ => i.val)
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro k hk
        have hkm : k < m - 1 := Finset.mem_range.mp hk
        have hkn : k < n := by have : m ≤ m * m := Nat.le_mul_self m; omega
        exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
    rw [heq, Finset.card_range]
  have hA_card : A.card = n - (m - 1) := by
    simp [A, Finset.card_compl, hB_card]
  have hA_ge : m * m - m + 1 ≤ A.card := by have : m ≤ m * m := Nat.le_mul_self m; omega
  have hA_nonempty : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : A.card = 0 := by simp [h]
    nlinarith
  let χ : EdgeColoring (Fin n) :=
    Sym2.lift ⟨fun u v => decide (u ∈ A ∧ v ∈ A), by
      intro u v; simp [and_comm]⟩
  have hχ : ∀ u v : Fin n, χ s(u, v) = decide (u ∈ A ∧ v ∈ A) := fun _ _ => rfl
  suffices h : m ≤ monoCoverNumOn χ by
    exact h.trans (monoCoverNumOn_le_monoCoverNum χ)
  obtain ⟨γ, P, hP_card, hP_cov⟩ := exists_cover_eq_monoCoverNumOn χ
  suffices hmP : m ≤ P.card by exact hmP.trans hP_card
  cases γ
  · -- red (`false`): each red path covers at most `m` vertices in `A`
    have hpath_le : ∀ p ∈ P, (A.filter (· ∈ p)).card ≤ m := by
      intro p hp
      have hmp := hP_cov.1 p hp
      have hch : p.IsChain (fun u v => ¬(u ∈ A ∧ v ∈ A)) :=
        hmp.2.2.imp fun u v huv => by
          have := huv.2
          rw [hχ] at this
          simpa using this
      have hfl := chain_filter_A_le_succ_nonA A p hch
      have hA_eq : (A.filter (· ∈ p)).card = (p.filter (· ∈ A)).length := by
        have h1 : A.filter (· ∈ p) = (p.filter (· ∈ A)).toFinset := by
          ext x; simp [and_comm]
        rw [h1, List.toFinset_card_of_nodup (hmp.2.1.filter _)]
      have hB_le : (p.filter (· ∉ A)).length ≤ B.card := by
        have h1 : (p.filter (· ∉ A)).toFinset ⊆ B := by
          intro x hx
          have hmem := List.mem_filter.mp (List.mem_toFinset.mp hx)
          have hxnotA : x ∉ A := by simpa using hmem.2
          simpa [A] using hxnotA
        rw [← List.toFinset_card_of_nodup (hmp.2.1.filter _)]
        exact Finset.card_le_card h1
      omega
    have hsum_ge : A.card ≤ ∑ p ∈ P, (A.filter (· ∈ p)).card := by
      calc A.card
          ≤ (P.biUnion (fun p => A.filter (· ∈ p))).card := by
            apply Finset.card_le_card
            intro a ha
            obtain ⟨p, hp, hap⟩ := hP_cov.2 a
            exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨ha, hap⟩⟩
        _ ≤ ∑ p ∈ P, (A.filter (· ∈ p)).card := Finset.card_biUnion_le
    have hsum_le : ∑ p ∈ P, (A.filter (· ∈ p)).card ≤ P.card * m := by
      calc ∑ p ∈ P, (A.filter (· ∈ p)).card
          ≤ ∑ _p ∈ P, m := Finset.sum_le_sum hpath_le
        _ = P.card * m := by simp
    by_contra hlt
    have hpm : (m - 1) * m = m * m - m := Nat.sub_one_mul m m
    have hle : P.card ≤ m - 1 := by omega
    have hmul := Nat.mul_le_mul_right m hle
    omega
  · -- blue (`true`): every `b ∈ B` is isolated, so `[b] ∈ P`, plus at least one path meets `A`
    have hB_sub : B.image (fun b : Fin n => [b]) ⊆ P := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
      obtain ⟨q, hq, hbq⟩ := hP_cov.2 b
      have hq_eq : q = [b] := by
        have hqmp := hP_cov.1 q hq
        have hqlen : ∀ x ∈ q, x = b := by
          cases q with
          | nil => exact absurd rfl hqmp.1
          | cons u us =>
            cases us with
            | nil =>
              intro x hx
              simp only [List.mem_singleton] at hx hbq
              rw [hx, hbq]
            | cons v vs =>
              exfalso
              have hch := hqmp.2.2
              have hbu : b ∈ u :: v :: vs := hbq
              have hcontra : ∀ (l : List (Fin n)), l.IsChain (fun x y => x ≠ y ∧ χ s(x, y) = true) →
                  2 ≤ l.length → b ∈ l → False := by
                intro l
                induction l with
                | nil => simp
                | cons x xs ih =>
                  intro hcl hlen hbl
                  cases xs with
                  | nil => simp at hlen
                  | cons y ys =>
                    rw [List.isChain_cons_cons] at hcl
                    simp only [List.mem_cons] at hbl
                    rcases hbl with rfl | hbys
                    · have := hcl.1.2
                      rw [hχ] at this
                      have hxb : b ∈ A := (of_decide_eq_true this).1
                      exact (Finset.mem_compl.mp hxb) hb
                    · cases ys with
                      | nil =>
                        have hby : b = y := by simpa using hbys
                        subst hby
                        have := hcl.1.2
                        rw [hχ] at this
                        have hyb : b ∈ A := (of_decide_eq_true this).2
                        exact (Finset.mem_compl.mp hyb) hb
                      | cons z zs =>
                        exact ih hcl.2 (by simp) (by simpa [List.mem_cons] using hbys)
              exact hcontra (u :: v :: vs) hch (by simp) hbu
        cases q with
        | nil => exact absurd rfl hqmp.1
        | cons u us =>
          cases us with
          | nil =>
            have := hqlen u (by simp)
            simp [this]
          | cons v vs =>
            have hu := hqlen u (by simp)
            have hv := hqlen v (by simp)
            exact absurd (hu.trans hv.symm) ((List.isChain_cons_cons.mp hqmp.2.2).1.1)
      rwa [← hq_eq]
    obtain ⟨a, ha⟩ := hA_nonempty
    obtain ⟨pA, hpA, hapA⟩ := hP_cov.2 a
    have hpA_not_B : pA ∉ B.image (fun b : Fin n => [b]) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨b, hb, rfl⟩
      simp only [List.mem_singleton] at hapA
      subst hapA
      exact (Finset.mem_compl.mp ha) hb
    have hcard_ins : (insert pA (B.image (fun b : Fin n => [b]))).card ≤ P.card :=
      Finset.card_le_card (Finset.insert_subset hpA hB_sub)
    rw [Finset.card_insert_of_notMem hpA_not_B] at hcard_ins
    have himg_card : (B.image (fun b : Fin n => [b])).card = B.card :=
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)
    omega

theorem monoCoverNum_one : monoCoverNum 1 = 1 := by
  have h1 : 1 ≤ monoCoverNum 1 := by
    have := erdos_gyarfas_lower_bound 1 (by omega)
    simpa using this
  exact le_antisymm (monoCoverNum_le_self 1) h1

end JSP415
