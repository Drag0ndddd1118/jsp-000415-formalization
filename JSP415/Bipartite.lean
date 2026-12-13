/-
JSP-000415 / Erdős Problem #518 — Bipartite Path Lemmas & Self-Contained Bipartite Ramsey

Implements:
- Complete bipartite alternating path builders (`interleaveEq`, `interleavePlusOne`,
  `completeBipMaxPath`, `completeBipCoverX`).
- Self-contained bipartite path Ramsey (`bip_ramsey_even`), proved via 2N-step DFS midpoint
  analysis (replacing Gyárfás–Lehel 1973 Lemma 2.1 with a short constructive Lean proof).
- Lemma 2.2 (`bipartite_long_path`).
- Lemma 2.3 (`bipartite_decomposition`).
- Lemma 2.4 (`bipartite_decomposition_Y0`).
-/
import JSP415.Defs

namespace JSP415

section AdjPath

variable {V : Type*}

/-- A simple path in a symmetric relation `adj` (nonempty, nodup, adjacent consecutive pairs). -/
def IsAdjPath (adj : V → V → Prop) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain (fun u v => u ≠ v ∧ adj u v)

/-- Possibly empty simple path in a symmetric relation `adj`. -/
def IsAdjChain (adj : V → V → Prop) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain (fun u v => u ≠ v ∧ adj u v)

lemma isAdjPath_of_isMonoPath {χ : EdgeColoring V} {γ : Bool} {p : List V}
    (h : IsMonoPath χ γ p) : IsAdjPath (fun u v => χ s(u, v) = γ) p := h

lemma isMonoPath_of_isAdjPath {χ : EdgeColoring V} {γ : Bool} {p : List V}
    (h : IsAdjPath (fun u v => χ s(u, v) = γ) p) : IsMonoPath χ γ p := h

lemma isAdjPath_singleton (adj : V → V → Prop) (v : V) : IsAdjPath adj [v] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton v, by simp⟩

lemma isAdjChain_reverse {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u)
    {p : List V} (h : IsAdjChain adj p) : IsAdjChain adj p.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, ?_⟩
  rw [List.isChain_reverse]
  exact h.2.imp fun u v huv => ⟨huv.1.symm, hsym u v huv.2⟩

lemma isAdjPath_reverse {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u)
    {p : List V} (h : IsAdjPath adj p) : IsAdjPath adj p.reverse :=
  ⟨by simpa using h.1, isAdjChain_reverse hsym h.2⟩

lemma isAdjPath_append {adj : V → V → Prop} {p q : List V}
    (hp : IsAdjPath adj p) (hq : IsAdjPath adj q) (hdisj : p.Disjoint q)
    (hjoin : adj (p.getLast hp.1) (q.head hq.1)) :
    IsAdjPath adj (p ++ q) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil hp.1 q, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨hp.2.1, hq.2.1, fun a ha b hb hab => by
      subst hab; exact hdisj ha hb⟩
  · rw [List.isChain_append]
    refine ⟨hp.2.2, hq.2.2, ?_⟩
    intro x hx y hy
    have hxl : x = p.getLast hp.1 := by
      have := List.getLast?_eq_some_getLast hp.1
      rw [hx] at this; exact Option.some.inj this
    have hyh : y = q.head hq.1 := by
      have := List.head?_eq_some_head hq.1
      rw [hy] at this; exact Option.some.inj this
    subst hxl; subst hyh
    exact ⟨fun heq => hdisj (List.getLast_mem hp.1) (heq ▸ List.head_mem hq.1), hjoin⟩

/-! ### Complete bipartite alternating path builders -/

/-- Interleave `xs = [x₀, ..., x_{k-1}]` and `ys = [y₀, ..., y_{k-1}]` as
`[x₀, y₀, x₁, y₁, ..., x_{k-1}, y_{k-1}]`. -/
def interleaveEq : List V → List V → List V
  | x :: xs, y :: ys => x :: y :: interleaveEq xs ys
  | _, _ => []

/-- Interleave `xs = [x₀, ..., x_k]` and `ys = [y₀, ..., y_{k-1}]` as
`[x₀, y₀, ..., y_{k-1}, x_k]`. -/
def interleavePlusOne : List V → List V → List V
  | [x], [] => [x]
  | x :: xs, y :: ys => x :: y :: interleavePlusOne xs ys
  | xs, _ => xs

lemma length_interleaveEq : ∀ (xs ys : List V), xs.length = ys.length →
    (interleaveEq xs ys).length = 2 * xs.length
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [interleaveEq, List.length_cons, length_interleaveEq xs ys h]
    omega

lemma mem_interleaveEq : ∀ (xs ys : List V), xs.length = ys.length →
    ∀ v, v ∈ interleaveEq xs ys ↔ v ∈ xs ∨ v ∈ ys
  | [], [], _, v => by simp [interleaveEq]
  | x :: xs, y :: ys, h, v => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [interleaveEq, List.mem_cons, mem_interleaveEq xs ys h v]
    tauto

lemma interleaveEq_head : ∀ (xs ys : List V) (_ : xs.length = ys.length)
    (hne : xs ≠ []) (hne' : (interleaveEq xs ys) ≠ []),
    (interleaveEq xs ys).head hne' = xs.head hne
  | [], _, _, hne, _ => absurd rfl hne
  | x :: _, y :: _, _, _, _ => rfl
  | _ :: _, [], h, _, _ => by simp at h

lemma interleaveEq_getLast : ∀ (xs ys : List V) (_ : xs.length = ys.length)
    (hne : ys ≠ []) (hne' : (interleaveEq xs ys) ≠ []),
    (interleaveEq xs ys).getLast hne' = ys.getLast hne
  | [], [], _, hne, _ => absurd rfl hne
  | [x], [y], _, _, _ => rfl
  | x :: x' :: xs, y :: y' :: ys, h, _, hne' => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have h1 : interleaveEq (x' :: xs) (y' :: ys) ≠ [] := by
      simp [interleaveEq]
    have h2 : y' :: ys ≠ [] := List.cons_ne_nil _ _
    have h' : (x' :: xs).length = (y' :: ys).length := by simp; omega
    have ih := interleaveEq_getLast (x' :: xs) (y' :: ys) h' h2 h1
    change (x :: y :: interleaveEq (x' :: xs) (y' :: ys)).getLast _ = (y :: y' :: ys).getLast _
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons h1, List.getLast_cons h2]
    exact ih
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | [_], _ :: _ :: _, h, _, _ => by simp at h
  | _ :: _ :: _, [_], h, _, _ => by simp at h

lemma isAdjChain_interleaveEq {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u) :
    ∀ (xs ys : List V), xs.length = ys.length →
      xs.Nodup → ys.Nodup → xs.Disjoint ys →
      (∀ x ∈ xs, ∀ y ∈ ys, adj x y) →
      IsAdjChain adj (interleaveEq xs ys)
  | [], [], _, _, _, _, _ => ⟨List.nodup_nil, by simp [interleaveEq]⟩
  | x :: xs, y :: ys, h, hxnd, hynd, hdisj, hadj => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hx_n : x ∉ xs := (List.nodup_cons.mp hxnd).1
    have hy_n : y ∉ ys := (List.nodup_cons.mp hynd).1
    have hdisj' : xs.Disjoint ys := fun a ha hb =>
      hdisj (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem y hb)
    have hadj' : ∀ a ∈ xs, ∀ b ∈ ys, adj a b := fun a ha b hb =>
      hadj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem y hb)
    have ih := isAdjChain_interleaveEq hsym xs ys h
      (List.nodup_cons.mp hxnd).2 (List.nodup_cons.mp hynd).2 hdisj' hadj'
    have hxy_ne : x ≠ y := fun heq => hdisj List.mem_cons_self (heq ▸ List.mem_cons_self)
    have hx_not_ih : x ∉ interleaveEq xs ys := by
      rw [mem_interleaveEq xs ys h]
      rintro (h1 | h2)
      · exact hx_n h1
      · exact hdisj (by simp) (List.mem_cons_of_mem y h2)
    have hy_not_ih : y ∉ interleaveEq xs ys := by
      rw [mem_interleaveEq xs ys h]
      rintro (h1 | h2)
      · exact hdisj (List.mem_cons_of_mem x h1) (by simp)
      · exact hy_n h2
    refine ⟨?_, ?_⟩
    · simp only [interleaveEq, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hxy_ne, hx_not_ih⟩, hy_not_ih, ih.1⟩
    · simp only [interleaveEq]
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          simp only [interleaveEq, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hxy_ne, hadj x (by simp) y (by simp)⟩
        | cons b bs => simp at h
      | cons a as =>
        cases ys with
        | nil => simp at h
        | cons b bs =>
          simp only [interleaveEq, List.isChain_cons_cons]
          have hya_ne : y ≠ a := fun heq =>
            hdisj (List.mem_cons_of_mem x List.mem_cons_self) (heq ▸ List.mem_cons_self)
          refine ⟨⟨hxy_ne, hadj x (by simp) y (by simp)⟩,
            ⟨hya_ne, hsym a y (hadj a (List.mem_cons_of_mem x (by simp)) y (by simp))⟩,
            by simpa [interleaveEq] using ih.2⟩

lemma length_interleavePlusOne : ∀ (xs ys : List V), xs.length = ys.length + 1 →
    (interleavePlusOne xs ys).length = xs.length + ys.length
  | [x], [], _ => rfl
  | x :: x' :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    have h' : (x' :: xs).length = ys.length + 1 := by simp; omega
    have ih := length_interleavePlusOne (x' :: xs) ys h'
    simp only [interleavePlusOne, List.length_cons] at ih ⊢
    omega
  | [], _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h
  | [_], _ :: _, h => by simp at h

lemma mem_interleavePlusOne : ∀ (xs ys : List V), xs.length = ys.length + 1 →
    ∀ v, v ∈ interleavePlusOne xs ys ↔ v ∈ xs ∨ v ∈ ys
  | [x], [], _, v => by simp [interleavePlusOne]
  | x :: x' :: xs, y :: ys, h, v => by
    simp only [List.length_cons] at h
    have h' : (x' :: xs).length = ys.length + 1 := by simp; omega
    have ih := mem_interleavePlusOne (x' :: xs) ys h' v
    simp only [interleavePlusOne, List.mem_cons] at ih ⊢
    tauto
  | [], _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h

lemma interleavePlusOne_ne_nil : ∀ (xs ys : List V), xs.length = ys.length + 1 →
    interleavePlusOne xs ys ≠ []
  | [x], [], _ => List.cons_ne_nil _ _
  | x :: x' :: xs, y :: ys, _ => List.cons_ne_nil _ _
  | [], _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h
  | [_], _ :: _, h => by simp at h

lemma interleavePlusOne_head : ∀ (xs ys : List V) (h : xs.length = ys.length + 1)
    (hne : xs ≠ []),
    (interleavePlusOne xs ys).head (interleavePlusOne_ne_nil xs ys h) = xs.head hne
  | [x], [], _, _ => rfl
  | x :: _ :: _, y :: _, _, _ => rfl
  | [], _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h

lemma interleavePlusOne_getLast : ∀ (xs ys : List V) (h : xs.length = ys.length + 1)
    (hne : xs ≠ []),
    (interleavePlusOne xs ys).getLast (interleavePlusOne_ne_nil xs ys h) = xs.getLast hne
  | [x], [], _, _ => rfl
  | x :: x' :: xs, y :: ys, h, _ => by
    simp only [List.length_cons] at h
    have h' : (x' :: xs).length = ys.length + 1 := by simp; omega
    have h1 := interleavePlusOne_ne_nil (x' :: xs) ys h'
    have h2 : x' :: xs ≠ [] := List.cons_ne_nil _ _
    have ih := interleavePlusOne_getLast (x' :: xs) ys h' h2
    change (x :: y :: interleavePlusOne (x' :: xs) ys).getLast _ = (x :: x' :: xs).getLast _
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons h1, List.getLast_cons h2]
    exact ih
  | [], _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h

lemma isAdjPath_interleavePlusOne {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u) :
    ∀ (xs ys : List V), xs.length = ys.length + 1 →
      xs.Nodup → ys.Nodup → xs.Disjoint ys →
      (∀ x ∈ xs, ∀ y ∈ ys, adj x y) →
      IsAdjPath adj (interleavePlusOne xs ys)
  | [x], [], _, _, _, _, _ => isAdjPath_singleton adj x
  | x :: x' :: xs, y :: ys, h, hxnd, hynd, hdisj, hadj => by
    simp only [List.length_cons] at h
    have h' : (x' :: xs).length = ys.length + 1 := by simp; omega
    have hx_n : x ∉ x' :: xs := (List.nodup_cons.mp hxnd).1
    have hy_n : y ∉ ys := (List.nodup_cons.mp hynd).1
    have hdisj' : (x' :: xs).Disjoint ys := fun a ha hb =>
      hdisj (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem y hb)
    have hadj' : ∀ a ∈ x' :: xs, ∀ b ∈ ys, adj a b := fun a ha b hb =>
      hadj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem y hb)
    have ih := isAdjPath_interleavePlusOne hsym (x' :: xs) ys h'
      (List.nodup_cons.mp hxnd).2 (List.nodup_cons.mp hynd).2 hdisj' hadj'
    have hxy_ne : x ≠ y := fun heq => hdisj List.mem_cons_self (heq ▸ List.mem_cons_self)
    have hyx'_ne : y ≠ x' := fun heq =>
      hdisj (List.mem_cons_of_mem x List.mem_cons_self) (heq ▸ List.mem_cons_self)
    have hx_not_ih : x ∉ interleavePlusOne (x' :: xs) ys := by
      rw [mem_interleavePlusOne (x' :: xs) ys h']
      rintro (h1 | h2)
      · exact hx_n h1
      · exact hdisj (by simp) (List.mem_cons_of_mem y h2)
    have hy_not_ih : y ∉ interleavePlusOne (x' :: xs) ys := by
      rw [mem_interleavePlusOne (x' :: xs) ys h']
      rintro (h1 | h2)
      · exact hdisj (List.mem_cons_of_mem x h1) (by simp)
      · exact hy_n h2
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · simp only [interleavePlusOne, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hxy_ne, hx_not_ih⟩, hy_not_ih, ih.2.1⟩
    · have hih_hd : (interleavePlusOne (x' :: xs) ys).head ih.1 = x' :=
        interleavePlusOne_head (x' :: xs) ys h' (List.cons_ne_nil _ _)
      change (x :: y :: interleavePlusOne (x' :: xs) ys).IsChain _
      cases hq : interleavePlusOne (x' :: xs) ys with
      | nil => exact absurd hq ih.1
      | cons z zs =>
        have hz : z = x' := by
          have := hih_hd
          simp [hq] at this
          exact this
        subst z
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        have htail_ch := ih.2.2
        rw [hq] at htail_ch
        exact ⟨⟨hxy_ne, hadj x (by simp) y (by simp)⟩,
          ⟨hyx'_ne, hsym x' y (hadj x' (List.mem_cons_of_mem x (by simp)) y (by simp))⟩,
          htail_ch⟩
  | [], _, h, _, _, _, _ => by simp at h
  | _ :: _ :: _, [], h, _, _, _, _ => by simp at h
  | [_], _ :: _, h, _, _, _, _ => by simp at h

variable [DecidableEq V]

/-- Helper: given a finset `S` and `s₀ ∈ S`, produce a nodup list of all elements of `S`
starting with `s₀`. -/
lemma exists_nodup_head (S : Finset V) (s₀ : V) (hs₀ : s₀ ∈ S) :
    ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.length = S.card ∧
      ∃ hne : l ≠ [], l.head hne = s₀ := by
  let rest := (S.erase s₀).toList
  refine ⟨s₀ :: rest, ?_, ?_, ?_, List.cons_ne_nil _ _, rfl⟩
  · exact List.nodup_cons.mpr ⟨by simp [rest], Finset.nodup_toList _⟩
  · intro x
    simp only [List.mem_cons, rest, Finset.mem_toList, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hx⟩)
      · exact hs₀
      · exact hx
    · intro hx
      by_cases h : x = s₀
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
  · simp [rest, Finset.card_erase_of_mem hs₀]
    have := Finset.card_pos.mpr ⟨s₀, hs₀⟩
    omega

/-- Helper: given a finset `S` and `s₁ ∈ S`, produce a nodup list of all elements of `S`
ending with `s₁`. -/
lemma exists_nodup_last (S : Finset V) (s₁ : V) (hs₁ : s₁ ∈ S) :
    ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.length = S.card ∧
      ∃ hne : l ≠ [], l.getLast hne = s₁ := by
  obtain ⟨l, hnd, hmem, hlen, hne, hhd⟩ := exists_nodup_head S s₁ hs₁
  refine ⟨l.reverse, List.nodup_reverse.mpr hnd, fun x => by simpa using hmem x,
    by simpa using hlen, by simpa using hne, ?_⟩
  simpa [List.getLast_reverse] using hhd

omit [DecidableEq V] in
/-- Helper: subset list of length `k ≤ S.card`. -/
lemma exists_nodup_sublist (S : Finset V) (k : ℕ) (hk : k ≤ S.card) :
    ∃ l : List V, l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = k := by
  refine ⟨S.toList.take k, (Finset.nodup_toList S).sublist (List.take_sublist _ _),
    fun x hx => Finset.mem_toList.mp (List.mem_of_mem_take hx), ?_⟩
  rw [List.length_take, Finset.length_toList, Nat.min_eq_left hk]

/-- Helper: subset list of length `k` (`1 ≤ k ≤ S.card`) starting at a chosen `s₀ ∈ S`. -/
lemma exists_nodup_sublist_head (S : Finset V) (s₀ : V) (hs₀ : s₀ ∈ S)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ S.card) :
    ∃ l : List V, l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = k ∧
      ∃ hne : l ≠ [], l.head hne = s₀ := by
  obtain ⟨l₀, hnd₀, hmem₀, hlen₀, hne₀, hhd₀⟩ := exists_nodup_head S s₀ hs₀
  have htake_ne : l₀.take k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, hlen₀, Nat.min_eq_left hk2, List.length_nil] at this
    omega
  refine ⟨l₀.take k, hnd₀.sublist (List.take_sublist _ _),
    fun x hx => (hmem₀ x).mp (List.mem_of_mem_take hx),
    by rw [List.length_take, hlen₀, Nat.min_eq_left hk2],
    htake_ne, ?_⟩
  cases l₀ with
  | nil => exact absurd rfl hne₀
  | cons a as =>
    cases k with
    | zero => omega
    | succ k' =>
      simpa using hhd₀

/-- Complete bipartite path of length `2 * k` from equal-sized subsets `X, Y`, with prescribed
start `x₀ ∈ X` (optional) and end `y₁ ∈ Y` (optional). -/
lemma complete_bip_path_eq {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u)
    {X Y : Finset V} (hdisj : Disjoint X Y) (hadj : ∀ x ∈ X, ∀ y ∈ Y, adj x y)
    (hcard : X.card = Y.card) (hpos : 1 ≤ X.card) :
    ∃ p : List V, IsAdjPath adj p ∧ p.length = 2 * X.card ∧
      (∀ v, v ∈ p ↔ v ∈ X ∪ Y) := by
  let xs := X.toList
  let ys := Y.toList
  have hlen : xs.length = ys.length := by simp [xs, ys, hcard]
  have hd : xs.Disjoint ys := fun a ha hb =>
    Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
  have ha' : ∀ x ∈ xs, ∀ y ∈ ys, adj x y := fun x hx y hy =>
    hadj x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy)
  have hch := isAdjChain_interleaveEq hsym xs ys hlen
    (Finset.nodup_toList X) (Finset.nodup_toList Y) hd ha'
  have hplen : (interleaveEq xs ys).length = 2 * X.card := by
    rw [length_interleaveEq xs ys hlen]; simp [xs]
  have hne : interleaveEq xs ys ≠ [] := by
    intro h; rw [h] at hplen; simp only [List.length_nil] at hplen; omega
  refine ⟨interleaveEq xs ys, ⟨hne, hch⟩, hplen, fun v => ?_⟩
  rw [mem_interleaveEq xs ys hlen]
  simp [xs, ys]

lemma complete_bip_path_eq_ends {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u)
    {X Y : Finset V} (hdisj : Disjoint X Y) (hadj : ∀ x ∈ X, ∀ y ∈ Y, adj x y)
    (hcard : X.card = Y.card) (x₀ y₁ : V) (hx₀ : x₀ ∈ X) (hy₁ : y₁ ∈ Y) :
    ∃ p : List V, IsAdjPath adj p ∧ p.length = 2 * X.card ∧
      (∀ v, v ∈ p ↔ v ∈ X ∪ Y) ∧
      ∃ hne : p ≠ [], p.head hne = x₀ ∧ p.getLast hne = y₁ := by
  obtain ⟨xs, hxs_nd, hxs_mem, hxs_len, hxs_ne, hxs_hd⟩ := exists_nodup_head X x₀ hx₀
  obtain ⟨ys, hys_nd, hys_mem, hys_len, hys_ne, hys_last⟩ := exists_nodup_last Y y₁ hy₁
  have hlen : xs.length = ys.length := by rw [hxs_len, hys_len, hcard]
  have hd : xs.Disjoint ys := fun a ha hb =>
    Finset.disjoint_left.mp hdisj ((hxs_mem a).mp ha) ((hys_mem a).mp hb)
  have ha' : ∀ x ∈ xs, ∀ y ∈ ys, adj x y := fun x hx y hy =>
    hadj x ((hxs_mem x).mp hx) y ((hys_mem y).mp hy)
  have hch := isAdjChain_interleaveEq hsym xs ys hlen hxs_nd hys_nd hd ha'
  have hplen : (interleaveEq xs ys).length = 2 * X.card := by
    rw [length_interleaveEq xs ys hlen, hxs_len]
  have hpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hne : interleaveEq xs ys ≠ [] := by
    intro h; rw [h] at hplen; simp only [List.length_nil] at hplen; omega
  refine ⟨interleaveEq xs ys, ⟨hne, hch⟩, hplen, fun v => ?_, hne, ?_, ?_⟩
  · rw [mem_interleaveEq xs ys hlen, hxs_mem, hys_mem, Finset.mem_union]
  · rw [interleaveEq_head xs ys hlen hxs_ne hne, hxs_hd]
  · rw [interleaveEq_getLast xs ys hlen hys_ne hne, hys_last]

lemma complete_bip_path_eq_start {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u)
    {X Y : Finset V} (hdisj : Disjoint X Y) (hadj : ∀ x ∈ X, ∀ y ∈ Y, adj x y)
    (hcard : X.card = Y.card) (x₀ : V) (hx₀ : x₀ ∈ X) :
    ∃ p : List V, IsAdjPath adj p ∧ p.length = 2 * X.card ∧
      (∀ v, v ∈ p ↔ v ∈ X ∪ Y) ∧
      ∃ hne : p ≠ [], p.head hne = x₀ := by
  have hYne : Y.Nonempty := Finset.card_pos.mp (by rw [← hcard]; exact Finset.card_pos.mpr ⟨x₀, hx₀⟩)
  obtain ⟨y₁, hy₁⟩ := hYne
  obtain ⟨p, hp, hlen, hmem, hne, hhd, _⟩ := complete_bip_path_eq_ends hsym hdisj hadj hcard x₀ y₁ hx₀ hy₁
  exact ⟨p, hp, hlen, hmem, hne, hhd⟩

lemma complete_bip_path_eq_end {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u)
    {X Y : Finset V} (hdisj : Disjoint X Y) (hadj : ∀ x ∈ X, ∀ y ∈ Y, adj x y)
    (hcard : X.card = Y.card) (y₁ : V) (hy₁ : y₁ ∈ Y) :
    ∃ p : List V, IsAdjPath adj p ∧ p.length = 2 * X.card ∧
      (∀ v, v ∈ p ↔ v ∈ X ∪ Y) ∧
      ∃ hne : p ≠ [], p.getLast hne = y₁ := by
  have hXne : X.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Finset.card_pos.mpr ⟨y₁, hy₁⟩)
  obtain ⟨x₀, hx₀⟩ := hXne
  obtain ⟨p, hp, hlen, hmem, hne, _, hlast⟩ := complete_bip_path_eq_ends hsym hdisj hadj hcard x₀ y₁ hx₀ hy₁
  exact ⟨p, hp, hlen, hmem, hne, hlast⟩

/-- Path in complete bipartite `X × Y` starting at `x₀ ∈ X`, length `min (2|Y| + 1) (2|X|)`. -/
lemma complete_bip_path_from_X {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u)
    {X Y : Finset V} (hdisj : Disjoint X Y) (hadj : ∀ x ∈ X, ∀ y ∈ Y, adj x y)
    (x₀ : V) (hx₀ : x₀ ∈ X) :
    ∃ p : List V, IsAdjPath adj p ∧ p.length = min (2 * Y.card + 1) (2 * X.card) ∧
      (∀ v ∈ p, v ∈ X ∪ Y) ∧ ∃ hne : p ≠ [], p.head hne = x₀ := by
  by_cases hle : X.card ≤ Y.card
  · obtain ⟨ys, hys_nd, hys_mem, hys_len⟩ := exists_nodup_sublist Y X.card hle
    obtain ⟨xs, hxs_nd, hxs_mem, hxs_len, hxs_ne, hxs_hd⟩ := exists_nodup_head X x₀ hx₀
    have hlen : xs.length = ys.length := by rw [hxs_len, hys_len]
    have hd : xs.Disjoint ys := fun a ha hb =>
      Finset.disjoint_left.mp hdisj ((hxs_mem a).mp ha) (hys_mem a hb)
    have ha' : ∀ x ∈ xs, ∀ y ∈ ys, adj x y := fun x hx y hy =>
      hadj x ((hxs_mem x).mp hx) y (hys_mem y hy)
    have hch := isAdjChain_interleaveEq hsym xs ys hlen hxs_nd hys_nd hd ha'
    have hplen : (interleaveEq xs ys).length = 2 * X.card := by
      rw [length_interleaveEq xs ys hlen, hxs_len]
    have hpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    have hne : interleaveEq xs ys ≠ [] := by
      intro h; rw [h] at hplen; simp only [List.length_nil] at hplen; omega
    refine ⟨interleaveEq xs ys, ⟨hne, hch⟩, ?_, ?_, hne, ?_⟩
    · rw [hplen]; omega
    · intro v hv
      rw [mem_interleaveEq xs ys hlen] at hv
      rcases hv with h1 | h2
      · exact Finset.mem_union_left _ ((hxs_mem v).mp h1)
      · exact Finset.mem_union_right _ (hys_mem v h2)
    · rw [interleaveEq_head xs ys hlen hxs_ne hne, hxs_hd]
  · have hlt : Y.card + 1 ≤ X.card := by omega
    obtain ⟨xs, hxs_nd, hxs_mem, hxs_len, hxs_ne, hxs_hd⟩ :=
      exists_nodup_sublist_head X x₀ hx₀ (Y.card + 1) (by omega) hlt
    let ys := Y.toList
    have hlen : xs.length = ys.length + 1 := by simp [ys, hxs_len]
    have hd : xs.Disjoint ys := fun a ha hb =>
      Finset.disjoint_left.mp hdisj (hxs_mem a ha) (Finset.mem_toList.mp hb)
    have ha' : ∀ x ∈ xs, ∀ y ∈ ys, adj x y := fun x hx y hy =>
      hadj x (hxs_mem x hx) y (Finset.mem_toList.mp hy)
    have hp := isAdjPath_interleavePlusOne hsym xs ys hlen hxs_nd (Finset.nodup_toList Y) hd ha'
    have hplen : (interleavePlusOne xs ys).length = 2 * Y.card + 1 := by
      rw [length_interleavePlusOne xs ys hlen, hxs_len]; simp [ys]; omega
    refine ⟨interleavePlusOne xs ys, hp, ?_, ?_, hp.1, ?_⟩
    · rw [hplen]; omega
    · intro v hv
      rw [mem_interleavePlusOne xs ys hlen] at hv
      rcases hv with h1 | h2
      · exact Finset.mem_union_left _ (hxs_mem v h1)
      · exact Finset.mem_union_right _ (Finset.mem_toList.mp h2)
    · rw [interleavePlusOne_head xs ys hlen hxs_ne, hxs_hd]

/-- Cover all vertices of `X` using at most `⌈|X| / (|Y| + 1)⌉ = (|X| + |Y|) / (|Y| + 1)`
paths in a complete bipartite graph `X × Y`. -/
lemma complete_bip_cover_X {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u) :
    ∀ (k : ℕ) (X Y : Finset V), X.card = k → Disjoint X Y →
      (∀ x ∈ X, ∀ y ∈ Y, adj x y) →
      ∃ P : Finset (List V),
        P.card ≤ (X.card + Y.card) / (Y.card + 1) ∧
        (∀ p ∈ P, IsAdjPath adj p ∧ ∀ v ∈ p, v ∈ X ∪ Y) ∧
        (∀ x ∈ X, ∃ p ∈ P, x ∈ p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X Y hXk hdisj hadj
    by_cases hXe : X = ∅
    · subst hXe
      exact ⟨∅, by simp, by simp, by simp⟩
    · have hXpos : 1 ≤ X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hXe)
      by_cases hsmall : X.card ≤ Y.card + 1
      · obtain ⟨ys, hys_nd, hys_mem, hys_len⟩ :=
          exists_nodup_sublist Y (X.card - 1) (by omega)
        let xs := X.toList
        have hlen : xs.length = ys.length + 1 := by simp [xs, hys_len]; omega
        have hd : xs.Disjoint ys := fun a ha hb =>
          Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp ha) (hys_mem a hb)
        have ha' : ∀ x ∈ xs, ∀ y ∈ ys, adj x y := fun x hx y hy =>
          hadj x (Finset.mem_toList.mp hx) y (hys_mem y hy)
        have hp := isAdjPath_interleavePlusOne hsym xs ys hlen (Finset.nodup_toList X) hys_nd hd ha'
        refine ⟨{interleavePlusOne xs ys}, ?_, ?_, ?_⟩
        · simp only [Finset.card_singleton]
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
        · intro p hp_mem
          simp only [Finset.mem_singleton] at hp_mem
          subst hp_mem
          refine ⟨hp, fun v hv => ?_⟩
          rw [mem_interleavePlusOne xs ys hlen] at hv
          rcases hv with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_toList.mp h1)
          · exact Finset.mem_union_right _ (hys_mem v h2)
        · intro x hx
          refine ⟨interleavePlusOne xs ys, Finset.mem_singleton_self _, ?_⟩
          rw [mem_interleavePlusOne xs ys hlen]
          exact Or.inl (Finset.mem_toList.mpr hx)
      · have hbig : Y.card + 1 < X.card := by omega
        obtain ⟨xs, hxs_nd, hxs_mem, hxs_len⟩ :=
          exists_nodup_sublist X (Y.card + 1) (by omega)
        let ys := Y.toList
        have hlen : xs.length = ys.length + 1 := by simp [ys, hxs_len]
        have hd : xs.Disjoint ys := fun a ha hb =>
          Finset.disjoint_left.mp hdisj (hxs_mem a ha) (Finset.mem_toList.mp hb)
        have ha' : ∀ x ∈ xs, ∀ y ∈ ys, adj x y := fun x hx y hy =>
          hadj x (hxs_mem x hx) y (Finset.mem_toList.mp hy)
        have hp := isAdjPath_interleavePlusOne hsym xs ys hlen hxs_nd (Finset.nodup_toList Y) hd ha'
        let X' := X \ xs.toFinset
        have hsub : xs.toFinset ⊆ X := fun x hx => hxs_mem x (List.mem_toFinset.mp hx)
        have hX'_card : X'.card = X.card - (Y.card + 1) := by
          rw [Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hxs_nd, hxs_len]
        have hX'_lt : X'.card < k := by omega
        have hdisj' : Disjoint X' Y := hdisj.mono_left Finset.sdiff_subset
        have hadj' : ∀ x ∈ X', ∀ y ∈ Y, adj x y := fun x hx y hy =>
          hadj x (Finset.mem_sdiff.mp hx).1 y hy
        obtain ⟨P', hP'_card, hP'_valid, hP'_cov⟩ :=
          ih X'.card hX'_lt X' Y rfl hdisj' hadj'
        refine ⟨insert (interleavePlusOne xs ys) P', ?_, ?_, ?_⟩
        · have hdiv : (X'.card + Y.card) / (Y.card + 1) + 1 = (X.card + Y.card) / (Y.card + 1) := by
            have heq : X.card + Y.card = (X'.card + Y.card) + (Y.card + 1) := by omega
            rw [heq, Nat.add_div_right _ (by omega)]
          exact (Finset.card_insert_le _ _).trans (by omega)
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · refine ⟨hp, fun v hv => ?_⟩
            rw [mem_interleavePlusOne xs ys hlen] at hv
            rcases hv with h1 | h2
            · exact Finset.mem_union_left _ (hxs_mem v h1)
            · exact Finset.mem_union_right _ (Finset.mem_toList.mp h2)
          · obtain ⟨hq_path, hq_sub⟩ := hP'_valid q hq'
            exact ⟨hq_path, fun v hv =>
              (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) (hq_sub v hv)⟩
        · intro x hx
          by_cases hxxs : x ∈ xs.toFinset
          · refine ⟨interleavePlusOne xs ys, Finset.mem_insert_self _ _, ?_⟩
            rw [mem_interleavePlusOne xs ys hlen]
            exact Or.inl (List.mem_toFinset.mp hxxs)
          · obtain ⟨q, hq, hxq⟩ := hP'_cov x (Finset.mem_sdiff.mpr ⟨hx, hxxs⟩)
            exact ⟨q, Finset.mem_insert_of_mem hq, hxq⟩

/-! ### Self-contained Bipartite Path Ramsey (replacing Gyárfás–Lehel 1973 Lemma 2.1) -/

private structure DFSState (V : Type*) where
  DA : Finset V
  DB : Finset V
  P : List V
  UA : Finset V
  UB : Finset V

private lemma bip_ramsey_even_aux {V : Type*} [DecidableEq V]
    (χ : EdgeColoring V) (γ : Bool) (A B : Finset V) (hdisj : Disjoint A B) (N : ℕ)
    (hA : A.card = N) (hB : B.card = N) :
    ∀ (steps : ℕ), steps ≤ 4 * N →
      ∃ st : DFSState V,
        st.DA ⊆ A ∧ st.UA ⊆ A ∧ st.DB ⊆ B ∧ st.UB ⊆ B ∧
        Disjoint st.DA st.UA ∧ Disjoint st.DB st.UB ∧
        (∀ x ∈ st.P, x ∈ A ∪ B) ∧
        IsAdjChain (fun u v => χ s(u, v) = !γ) st.P ∧
        (∀ x ∈ st.P, x ∉ st.DA ∧ x ∉ st.UA ∧ x ∉ st.DB ∧ x ∉ st.UB) ∧
        (∀ x ∈ A, x ∈ st.DA ∨ x ∈ st.UA ∨ x ∈ st.P) ∧
        (∀ y ∈ B, y ∈ st.DB ∨ y ∈ st.UB ∨ y ∈ st.P) ∧
        (∀ x ∈ st.DA, ∀ y ∈ st.UB, χ s(x, y) = γ) ∧
        (∀ y ∈ st.DB, ∀ x ∈ st.UA, χ s(x, y) = γ) ∧
        st.P.IsChain (fun u v => (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
        2 * (st.UA.card + st.UB.card) + st.P.length = 4 * N - steps := by
  intro steps
  induction steps with
  | zero =>
    intro _
    refine ⟨⟨∅, ∅, [], A, B⟩,
      Finset.empty_subset _, Finset.Subset.refl _, Finset.empty_subset _, Finset.Subset.refl _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      by simp, ⟨List.nodup_nil, by simp⟩,
      by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
    simp [hA, hB]; omega
  | succ s ih =>
    intro hs
    obtain ⟨st, hDA, hUA, hDB, hUB, hdA, hdB, hPsub, hPch, hPdisj,
      hcovA, hcovB, hDAUB, hDBUA, hPalt, hmeas⟩ := ih (by omega)
    have hcardA : st.DA.card + st.UA.card + (st.P.filter (· ∈ A)).length = N := by
      let PA := (st.P.filter (· ∈ A)).toFinset
      have hPA_card : PA.card = (st.P.filter (· ∈ A)).length :=
        List.toFinset_card_of_nodup (hPch.1.filter _)
      have h1 : Disjoint st.DA PA := by
        rw [Finset.disjoint_left]; intro x hx hxp
        exact (hPdisj x (List.mem_filter.mp (List.mem_toFinset.mp hxp)).1).1 hx
      have h2 : Disjoint (st.DA ∪ PA) st.UA := by
        rw [Finset.disjoint_left]; intro x hx hxu
        rcases Finset.mem_union.mp hx with hxd | hxp
        · exact Finset.disjoint_left.mp hdA hxd hxu
        · exact (hPdisj x (List.mem_filter.mp (List.mem_toFinset.mp hxp)).1).2.1 hxu
      have hun : st.DA ∪ PA ∪ st.UA = A := by
        ext x
        simp only [Finset.mem_union, PA, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ((hxd | ⟨_, hxa⟩) | hxu)
          · exact hDA hxd
          · exact hxa
          · exact hUA hxu
        · intro hxa
          rcases hcovA x hxa with hxd | hxu | hxp
          · exact Or.inl (Or.inl hxd)
          · exact Or.inr hxu
          · exact Or.inl (Or.inr ⟨hxp, hxa⟩)
      have hc := Finset.card_union_of_disjoint h2
      rw [Finset.card_union_of_disjoint h1, hun, hA, hPA_card] at hc
      omega
    have hcardB : st.DB.card + st.UB.card + (st.P.filter (· ∈ B)).length = N := by
      let PB := (st.P.filter (· ∈ B)).toFinset
      have hPB_card : PB.card = (st.P.filter (· ∈ B)).length :=
        List.toFinset_card_of_nodup (hPch.1.filter _)
      have h1 : Disjoint st.DB PB := by
        rw [Finset.disjoint_left]; intro x hx hxp
        exact (hPdisj x (List.mem_filter.mp (List.mem_toFinset.mp hxp)).1).2.2.1 hx
      have h2 : Disjoint (st.DB ∪ PB) st.UB := by
        rw [Finset.disjoint_left]; intro x hx hxu
        rcases Finset.mem_union.mp hx with hxd | hxp
        · exact Finset.disjoint_left.mp hdB hxd hxu
        · exact (hPdisj x (List.mem_filter.mp (List.mem_toFinset.mp hxp)).1).2.2.2 hxu
      have hun : st.DB ∪ PB ∪ st.UB = B := by
        ext x
        simp only [Finset.mem_union, PB, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ((hxd | ⟨_, hxb⟩) | hxu)
          · exact hDB hxd
          · exact hxb
          · exact hUB hxu
        · intro hxb
          rcases hcovB x hxb with hxd | hxu | hxp
          · exact Or.inl (Or.inl hxd)
          · exact Or.inr hxu
          · exact Or.inl (Or.inr ⟨hxp, hxb⟩)
      have hc := Finset.card_union_of_disjoint h2
      rw [Finset.card_union_of_disjoint h1, hun, hB, hPB_card] at hc
      omega
    have hP_pos_or_U_pos : 0 < st.UA.card + st.UB.card + st.P.length := by omega
    cases hP_eq : st.P with
    | nil =>
      simp only [hP_eq, List.length_nil, Nat.add_zero] at hP_pos_or_U_pos hmeas
      by_cases hUA_ne : st.UA.Nonempty
      · obtain ⟨u, hu⟩ := hUA_ne
        refine ⟨⟨st.DA, st.DB, [u], st.UA.erase u, st.UB⟩,
          hDA, (Finset.erase_subset _ _).trans hUA, hDB, hUB,
          hdA.mono_right (Finset.erase_subset _ _), hdB, ?_,
          ⟨List.nodup_singleton u, by simp⟩, ?_, ?_, ?_, hDAUB, ?_, by simp, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact Finset.mem_union_left _ (hUA hu)
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          refine ⟨fun h => Finset.disjoint_left.mp hdA h hu,
            by simp,
            fun h => Finset.disjoint_left.mp hdisj (hUA hu) (hDB h),
            fun h => Finset.disjoint_left.mp hdisj (hUA hu) (hUB h)⟩
        · intro x hx
          rcases hcovA x hx with h1 | h2 | h3
          · exact Or.inl h1
          · by_cases hxu : x = u
            · exact Or.inr (Or.inr (by simp [hxu]))
            · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hxu, h2⟩))
          · simp [hP_eq] at h3
        · intro y hy
          rcases hcovB y hy with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · simp [hP_eq] at h3
        · intro y hy x hx
          exact hDBUA y hy x (Finset.mem_of_mem_erase hx)
        · have hc : (st.UA.erase u).card = st.UA.card - 1 := Finset.card_erase_of_mem hu
          have hpos : 1 ≤ st.UA.card := Finset.card_pos.mpr ⟨u, hu⟩
          simp only [List.length_singleton]; omega
      · have hUB_ne : st.UB.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro h
          have : st.UA = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUA_ne
          simp [this, h] at hP_pos_or_U_pos
        obtain ⟨u, hu⟩ := hUB_ne
        refine ⟨⟨st.DA, st.DB, [u], st.UA, st.UB.erase u⟩,
          hDA, hUA, hDB, (Finset.erase_subset _ _).trans hUB,
          hdA, hdB.mono_right (Finset.erase_subset _ _), ?_,
          ⟨List.nodup_singleton u, by simp⟩, ?_, ?_, ?_, ?_, hDBUA, by simp, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact Finset.mem_union_right _ (hUB hu)
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          refine ⟨fun h => Finset.disjoint_left.mp hdisj (hDA h) (hUB hu),
            fun h => Finset.disjoint_left.mp hdisj (hUA h) (hUB hu),
            fun h => Finset.disjoint_left.mp hdB h hu,
            by simp⟩
        · intro x hx
          rcases hcovA x hx with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · simp [hP_eq] at h3
        · intro y hy
          rcases hcovB y hy with h1 | h2 | h3
          · exact Or.inl h1
          · by_cases hyu : y = u
            · exact Or.inr (Or.inr (by simp [hyu]))
            · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hyu, h2⟩))
          · simp [hP_eq] at h3
        · intro x hx y hy
          exact hDAUB x hx y (Finset.mem_of_mem_erase hy)
        · have hc : (st.UB.erase u).card = st.UB.card - 1 := Finset.card_erase_of_mem hu
          have hpos : 1 ≤ st.UB.card := Finset.card_pos.mpr ⟨u, hu⟩
          simp only [List.length_singleton]; omega
    | cons v vs =>
      have hv_mem : v ∈ st.P := by simp [hP_eq]
      have hv_union : v ∈ A ∪ B := hPsub v hv_mem
      have hv_nd : v ∉ vs := (List.nodup_cons.mp (hP_eq ▸ hPch.1)).1
      have hvs_nd : vs.Nodup := (List.nodup_cons.mp (hP_eq ▸ hPch.1)).2
      have hvs_ch : vs.IsChain (fun u w => u ≠ w ∧ χ s(u, w) = !γ) := (hP_eq ▸ hPch.2).tail
      have hvs_alt : vs.IsChain (fun u w => (u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A)) :=
        (hP_eq ▸ hPalt).tail
      by_cases hvA : v ∈ A
      · by_cases hex : ∃ b ∈ st.UB, χ s(v, b) = !γ
        · obtain ⟨b, hb_mem, hvb⟩ := hex
          have hv_not_B : v ∉ B := Finset.disjoint_left.mp hdisj hvA
          have hbv_ne : b ≠ v := fun heq => hv_not_B (heq ▸ hUB hb_mem)
          have hb_not_P : b ∉ st.P := fun hp => (hPdisj b hp).2.2.2 hb_mem
          refine ⟨⟨st.DA, st.DB, b :: v :: vs, st.UA, st.UB.erase b⟩,
            hDA, hUA, hDB, (Finset.erase_subset _ _).trans hUB,
            hdA, hdB.mono_right (Finset.erase_subset _ _), ?_, ?_, ?_, ?_, ?_, ?_, hDBUA, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Finset.mem_union_right _ (hUB hb_mem)
            · exact hPsub x (hP_eq.symm ▸ hx')
          · refine ⟨List.nodup_cons.mpr ⟨by rwa [← hP_eq], hP_eq ▸ hPch.1⟩, ?_⟩
            rw [List.isChain_cons_cons]
            exact ⟨⟨hbv_ne, by dsimp only; rw [Sym2.eq_swap]; exact hvb⟩, hP_eq ▸ hPch.2⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨fun h => Finset.disjoint_left.mp hdisj (hDA h) (hUB hb_mem),
                fun h => Finset.disjoint_left.mp hdisj (hUA h) (hUB hb_mem),
                fun h => Finset.disjoint_left.mp hdB h hb_mem,
                by simp⟩
            · have hp := hPdisj x (hP_eq.symm ▸ hx')
              exact ⟨hp.1, hp.2.1, hp.2.2.1, fun h => hp.2.2.2 (Finset.mem_of_mem_erase h)⟩
          · intro x hx
            rcases hcovA x hx with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem b (hP_eq ▸ h3)))
          · intro y hy
            rcases hcovB y hy with h1 | h2 | h3
            · exact Or.inl h1
            · by_cases hyb : y = b
              · exact Or.inr (Or.inr (by simp [hyb]))
              · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hyb, h2⟩))
            · exact Or.inr (Or.inr (List.mem_cons_of_mem b (hP_eq ▸ h3)))
          · intro x hx y hy
            exact hDAUB x hx y (Finset.mem_of_mem_erase hy)
          · rw [List.isChain_cons_cons]
            exact ⟨Or.inr ⟨hUB hb_mem, hvA⟩, hP_eq ▸ hPalt⟩
          · have hc : (st.UB.erase b).card = st.UB.card - 1 := Finset.card_erase_of_mem hb_mem
            have hpos : 1 ≤ st.UB.card := Finset.card_pos.mpr ⟨b, hb_mem⟩
            simp only [hP_eq, List.length_cons] at hmeas ⊢; omega
        · -- no (!γ) edge from v to UB: pop v into DA
          have hall : ∀ b ∈ st.UB, χ s(v, b) = γ := by
            intro b hb
            cases h : χ s(v, b)
            · cases γ <;> simp_all
            · cases γ <;> simp_all
          refine ⟨⟨insert v st.DA, st.DB, vs, st.UA, st.UB⟩,
            Finset.insert_subset hvA hDA, hUA, hDB, hUB,
            ?_, hdB, ?_, ⟨hvs_nd, hvs_ch⟩, ?_, ?_, ?_, ?_, hDBUA, hvs_alt, ?_⟩
          · rw [Finset.disjoint_insert_left]
            exact ⟨(hPdisj v hv_mem).2.1, hdA⟩
          · intro x hx; exact hPsub x (hP_eq.symm ▸ List.mem_cons_of_mem v hx)
          · intro x hx
            have hxp := hPdisj x (hP_eq.symm ▸ List.mem_cons_of_mem v hx)
            have hxv : x ≠ v := fun heq => hv_nd (heq ▸ hx)
            exact ⟨by simp [hxv, hxp.1], hxp.2.1, hxp.2.2.1, hxp.2.2.2⟩
          · intro x hx
            rcases hcovA x hx with h1 | h2 | h3
            · exact Or.inl (Finset.mem_insert_of_mem h1)
            · exact Or.inr (Or.inl h2)
            · rw [hP_eq] at h3
              rcases List.mem_cons.mp h3 with rfl | h3'
              · exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr (Or.inr h3')
          · intro y hy
            rcases hcovB y hy with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · rw [hP_eq] at h3
              rcases List.mem_cons.mp h3 with rfl | h3'
              · exact absurd hy (Finset.disjoint_left.mp hdisj hvA)
              · exact Or.inr (Or.inr h3')
          · intro x hx y hy
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hall y hy
            · exact hDAUB x hx' y hy
          · simp only [hP_eq, List.length_cons] at hmeas ⊢; omega
      · have hvB : v ∈ B := (Finset.mem_union.mp hv_union).resolve_left hvA
        by_cases hex : ∃ a ∈ st.UA, χ s(a, v) = !γ
        · obtain ⟨a, ha_mem, hav⟩ := hex
          have hav_ne : a ≠ v := fun heq => hvA (heq ▸ hUA ha_mem)
          have ha_not_P : a ∉ st.P := fun hp => (hPdisj a hp).2.1 ha_mem
          refine ⟨⟨st.DA, st.DB, a :: v :: vs, st.UA.erase a, st.UB⟩,
            hDA, (Finset.erase_subset _ _).trans hUA, hDB, hUB,
            hdA.mono_right (Finset.erase_subset _ _), hdB, ?_, ?_, ?_, ?_, ?_, hDAUB, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Finset.mem_union_left _ (hUA ha_mem)
            · exact hPsub x (hP_eq.symm ▸ hx')
          · refine ⟨List.nodup_cons.mpr ⟨by rwa [← hP_eq], hP_eq ▸ hPch.1⟩, ?_⟩
            rw [List.isChain_cons_cons]
            exact ⟨⟨hav_ne, hav⟩, hP_eq ▸ hPch.2⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨fun h => Finset.disjoint_left.mp hdA h ha_mem,
                by simp,
                fun h => Finset.disjoint_left.mp hdisj (hUA ha_mem) (hDB h),
                fun h => Finset.disjoint_left.mp hdisj (hUA ha_mem) (hUB h)⟩
            · have hp := hPdisj x (hP_eq.symm ▸ hx')
              exact ⟨hp.1, fun h => hp.2.1 (Finset.mem_of_mem_erase h), hp.2.2.1, hp.2.2.2⟩
          · intro x hx
            rcases hcovA x hx with h1 | h2 | h3
            · exact Or.inl h1
            · by_cases hxa : x = a
              · exact Or.inr (Or.inr (by simp [hxa]))
              · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hxa, h2⟩))
            · exact Or.inr (Or.inr (List.mem_cons_of_mem a (hP_eq ▸ h3)))
          · intro y hy
            rcases hcovB y hy with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem a (hP_eq ▸ h3)))
          · intro y hy x hx
            exact hDBUA y hy x (Finset.mem_of_mem_erase hx)
          · rw [List.isChain_cons_cons]
            exact ⟨Or.inl ⟨hUA ha_mem, hvB⟩, hP_eq ▸ hPalt⟩
          · have hc : (st.UA.erase a).card = st.UA.card - 1 := Finset.card_erase_of_mem ha_mem
            have hpos : 1 ≤ st.UA.card := Finset.card_pos.mpr ⟨a, ha_mem⟩
            simp only [hP_eq, List.length_cons] at hmeas ⊢; omega
        · -- no (!γ) edge from UA to v: pop v into DB
          have hall : ∀ a ∈ st.UA, χ s(a, v) = γ := by
            intro a ha
            cases h : χ s(a, v)
            · cases γ <;> simp_all
            · cases γ <;> simp_all
          refine ⟨⟨st.DA, insert v st.DB, vs, st.UA, st.UB⟩,
            hDA, hUA, Finset.insert_subset hvB hDB, hUB,
            hdA, ?_, ?_, ⟨hvs_nd, hvs_ch⟩, ?_, ?_, ?_, hDAUB, ?_, hvs_alt, ?_⟩
          · rw [Finset.disjoint_insert_left]
            exact ⟨(hPdisj v hv_mem).2.2.2, hdB⟩
          · intro x hx; exact hPsub x (hP_eq.symm ▸ List.mem_cons_of_mem v hx)
          · intro x hx
            have hxp := hPdisj x (hP_eq.symm ▸ List.mem_cons_of_mem v hx)
            have hxv : x ≠ v := fun heq => hv_nd (heq ▸ hx)
            exact ⟨hxp.1, hxp.2.1, by simp [hxv, hxp.2.2.1], hxp.2.2.2⟩
          · intro x hx
            rcases hcovA x hx with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · rw [hP_eq] at h3
              rcases List.mem_cons.mp h3 with rfl | h3'
              · exact absurd hx hvA
              · exact Or.inr (Or.inr h3')
          · intro y hy
            rcases hcovB y hy with h1 | h2 | h3
            · exact Or.inl (Finset.mem_insert_of_mem h1)
            · exact Or.inr (Or.inl h2)
            · rw [hP_eq] at h3
              rcases List.mem_cons.mp h3 with rfl | h3'
              · exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr (Or.inr h3')
          · intro y hy x hx
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hall x hx
            · exact hDBUA y hy' x hx
          · simp only [hP_eq, List.length_cons] at hmeas ⊢; omega

lemma alt_chain_card_diff {V : Type*} [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) :
    ∀ (p : List V), (∀ x ∈ p, x ∈ A ∪ B) →
      p.IsChain (fun u v => (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      (p.filter (· ∈ A)).length ≤ (p.filter (· ∈ B)).length + 1 ∧
      (p.filter (· ∈ B)).length ≤ (p.filter (· ∈ A)).length + 1
  | [], _, _ => by simp
  | [x], hsub, _ => by
    by_cases hx : x ∈ A
    · have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hx
      simp [hx, hxB]
    · have hxB : x ∈ B := (Finset.mem_union.mp (hsub x (by simp))).resolve_left hx
      simp [hx, hxB]
  | x :: y :: rest, hsub, hch => by
    rw [List.isChain_cons_cons] at hch
    have hsub' : ∀ z ∈ y :: rest, z ∈ A ∪ B := fun z hz => hsub z (List.mem_cons_of_mem x hz)
    have hsub'' : ∀ z ∈ rest, z ∈ A ∪ B := fun z hz => hsub z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))
    have hch_rest : rest.IsChain (fun u v => (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := hch.2.tail
    have ih := alt_chain_card_diff hdisj rest hsub'' hch_rest
    rcases hch.1 with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
      have hyA : y ∉ A := Finset.disjoint_right.mp hdisj hyB
      simp [hxA, hxB, hyA, hyB]
      omega
    · have hxA : x ∉ A := Finset.disjoint_right.mp hdisj hxB
      have hyB : y ∉ B := Finset.disjoint_left.mp hdisj hyA
      simp [hxA, hxB, hyA, hyB]
      omega

/-- Self-contained bipartite path Ramsey theorem (replaces Gyárfás–Lehel 1973 Lemma 2.1):
In any 2-edge-coloring of `K_{N, N}` (`A ∪ B`) and any `a < N`, either there is a
`(!γ)`-path of length `≥ 2a + 1` vertices or a `γ`-path of length `≥ 2(N - a)` vertices. -/
private lemma isChain_and {α : Type*} {r s : α → α → Prop} :
    ∀ {l : List α}, l.IsChain r → l.IsChain s → l.IsChain (fun a b => r a b ∧ s a b)
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: rest, hr, hs => by
    rw [List.isChain_cons_cons] at hr hs ⊢
    exact ⟨⟨hr.1, hs.1⟩, isChain_and hr.2 hs.2⟩

theorem bip_ramsey_even {V : Type*} [DecidableEq V]
    (χ : EdgeColoring V) (γ : Bool) (A B : Finset V) (hdisj : Disjoint A B)
    (N a : ℕ) (hA : A.card = N) (hB : B.card = N) (ha : a < N) :
    (∃ R : List V, IsMonoPath χ (!γ) R ∧ (∀ v ∈ R, v ∈ A ∪ B) ∧
      R.IsChain (fun u v => (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
      2 * a + 1 ≤ R.length) ∨
    (∃ Q : List V, IsMonoPath χ γ Q ∧ (∀ v ∈ Q, v ∈ A ∪ B) ∧ 2 * (N - a) ≤ Q.length) := by
  let alt : V → V → Prop := fun u v => (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)
  let bipNg : V → V → Prop := fun u v => alt u v ∧ χ s(u, v) = !γ
  have hsym_bipNg : ∀ u v : V, bipNg u v → bipNg v u := fun u v h =>
    ⟨h.1.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h2 => Or.inl ⟨h2.2, h2.1⟩),
     by rw [Sym2.eq_swap]; exact h.2⟩
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    left
    refine ⟨[u], isMonoPath_singleton χ (!γ) u, ?_, List.isChain_singleton u, by simp⟩
    intro v hv; simp only [List.mem_singleton] at hv; subst hv
    exact Finset.mem_union_left _ hu
  · by_contra hno
    push Not at hno
    rcases hno with ⟨hnoR, hnoQ⟩
    have hR_le : ∀ R : List V, IsAdjPath bipNg R → (∀ v ∈ R, v ∈ A ∪ B) → R.length ≤ 2 * a := by
      intro R hR hsub
      have hRm : IsMonoPath χ (!γ) R :=
        ⟨hR.1, hR.2.1, hR.2.2.imp fun _ _ h => ⟨h.1, h.2.2⟩⟩
      have hRalt : R.IsChain alt := hR.2.2.imp fun _ _ h => h.2.1
      have := hnoR R hRm hsub hRalt; omega
    have hQ_le : ∀ Q : List V, IsMonoPath χ γ Q → (∀ v ∈ Q, v ∈ A ∪ B) → Q.length ≤ 2 * (N - a) - 1 := by
      intro Q hQ hsub; have := hnoQ Q hQ hsub; omega
    obtain ⟨st, hDA, hUA, hDB, hUB, hdA, hdB, hPsub, hPch, hPdisj,
      hcovA, hcovB, hDAUB, hDBUA, hPalt, hmeas⟩ :=
      bip_ramsey_even_aux χ γ A B hdisj N hA hB (2 * N) (by omega)
    have hPA_PB_sum : (st.P.filter (· ∈ A)).length + (st.P.filter (· ∈ B)).length = st.P.length := by
      have : ∀ (l : List V), (∀ x ∈ l, x ∈ A ∪ B) →
          (l.filter (· ∈ A)).length + (l.filter (· ∈ B)).length = l.length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          intro hsub
          have ih' := ih (fun z hz => hsub z (List.mem_cons_of_mem x hz))
          by_cases hxA : x ∈ A
          · have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
            simp [hxA, hxB]; omega
          · have hxB : x ∈ B := (Finset.mem_union.mp (hsub x (by simp))).resolve_left hxA
            simp [hxA, hxB]; omega
      exact this st.P hPsub
    have hcardA : st.DA.card + st.UA.card + (st.P.filter (· ∈ A)).length = N := by
      let PA := (st.P.filter (· ∈ A)).toFinset
      have hPA_card : PA.card = (st.P.filter (· ∈ A)).length :=
        List.toFinset_card_of_nodup (hPch.1.filter _)
      have h1 : Disjoint st.DA PA := by
        rw [Finset.disjoint_left]; intro x hx hxp
        exact (hPdisj x (List.mem_filter.mp (List.mem_toFinset.mp hxp)).1).1 hx
      have h2 : Disjoint (st.DA ∪ PA) st.UA := by
        rw [Finset.disjoint_left]; intro x hx hxu
        rcases Finset.mem_union.mp hx with hxd | hxp
        · exact Finset.disjoint_left.mp hdA hxd hxu
        · exact (hPdisj x (List.mem_filter.mp (List.mem_toFinset.mp hxp)).1).2.1 hxu
      have hun : st.DA ∪ PA ∪ st.UA = A := by
        ext x
        simp only [Finset.mem_union, PA, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ((hxd | ⟨_, hxa⟩) | hxu)
          · exact hDA hxd
          · exact hxa
          · exact hUA hxu
        · intro hxa
          rcases hcovA x hxa with hxd | hxu | hxp
          · exact Or.inl (Or.inl hxd)
          · exact Or.inr hxu
          · exact Or.inl (Or.inr ⟨hxp, hxa⟩)
      have hc := Finset.card_union_of_disjoint h2
      rw [Finset.card_union_of_disjoint h1, hun, hA, hPA_card] at hc
      omega
    have hcardB : st.DB.card + st.UB.card + (st.P.filter (· ∈ B)).length = N := by
      let PB := (st.P.filter (· ∈ B)).toFinset
      have hPB_card : PB.card = (st.P.filter (· ∈ B)).length :=
        List.toFinset_card_of_nodup (hPch.1.filter _)
      have h1 : Disjoint st.DB PB := by
        rw [Finset.disjoint_left]; intro x hx hxp
        exact (hPdisj x (List.mem_filter.mp (List.mem_toFinset.mp hxp)).1).2.2.1 hx
      have h2 : Disjoint (st.DB ∪ PB) st.UB := by
        rw [Finset.disjoint_left]; intro x hx hxu
        rcases Finset.mem_union.mp hx with hxd | hxp
        · exact Finset.disjoint_left.mp hdB hxd hxu
        · exact (hPdisj x (List.mem_filter.mp (List.mem_toFinset.mp hxp)).1).2.2.2 hxu
      have hun : st.DB ∪ PB ∪ st.UB = B := by
        ext x
        simp only [Finset.mem_union, PB, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ((hxd | ⟨_, hxb⟩) | hxu)
          · exact hDB hxd
          · exact hxb
          · exact hUB hxu
        · intro hxb
          rcases hcovB x hxb with hxd | hxu | hxp
          · exact Or.inl (Or.inl hxd)
          · exact Or.inr hxu
          · exact Or.inl (Or.inr ⟨hxp, hxb⟩)
      have hc := Finset.card_union_of_disjoint h2
      rw [Finset.card_union_of_disjoint h1, hun, hB, hPB_card] at hc
      omega
    have hdiff := alt_chain_card_diff hdisj st.P hPsub hPalt
    -- From hmeas, hPA_PB_sum, hcardA, hcardB, hdiff:
    -- Let x = |DA|, y = |DB|, t = |P ∩ A| = |P ∩ B|?
    -- Actually wait: if |P ∩ A| = |P ∩ B| + 1, then |DA| + |UA| = N - t - 1 and |DB| + |UB| = N - t,
    -- while 2(|UA| + |UB|) + 2t + 1 = 2N, IMPOSSIBLE mod 2!
    set x := st.DA.card
    set y := st.DB.card
    set t := (st.P.filter (· ∈ A)).length
    have hPB_eq : (st.P.filter (· ∈ B)).length = t := by omega
    have hPlen : st.P.length = 2 * t := by omega
    have hUB_eq : st.UB.card = x := by omega
    have hUA_eq : st.UA.card = y := by omega
    have hxyt : x + y + t = N := by omega
    have ht_le_a : t ≤ a := by
      by_cases ht0 : t = 0
      · omega
      · have hPne : st.P ≠ [] := by intro h; simp [h] at hPlen; omega
        have hPbip : IsAdjPath bipNg st.P := ⟨hPne, hPch.1, (isChain_and hPalt hPch.2).imp fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩⟩
        have := hR_le st.P hPbip hPsub
        omega
    have hsym_g : ∀ u v : V, χ s(u, v) = γ → χ s(v, u) = γ := fun u v h => by rwa [Sym2.eq_swap]
    have hd_DAUB : Disjoint st.DA st.UB := hdisj.mono hDA hUB
    have hd_DBUA : Disjoint st.DB st.UA := hdisj.symm.mono hDB hUA
    have hxy_pos : 1 ≤ x ∧ 1 ≤ y := by
      by_cases hx0 : x = 0
      · have hy_pos : 1 ≤ y := by omega
        obtain ⟨Q, hQ, hQlen, hQmem⟩ := complete_bip_path_eq hsym_g hd_DBUA
          (fun d hd u hu => by rw [Sym2.eq_swap]; exact hDBUA d hd u hu)
          (by omega : st.DB.card = st.UA.card) hy_pos
        have hQsub : ∀ v ∈ Q, v ∈ A ∪ B := fun v hv => by
          rcases Finset.mem_union.mp ((hQmem v).mp hv) with h1 | h2
          · exact Finset.mem_union_right _ (hDB h1)
          · exact Finset.mem_union_left _ (hUA h2)
        have := hQ_le Q hQ hQsub
        omega
      · by_cases hy0 : y = 0
        · have hx_pos : 1 ≤ x := by omega
          obtain ⟨Q, hQ, hQlen, hQmem⟩ := complete_bip_path_eq hsym_g hd_DAUB
            hDAUB (by omega : st.DA.card = st.UB.card) hx_pos
          have hQsub : ∀ v ∈ Q, v ∈ A ∪ B := fun v hv => by
            rcases Finset.mem_union.mp ((hQmem v).mp hv) with h1 | h2
            · exact Finset.mem_union_left _ (hDA h1)
            · exact Finset.mem_union_right _ (hUB h2)
          have := hQ_le Q hQ hQsub
          omega
        · omega
    -- Check for any γ-edge in DA × DB or UA × UB
    by_cases hbridge_D : ∃ da ∈ st.DA, ∃ db ∈ st.DB, χ s(da, db) = γ
    · obtain ⟨da, hda, db, hdb, hcol⟩ := hbridge_D
      obtain ⟨Q1, hQ1, hQ1len, hQ1mem, hQ1ne, hQ1last⟩ :=
        complete_bip_path_eq_end hsym_g hd_DAUB.symm
          (fun u hu d hd => by rw [Sym2.eq_swap]; exact hDAUB d hd u hu)
          (by omega : st.UB.card = st.DA.card) da hda
      obtain ⟨Q2, hQ2, hQ2len, hQ2mem, hQ2ne, hQ2hd⟩ :=
        complete_bip_path_eq_start hsym_g hd_DBUA
          (fun d hd u hu => by rw [Sym2.eq_swap]; exact hDBUA d hd u hu)
          (by omega : st.DB.card = st.UA.card) db hdb
      have hdisjQ : Q1.Disjoint Q2 := by
        intro v hv1 hv2
        have h1 := (hQ1mem v).mp hv1
        have h2 := (hQ2mem v).mp hv2
        rcases Finset.mem_union.mp h1 with h1u | h1d
        · rcases Finset.mem_union.mp h2 with h2d | h2u
          · exact Finset.disjoint_left.mp hdB h2d h1u
          · exact Finset.disjoint_left.mp hdisj (hUA h2u) (hUB h1u)
        · rcases Finset.mem_union.mp h2 with h2d | h2u
          · exact Finset.disjoint_left.mp hdisj (hDA h1d) (hDB h2d)
          · exact Finset.disjoint_left.mp hdA h1d h2u
      have hQ := isAdjPath_append hQ1 hQ2 hdisjQ (by rw [hQ1last, hQ2hd]; exact hcol)
      have hQsub : ∀ v ∈ Q1 ++ Q2, v ∈ A ∪ B := fun v hv => by
        rcases List.mem_append.mp hv with hv1 | hv2
        · rcases Finset.mem_union.mp ((hQ1mem v).mp hv1) with h1 | h2
          · exact Finset.mem_union_right _ (hUB h1)
          · exact Finset.mem_union_left _ (hDA h2)
        · rcases Finset.mem_union.mp ((hQ2mem v).mp hv2) with h1 | h2
          · exact Finset.mem_union_right _ (hDB h1)
          · exact Finset.mem_union_left _ (hUA h2)
      have hbound := hQ_le (Q1 ++ Q2) hQ hQsub
      simp only [List.length_append, hQ1len, hQ2len, hUB_eq] at hbound
      omega
    · by_cases hbridge_U : ∃ ua ∈ st.UA, ∃ ub ∈ st.UB, χ s(ua, ub) = γ
      · obtain ⟨ua, hua, ub, hub, hcol⟩ := hbridge_U
        obtain ⟨Q1, hQ1, hQ1len, hQ1mem, hQ1ne, hQ1last⟩ :=
          complete_bip_path_eq_end hsym_g hd_DAUB
            hDAUB (by omega : st.DA.card = st.UB.card) ub hub
        obtain ⟨Q2, hQ2, hQ2len, hQ2mem, hQ2ne, hQ2hd⟩ :=
          complete_bip_path_eq_start hsym_g hd_DBUA.symm
            (fun u hu d hd => hDBUA d hd u hu) (by omega : st.UA.card = st.DB.card) ua hua
        have hdisjQ : Q1.Disjoint Q2 := by
          intro v hv1 hv2
          have h1 := (hQ1mem v).mp hv1
          have h2 := (hQ2mem v).mp hv2
          rcases Finset.mem_union.mp h1 with h1d | h1u
          · rcases Finset.mem_union.mp h2 with h2u | h2d
            · exact Finset.disjoint_left.mp hdA h1d h2u
            · exact Finset.disjoint_left.mp hdisj (hDA h1d) (hDB h2d)
          · rcases Finset.mem_union.mp h2 with h2u | h2d
            · exact Finset.disjoint_left.mp hdisj (hUA h2u) (hUB h1u)
            · exact Finset.disjoint_left.mp hdB h2d h1u
        have hQ := isAdjPath_append hQ1 hQ2 hdisjQ (by rw [hQ1last, hQ2hd, Sym2.eq_swap]; exact hcol)
        have hQsub : ∀ v ∈ Q1 ++ Q2, v ∈ A ∪ B := fun v hv => by
          rcases List.mem_append.mp hv with hv1 | hv2
          · rcases Finset.mem_union.mp ((hQ1mem v).mp hv1) with h1 | h2
            · exact Finset.mem_union_left _ (hDA h1)
            · exact Finset.mem_union_right _ (hUB h2)
          · rcases Finset.mem_union.mp ((hQ2mem v).mp hv2) with h1 | h2
            · exact Finset.mem_union_left _ (hUA h1)
            · exact Finset.mem_union_right _ (hDB h2)
        have hbound := hQ_le (Q1 ++ Q2) hQ hQsub
        simp only [List.length_append, hQ1len, hQ2len, hUA_eq] at hbound
        omega
      · -- Both DA × DB and UA × UB are complete (!γ)-bipartite!
        have hD_ng : ∀ da ∈ st.DA, ∀ db ∈ st.DB, bipNg da db := by
          intro da hda db hdb
          refine ⟨Or.inl ⟨hDA hda, hDB hdb⟩, ?_⟩
          have hne : χ s(da, db) ≠ γ := fun h => hbridge_D ⟨da, hda, db, hdb, h⟩
          cases h : χ s(da, db) <;> cases γ <;> simp [h] at hne ⊢
        have hU_ng : ∀ ua ∈ st.UA, ∀ ub ∈ st.UB, bipNg ua ub := by
          intro ua hua ub hub
          refine ⟨Or.inl ⟨hUA hua, hUB hub⟩, ?_⟩
          have hne : χ s(ua, ub) ≠ γ := fun h => hbridge_U ⟨ua, hua, ub, hub, h⟩
          cases h : χ s(ua, ub) <;> cases γ <;> simp [h] at hne ⊢
        have hbig_Q : ∀ (side : Bool), (if side then y else x) ≥ N - a → False := by
          intro side hbig
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbig
            obtain ⟨Q, hQ, hQlen, hQmem⟩ := complete_bip_path_eq hsym_g hd_DAUB
              hDAUB (by omega : st.DA.card = st.UB.card) hxy_pos.1
            have hQsub : ∀ v ∈ Q, v ∈ A ∪ B := fun v hv => by
              rcases Finset.mem_union.mp ((hQmem v).mp hv) with h1 | h2
              · exact Finset.mem_union_left _ (hDA h1)
              · exact Finset.mem_union_right _ (hUB h2)
            have := hQ_le Q hQ hQsub
            omega
          · simp only [↓reduceIte] at hbig
            obtain ⟨Q, hQ, hQlen, hQmem⟩ := complete_bip_path_eq hsym_g hd_DBUA
              (fun d hd u hu => by rw [Sym2.eq_swap]; exact hDBUA d hd u hu)
              (by omega : st.DB.card = st.UA.card) hxy_pos.2
            have hQsub : ∀ v ∈ Q, v ∈ A ∪ B := fun v hv => by
              rcases Finset.mem_union.mp ((hQmem v).mp hv) with h1 | h2
              · exact Finset.mem_union_right _ (hDB h1)
              · exact Finset.mem_union_left _ (hUA h2)
            have := hQ_le Q hQ hQsub
            omega
        by_cases ht0 : t = 0
        · -- No P: DA × DB gives (!γ)-path of length min (2y+1) (2x)
          obtain ⟨da, hda⟩ := Finset.card_pos.mp (by omega : 0 < st.DA.card)
          obtain ⟨R, hR, hRlen, hRmem, _, _⟩ :=
            complete_bip_path_from_X hsym_bipNg (hdisj.mono hDA hDB) hD_ng da hda
          have hRsub : ∀ v ∈ R, v ∈ A ∪ B := fun v hv => by
            rcases Finset.mem_union.mp (hRmem v hv) with h1 | h2
            · exact Finset.mem_union_left _ (hDA h1)
            · exact Finset.mem_union_right _ (hDB h2)
          have hRb := hR_le R hR hRsub
          by_cases hxy : x ≤ y
          · exact hbig_Q true (show (if true then y else x) ≥ N - a by simp only [↓reduceIte]; omega)
          · exact hbig_Q false (show (if false then y else x) ≥ N - a by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        · -- t ≥ 1: P has 2t ≥ 2 alternating vertices, so one endpoint lies in A!
          have hPne : st.P ≠ [] := by intro h; simp [h] at hPlen; omega
          have hPbip : IsAdjPath bipNg st.P := ⟨hPne, hPch.1, (isChain_and hPalt hPch.2).imp fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩⟩
          have hex_endA : ∃ P' : List V, IsAdjPath bipNg P' ∧
              P'.length = 2 * t ∧ (∀ v ∈ P', v ∈ st.P) ∧
              ∃ hne' : P' ≠ [], P'.getLast hne' ∈ A := by
            have hlast := List.getLast_mem hPne
            by_cases hlastA : st.P.getLast hPne ∈ A
            · exact ⟨st.P, hPbip, hPlen, fun _ h => h, hPne, hlastA⟩
            · -- head must be in A since P has even length 2t ≥ 2 and alternates!
              have hhdA : st.P.head hPne ∈ A := by
                have hev_hd_last : ∀ (k : ℕ) (l : List V) (hne : l ≠ []), l.length = k →
                    l.IsChain (fun u v => (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
                    Even l.length →
                    (l.head hne ∈ A ↔ l.getLast hne ∈ B) := by
                  intro k
                  induction k using Nat.strong_induction_on with
                  | h k ih =>
                    intro l hne hlk hch hev
                    match l with
                    | [] => exact absurd rfl hne
                    | [_] => simp at hev
                    | [u, w] =>
                      rw [List.isChain_cons_cons] at hch
                      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _),
                        List.getLast_singleton]
                      rcases hch.1 with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
                      · exact ⟨fun _ => hwB, fun _ => huA⟩
                      · exact ⟨fun h => absurd h (Finset.disjoint_right.mp hdisj huB),
                          fun h => absurd h (Finset.disjoint_left.mp hdisj hwA)⟩
                    | u :: w :: z :: zs =>
                      rw [List.isChain_cons_cons] at hch
                      have hch2 := List.isChain_cons_cons.mp hch.2
                      have hev2 : Even (z :: zs).length := by
                        rcases hev with ⟨m, hm⟩
                        exact ⟨m - 1, by simp only [List.length_cons] at hm ⊢; omega⟩
                      have ih2 := ih (z :: zs).length (by simp [← hlk]) (z :: zs) (List.cons_ne_nil z zs) rfl hch2.2 hev2
                      have hu_z : u ∈ A ↔ z ∈ A := by
                        rcases hch.1 with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
                        · rcases hch2.1 with ⟨hwA', _⟩ | ⟨_, hzA⟩
                          · exact absurd hwA' (Finset.disjoint_right.mp hdisj hwB)
                          · exact ⟨fun _ => hzA, fun _ => huA⟩
                        · rcases hch2.1 with ⟨_, hzB⟩ | ⟨hwB', _⟩
                          · exact ⟨fun h => absurd h (Finset.disjoint_right.mp hdisj huB),
                              fun h => absurd h (Finset.disjoint_right.mp hdisj hzB)⟩
                          · exact absurd hwB' (Finset.disjoint_left.mp hdisj hwA)
                      have hlast_eq : (u :: w :: z :: zs).getLast (List.cons_ne_nil _ _) =
                          (z :: zs).getLast (List.cons_ne_nil _ _) := by
                        rw [List.getLast_cons (List.cons_ne_nil _ _),
                          List.getLast_cons (List.cons_ne_nil _ _)]
                      simpa [hlast_eq] using hu_z.trans ih2
                have hlastB : st.P.getLast hPne ∈ B :=
                  (Finset.mem_union.mp (hPsub _ hlast)).resolve_left hlastA
                exact (hev_hd_last st.P.length st.P hPne rfl hPalt ⟨t, by omega⟩).mpr hlastB
              refine ⟨st.P.reverse, isAdjPath_reverse hsym_bipNg hPbip,
                by simpa using hPlen, fun _ h => by simpa using h, by simpa using hPne, ?_⟩
              simpa [List.getLast_reverse] using hhdA
          obtain ⟨P', hP', hP'len, hP'sub, hP'ne, heA⟩ := hex_endA
          set e := P'.getLast hP'ne
          have he_disj : e ∉ st.DA ∧ e ∉ st.UA ∧ e ∉ st.DB ∧ e ∉ st.UB :=
            hPdisj e (hP'sub e (List.getLast_mem hP'ne))
          by_cases he_bD : ∃ db ∈ st.DB, χ s(e, db) = γ
          · by_cases he_bU : ∃ ub ∈ st.UB, χ s(e, ub) = γ
            · -- Join DA×UB (ending at ub) + [e] + DB×UA (starting at db)!
              obtain ⟨db, hdb, hcolD⟩ := he_bD
              obtain ⟨ub, hub, hcolU⟩ := he_bU
              obtain ⟨Q1, hQ1, hQ1len, hQ1mem, _, hQ1last⟩ :=
                complete_bip_path_eq_end hsym_g hd_DAUB hDAUB
                  (by omega : st.DA.card = st.UB.card) ub hub
              obtain ⟨Q2, hQ2, hQ2len, hQ2mem, _, hQ2hd⟩ :=
                complete_bip_path_eq_start hsym_g hd_DBUA
                  (fun d hd u hu => by rw [Sym2.eq_swap]; exact hDBUA d hd u hu)
                  (by omega : st.DB.card = st.UA.card) db hdb
              have hdisj1e : Q1.Disjoint [e] := by
                intro v hv1 hve
                simp only [List.mem_singleton] at hve; subst hve
                rcases Finset.mem_union.mp ((hQ1mem e).mp hv1) with h1 | h2
                · exact he_disj.1 h1
                · exact he_disj.2.2.2 h2
              have hQ1e := isAdjPath_append hQ1 (isAdjPath_singleton _ e) hdisj1e
                (by rw [hQ1last]; change χ s(ub, e) = γ; rw [Sym2.eq_swap]; exact hcolU)
              have hdisj12 : (Q1 ++ [e]).Disjoint Q2 := by
                intro v hv1 hv2
                have h2 := (hQ2mem v).mp hv2
                rcases List.mem_append.mp hv1 with hvQ1 | hve
                · have h1 := (hQ1mem v).mp hvQ1
                  rcases Finset.mem_union.mp h1 with h1d | h1u
                  · rcases Finset.mem_union.mp h2 with h2d | h2u
                    · exact Finset.disjoint_left.mp hdisj (hDA h1d) (hDB h2d)
                    · exact Finset.disjoint_left.mp hdA h1d h2u
                  · rcases Finset.mem_union.mp h2 with h2d | h2u
                    · exact Finset.disjoint_left.mp hdB h2d h1u
                    · exact Finset.disjoint_left.mp hdisj (hUA h2u) (hUB h1u)
                · simp only [List.mem_singleton] at hve; subst hve
                  rcases Finset.mem_union.mp h2 with h2d | h2u
                  · exact he_disj.2.2.1 h2d
                  · exact he_disj.2.1 h2u
              have hQ := isAdjPath_append hQ1e hQ2 hdisj12
                (by simp [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), hQ2hd]; exact hcolD)
              have hQsub : ∀ v ∈ (Q1 ++ [e]) ++ Q2, v ∈ A ∪ B := fun v hv => by
                rcases List.mem_append.mp hv with hv1 | hv2
                · rcases List.mem_append.mp hv1 with hvQ1 | hve
                  · rcases Finset.mem_union.mp ((hQ1mem v).mp hvQ1) with h1 | h2
                    · exact Finset.mem_union_left _ (hDA h1)
                    · exact Finset.mem_union_right _ (hUB h2)
                  · simp only [List.mem_singleton] at hve; subst hve
                    exact Finset.mem_union_left _ heA
                · rcases Finset.mem_union.mp ((hQ2mem v).mp hv2) with h1 | h2
                  · exact Finset.mem_union_right _ (hDB h1)
                  · exact Finset.mem_union_left _ (hUA h2)
              have hbound := hQ_le ((Q1 ++ [e]) ++ Q2) hQ hQsub
              simp only [List.length_append, List.length_singleton, hQ1len, hQ2len] at hbound
              omega
            · -- e has all (!γ) edges to UB!
              have hallU : ∀ ub ∈ st.UB, bipNg e ub := by
                intro ub hub
                refine ⟨Or.inl ⟨heA, hUB hub⟩, ?_⟩
                have hne : χ s(e, ub) ≠ γ := fun h => he_bU ⟨ub, hub, h⟩
                cases h : χ s(e, ub) <;> cases γ <;> simp [h] at hne ⊢
              obtain ⟨ub, hub⟩ := Finset.card_pos.mp (by omega : 0 < st.UB.card)
              obtain ⟨R2, hR2, hR2len, hR2mem, _, hR2hd⟩ :=
                complete_bip_path_from_X hsym_bipNg (hdisj.symm.mono hUB hUA)
                  (fun u hu a ha => hsym_bipNg a u (hU_ng a ha u hu)) ub hub
              have hdisjPR : P'.Disjoint R2 := by
                intro v hv1 hv2
                have hp := hPdisj v (hP'sub v hv1)
                rcases Finset.mem_union.mp (hR2mem v hv2) with h1 | h2
                · exact hp.2.2.2 h1
                · exact hp.2.1 h2
              have hR := isAdjPath_append hP' hR2 hdisjPR (by rw [hR2hd]; exact hallU ub hub)
              have hRsub : ∀ v ∈ P' ++ R2, v ∈ A ∪ B := fun v hv => by
                rcases List.mem_append.mp hv with hv1 | hv2
                · exact hPsub v (hP'sub v hv1)
                · rcases Finset.mem_union.mp (hR2mem v hv2) with h1 | h2
                  · exact Finset.mem_union_right _ (hUB h1)
                  · exact Finset.mem_union_left _ (hUA h2)
              have hRb := hR_le (P' ++ R2) hR hRsub
              simp only [List.length_append, hP'len, hR2len, hUA_eq, hUB_eq] at hRb
              by_cases hxy : x ≤ y
              · exact hbig_Q true (show (if true then y else x) ≥ N - a by simp only [↓reduceIte]; omega)
              · exact hbig_Q false (show (if false then y else x) ≥ N - a by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          · -- e has all (!γ) edges to DB!
            have hallD : ∀ db ∈ st.DB, bipNg e db := by
              intro db hdb
              refine ⟨Or.inl ⟨heA, hDB hdb⟩, ?_⟩
              have hne : χ s(e, db) ≠ γ := fun h => he_bD ⟨db, hdb, h⟩
              cases h : χ s(e, db) <;> cases γ <;> simp [h] at hne ⊢
            obtain ⟨db, hdb⟩ := Finset.card_pos.mp (by omega : 0 < st.DB.card)
            obtain ⟨R2, hR2, hR2len, hR2mem, _, hR2hd⟩ :=
              complete_bip_path_from_X hsym_bipNg (hdisj.symm.mono hDB hDA)
                (fun d hd a ha => hsym_bipNg a d (hD_ng a ha d hd)) db hdb
            have hdisjPR : P'.Disjoint R2 := by
              intro v hv1 hv2
              have hp := hPdisj v (hP'sub v hv1)
              rcases Finset.mem_union.mp (hR2mem v hv2) with h1 | h2
              · exact hp.2.2.1 h1
              · exact hp.1 h2
            have hR := isAdjPath_append hP' hR2 hdisjPR (by rw [hR2hd]; exact hallD db hdb)
            have hRsub : ∀ v ∈ P' ++ R2, v ∈ A ∪ B := fun v hv => by
              rcases List.mem_append.mp hv with hv1 | hv2
              · exact hPsub v (hP'sub v hv1)
              · rcases Finset.mem_union.mp (hR2mem v hv2) with h1 | h2
                · exact Finset.mem_union_right _ (hDB h1)
                · exact Finset.mem_union_left _ (hDA h2)
            have hRb := hR_le (P' ++ R2) hR hRsub
            simp only [List.length_append, hP'len, hR2len] at hRb
            by_cases hxy : x ≤ y
            · exact hbig_Q true (show (if true then y else x) ≥ N - a by simp only [↓reduceIte]; omega)
            · exact hbig_Q false (show (if false then y else x) ≥ N - a by simp only [Bool.false_eq_true, ↓reduceIte]; omega)

/-! ### Lemma 2.2: Long alternating path in dense bipartite graph -/

lemma bipartite_long_path_aux {V : Type*} [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] (hsym : ∀ u v, adj u v → adj v u)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (hdeg : ∀ y ∈ Y, X.card + Y.card ≤ 2 * (X.filter (adj · y)).card) :
    ∀ k : ℕ, 1 ≤ k → k ≤ Y.card →
      ∃ p : List V, IsAdjPath adj p ∧ p.length = 2 * k ∧
        (∀ v ∈ p, v ∈ X ∪ Y) ∧
        (p.filter (· ∈ Y)).length = k ∧
        ∃ hne : p ≠ [], p.getLast hne ∈ Y := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      have hdeg1 := hdeg y₁ hy₁
      have hXpos : 0 < (X.filter (adj · y₁)).card := by omega
      obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp hXpos
      have hx₁X := (Finset.mem_filter.mp hx₁).1
      have hx₁y₁ := (Finset.mem_filter.mp hx₁).2
      have hne_xy : x₁ ≠ y₁ := fun heq => Finset.disjoint_left.mp hdisj hx₁X (heq ▸ hy₁)
      have hy₁X : y₁ ∉ X := Finset.disjoint_right.mp hdisj hy₁
      refine ⟨[x₁, y₁], ⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, ?_, ?_, List.cons_ne_nil _ _, by simp [hy₁]⟩
      · simp [hne_xy]
      · simp only [List.isChain_cons_cons, List.isChain_singleton]
        exact ⟨⟨hne_xy, hx₁y₁⟩, trivial⟩
      · intro v hv
        have hv' : v = x₁ ∨ v = y₁ := by simpa using hv
        rcases hv' with rfl | rfl
        · exact Finset.mem_union_left _ hx₁X
        · exact Finset.mem_union_right _ hy₁
      · simp [hy₁, Finset.disjoint_left.mp hdisj hx₁X]
    · obtain ⟨p, hp, hplen, hpsub, hpY_len, hne, hlastY⟩ := ih (by omega) (by omega)
      set yk := p.getLast hne
      let PY := (p.filter (· ∈ Y)).toFinset
      have hPY_card : PY.card = k := by
        rw [List.toFinset_card_of_nodup (hp.2.1.filter _), hpY_len]
      have hPY_sub : PY ⊆ Y := fun z hz =>
        by simpa using (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
      have hremY : (Y \ PY).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hPY_sub, hPY_card]; omega)
      obtain ⟨yk1, hyk1_mem⟩ := hremY
      have hyk1Y : yk1 ∈ Y := (Finset.mem_sdiff.mp hyk1_mem).1
      have hyk1_not_p : yk1 ∉ p := fun h =>
        (Finset.mem_sdiff.mp hyk1_mem).2 (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h, by simp [hyk1Y]⟩))
      -- Common neighbors in X \ p
      let N1 := X.filter (adj · yk)
      let N2 := X.filter (adj · yk1)
      have hN12_ge : Y.card ≤ (N1 ∩ N2).card := by
        have hun : (N1 ∪ N2).card ≤ X.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hinc := Finset.card_union_add_card_inter N1 N2
        have h1 : X.card + Y.card ≤ 2 * N1.card := hdeg yk hlastY
        have h2 : X.card + Y.card ≤ 2 * N2.card := hdeg yk1 hyk1Y
        omega
      let PX := (p.filter (· ∈ X)).toFinset
      have hPX_card : PX.card = k := by
        have hsum : (p.filter (· ∈ X)).length + (p.filter (· ∈ Y)).length = p.length := by
          have : ∀ (l : List V), (∀ x ∈ l, x ∈ X ∪ Y) →
              (l.filter (· ∈ X)).length + (l.filter (· ∈ Y)).length = l.length := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih' =>
              intro hsub
              have ih'' := ih' (fun z hz => hsub z (List.mem_cons_of_mem x hz))
              by_cases hxX : x ∈ X
              · have hxY : x ∉ Y := Finset.disjoint_left.mp hdisj hxX
                simp [hxX, hxY]; omega
              · have hxY : x ∈ Y := (Finset.mem_union.mp (hsub x (by simp))).resolve_left hxX
                simp [hxX, hxY]; omega
          exact this p hpsub
        rw [List.toFinset_card_of_nodup (hp.2.1.filter _)]
        omega
      have hremX : ((N1 ∩ N2) \ PX).Nonempty := Finset.card_pos.mp (by
        have h1 : (N1 ∩ N2).card ≤ ((N1 ∩ N2) \ PX).card + PX.card := by
          have := Finset.card_sdiff_add_card_inter (N1 ∩ N2) PX
          have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := N1 ∩ N2) (s₂ := PX))
          omega
        omega)
      obtain ⟨xk1, hxk1⟩ := hremX
      have hxk1_N1 : xk1 ∈ N1 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxk1).1).1
      have hxk1_N2 : xk1 ∈ N2 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxk1).1).2
      have hxk1_X : xk1 ∈ X := (Finset.mem_filter.mp hxk1_N1).1
      have hxk1_not_p : xk1 ∉ p := fun h =>
        (Finset.mem_sdiff.mp hxk1).2 (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h, by simp [hxk1_X]⟩))
      have hxy_ne : xk1 ≠ yk1 := fun heq => Finset.disjoint_left.mp hdisj hxk1_X (heq ▸ hyk1Y)
      have hpair : IsAdjPath adj [xk1, yk1] := by
        refine ⟨List.cons_ne_nil _ _, by simp [hxy_ne], ?_⟩
        simp only [List.isChain_cons_cons, List.isChain_singleton]
        exact ⟨⟨hxy_ne, (Finset.mem_filter.mp hxk1_N2).2⟩, trivial⟩
      have hdisj_p : p.Disjoint [xk1, yk1] := by
        intro v hv1 hv2
        have hv2' : v = xk1 ∨ v = yk1 := by simpa using hv2
        rcases hv2' with rfl | rfl
        · exact hxk1_not_p hv1
        · exact hyk1_not_p hv1
      have hnew := isAdjPath_append hp hpair hdisj_p
        (hsym xk1 yk (Finset.mem_filter.mp hxk1_N1).2)
      refine ⟨p ++ [xk1, yk1], hnew, by simp [hplen]; omega, ?_, ?_, hnew.1, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with hv1 | hv2
        · exact hpsub v hv1
        · have hv2' : v = xk1 ∨ v = yk1 := by simpa using hv2
          rcases hv2' with rfl | rfl
          · exact Finset.mem_union_left _ hxk1_X
          · exact Finset.mem_union_right _ hyk1Y
      · rw [List.filter_append, List.length_append, hpY_len]
        simp [hyk1Y, Finset.disjoint_left.mp hdisj hxk1_X]
      · simp [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), hyk1Y]

theorem bipartite_long_path {V : Type*} [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] (hsym : ∀ u v, adj u v → adj v u)
    {X Y : Finset V} (hdisj : Disjoint X Y) (hYne : Y.Nonempty)
    (hdeg : ∀ y ∈ Y, X.card + Y.card ≤ 2 * (X.filter (adj · y)).card) :
    ∃ p : List V, IsAdjPath adj p ∧ p.length = 2 * Y.card ∧
      (∀ v ∈ p, v ∈ X ∪ Y) ∧ (∀ y ∈ Y, y ∈ p) ∧
      (X.filter (· ∈ p)).card = Y.card := by
  obtain ⟨p, hp, hplen, hpsub, hpY_len, _, _⟩ :=
    bipartite_long_path_aux hsym hdisj hdeg Y.card (Finset.card_pos.mpr hYne) le_rfl
  have hcovY : ∀ y ∈ Y, y ∈ p := by
    have hsub : (p.filter (· ∈ Y)).toFinset ⊆ Y := fun z hz =>
      by simpa using (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
    have hcard : (p.filter (· ∈ Y)).toFinset.card = Y.card := by
      rw [List.toFinset_card_of_nodup (hp.2.1.filter _), hpY_len]
    have heq : (p.filter (· ∈ Y)).toFinset = Y := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro y hy
    rw [← heq] at hy
    exact (List.mem_filter.mp (List.mem_toFinset.mp hy)).1
  have hXcard : (X.filter (· ∈ p)).card = Y.card := by
    have h1 : X.filter (· ∈ p) = (p.filter (· ∈ X)).toFinset := by ext x; simp [and_comm]
    rw [h1, List.toFinset_card_of_nodup (hp.2.1.filter _)]
    have hsum : (p.filter (· ∈ X)).length + (p.filter (· ∈ Y)).length = p.length := by
      have : ∀ (l : List V), (∀ x ∈ l, x ∈ X ∪ Y) →
          (l.filter (· ∈ X)).length + (l.filter (· ∈ Y)).length = l.length := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih' =>
          intro hsub
          have ih'' := ih' (fun z hz => hsub z (List.mem_cons_of_mem x hz))
          by_cases hxX : x ∈ X
          · have hxY : x ∉ Y := Finset.disjoint_left.mp hdisj hxX
            simp [hxX, hxY]; omega
          · have hxY : x ∈ Y := (Finset.mem_union.mp (hsub x (by simp))).resolve_left hxX
            simp [hxX, hxY]; omega
      exact this p hpsub
    omega
  exact ⟨p, hp, hplen, hpsub, hcovY, hXcard⟩

/-! ### Lemma 2.3: Bipartite path decomposition -/

theorem bipartite_decomposition {V : Type*} [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] (hsym : ∀ u v, adj u v → adj v u) :
    ∀ (k : ℕ) (X Y : Finset V) (m : ℕ), X.card = k →
      Disjoint X Y → Y.Nonempty → Y.card + 2 * m ≤ X.card →
      (∀ y ∈ Y, X.card ≤ (X.filter (adj · y)).card + m) →
      ∃ P : Finset (List V),
        P.card ≤ X.card / Y.card ∧
        (∀ p ∈ P, IsAdjPath adj p ∧ ∀ v ∈ p, v ∈ X ∪ Y) ∧
        (∀ y ∈ Y, ∃ p ∈ P, y ∈ p) ∧
        (X.filter (fun x => ∀ p ∈ P, x ∉ p)).card ≤ Y.card + 2 * m := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X Y m hXk hdisj hYne hXge hdeg
    have hdeg2 : ∀ y ∈ Y, X.card + Y.card ≤ 2 * (X.filter (adj · y)).card := by
      intro y hy; have := hdeg y hy; omega
    obtain ⟨p, hp, _, hpsub, hpcovY, hpXcard⟩ := bipartite_long_path hsym hdisj hYne hdeg2
    let X' := X \ X.filter (· ∈ p)
    have hX'_card : X'.card = X.card - Y.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hpXcard]
    have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr hYne
    have hX'_eq_filter : X' = X.filter (fun x => x ∉ p) := by
      ext x; simp [X']; tauto
    by_cases hbase : X'.card < Y.card + 2 * m
    · refine ⟨{p}, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.card_singleton]
        exact (Nat.le_div_iff_mul_le hYpos).mpr (by omega)
      · intro q hq; simp only [Finset.mem_singleton] at hq; subst hq; exact ⟨hp, hpsub⟩
      · intro y hy; exact ⟨p, Finset.mem_singleton_self p, hpcovY y hy⟩
      · have heq : X.filter (fun x => ∀ q ∈ ({p} : Finset (List V)), x ∉ q) = X' := by
          ext x; simp [X']; tauto
        rw [heq]; omega
    · have hX'_ge : Y.card + 2 * m ≤ X'.card := by omega
      have hdeg' : ∀ y ∈ Y, X'.card ≤ (X'.filter (adj · y)).card + m := by
        intro y hy
        have h1 : (X.filter (adj · y)).card ≤ (X'.filter (adj · y)).card + (X.filter (· ∈ p)).card := by
          have : X.filter (adj · y) ⊆ X'.filter (adj · y) ∪ X.filter (· ∈ p) := by
            intro x hx
            have hxX := (Finset.mem_filter.mp hx).1
            have hxadj := (Finset.mem_filter.mp hx).2
            by_cases hxp : x ∈ p
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxX, hxp⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp [X', hxX, hxp], hxadj⟩)
          exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have h2 := hdeg y hy
        omega
      obtain ⟨P', hP'_card, hP'_valid, hP'_covY, hP'_uncov⟩ :=
        ih X'.card (by omega) X' Y m rfl (hdisj.mono_left Finset.sdiff_subset) hYne hX'_ge hdeg'
      refine ⟨insert p P', ?_, ?_, ?_, ?_⟩
      · have hdiv : X'.card / Y.card + 1 = X.card / Y.card := by
          have heq : X.card = X'.card + Y.card := by omega
          rw [heq, Nat.add_div_right _ hYpos]
        exact (Finset.card_insert_le _ _).trans (by omega)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact ⟨hp, hpsub⟩
        · obtain ⟨hqp, hqs⟩ := hP'_valid q hq'
          exact ⟨hqp, fun v hv => (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) (hqs v hv)⟩
      · intro y hy; exact ⟨p, Finset.mem_insert_self _ _, hpcovY y hy⟩
      · have heq : X.filter (fun x => ∀ q ∈ insert p P', x ∉ q) =
            X'.filter (fun x => ∀ q ∈ P', x ∉ q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, X', Finset.mem_sdiff,
            forall_eq_or_imp, not_and]
          tauto
        rw [heq]; exact hP'_uncov

/-! ### Lemma 2.4: Exact bipartite decomposition with universal vertices `Y₀` -/

private lemma lemma24_mul_step {x0 x1 y0 y1 x0' x1' y0' y1' : ℕ}
    (hmul : 2 * x1 * y1 < x0 * y0) (hy1 : 1 ≤ y1)
    (hx0' : x0 ≤ x0' + y1 + 1) (hx1' : x1 = x1' + y0)
    (hy1' : y1' ≤ y1) (hy0' : y0 ≤ y0') :
    2 * x1' * y1' < x0' * y0' := by
  have h1 : x0 * y0 ≤ (x0' + 2 * y1) * y0 := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 * x1' * y1 + 2 * y0 * y1 = 2 * x1 * y1 := by rw [hx1']; ring
  have h3 : 2 * x1' * y1' ≤ 2 * x1' * y1 := Nat.mul_le_mul_left _ hy1'
  have h4 : x0' * y0 ≤ x0' * y0' := Nat.mul_le_mul_left _ hy0'
  nlinarith

set_option maxHeartbeats 400000 in
theorem bipartite_decomposition_Y0 {V : Type*} [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] (hsym : ∀ u v, adj u v → adj v u) :
    ∀ (k : ℕ) (X Y : Finset V), X.card = k →
      Disjoint X Y → Y.card < X.card →
      let X0 := X.filter (fun x => ∀ y ∈ Y, adj x y)
      let X1 := X \ X0
      let Y0 := Y.filter (fun y => ∀ x ∈ X, adj x y)
      let Y1 := Y \ Y0
      Y0.Nonempty →
      ((X1 = ∅ ∧ Y1 = ∅) ∨ 2 * X1.card * Y1.card < X0.card * Y0.card) →
      ∃ P : Finset (List V),
        P.card ≤ (X.card + Y.card) / (Y.card + 1) ∧
        (∀ p ∈ P, IsAdjPath adj p ∧ ∀ v ∈ p, v ∈ X ∪ Y) ∧
        (∀ v ∈ X ∪ Y, ∃ p ∈ P, v ∈ p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X Y hXk hdisj hXY X0 X1 Y0 Y1 hY0ne hcond
    have hX0_sub : X0 ⊆ X := Finset.filter_subset _ _
    have hX1_sub : X1 ⊆ X := Finset.sdiff_subset
    have hY0_sub : Y0 ⊆ Y := Finset.filter_subset _ _
    have hY1_sub : Y1 ⊆ Y := Finset.sdiff_subset
    have hX_split : X0.card + X1.card = X.card := by
      have := Finset.card_sdiff_add_card_eq_card hX0_sub
      change X1.card + X0.card = X.card at this; omega
    have hY_split : Y0.card + Y1.card = Y.card := by
      have := Finset.card_sdiff_add_card_eq_card hY0_sub
      change Y1.card + Y0.card = Y.card at this; omega
    have hX0_ge : Y1.card + 1 ≤ X0.card := by
      rcases hcond with ⟨hX1e, hY1e⟩ | hmul
      · have h1 : X1.card = 0 := by simp [hX1e]
        have h2 : Y1.card = 0 := by simp [hY1e]
        omega
      · by_contra hlt; push Not at hlt; nlinarith
    have hY0_pos : 1 ≤ Y0.card := Finset.card_pos.mpr hY0ne
    -- Build P on X0 × Y1 of length 2|Y1| + 1, ending at x0 ∈ X0
    obtain ⟨pX0, hpX0_nd, hpX0_mem, hpX0_len⟩ :=
      exists_nodup_sublist X0 (Y1.card + 1) hX0_ge
    let pY1 := Y1.toList
    have hPlen_eq : pX0.length = pY1.length + 1 := by simp [pY1, hpX0_len]
    have hPdisj0 : pX0.Disjoint pY1 := fun a ha hb =>
      Finset.disjoint_left.mp hdisj (hX0_sub (hpX0_mem a ha)) (hY1_sub (Finset.mem_toList.mp hb))
    have hPadj : ∀ x ∈ pX0, ∀ y ∈ pY1, adj x y := fun x hx y hy =>
      (Finset.mem_filter.mp (hpX0_mem x hx)).2 y (hY1_sub (Finset.mem_toList.mp hy))
    have hP := isAdjPath_interleavePlusOne hsym pX0 pY1 hPlen_eq hpX0_nd (Finset.nodup_toList Y1) hPdisj0 hPadj
    set P := interleavePlusOne pX0 pY1
    have hP_len : P.length = 2 * Y1.card + 1 := by
      rw [length_interleavePlusOne pX0 pY1 hPlen_eq, hpX0_len]; simp [pY1]; omega
    have hP_end : P.getLast hP.1 ∈ X0 := by
      rw [interleavePlusOne_getLast pX0 pY1 hPlen_eq (by intro h; simp [h] at hpX0_len)]
      exact hpX0_mem _ (List.getLast_mem _)
    -- Build Q on Y0 × (X \ pX0) of length 2|Y0|, taking min(|Y0|, |X1|) from X1
    let Xrem := X \ pX0.toFinset
    have hXrem_card : Xrem.card = X.card - (Y1.card + 1) := by
      rw [Finset.card_sdiff_of_subset (fun x hx => hX0_sub (hpX0_mem x (List.mem_toFinset.mp hx))),
        List.toFinset_card_of_nodup hpX0_nd, hpX0_len]
    have hXrem_ge : Y0.card ≤ Xrem.card := by omega
    have hX1_sub_rem : X1 ⊆ Xrem := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp hx).2 (hpX0_mem x (List.mem_toFinset.mp h))
    let qX1_len := min Y0.card X1.card
    obtain ⟨qX1, hqX1_nd, hqX1_mem, hqX1_l⟩ := exists_nodup_sublist X1 qX1_len (Nat.min_le_right _ _)
    obtain ⟨qX0, hqX0_nd, hqX0_mem, hqX0_l⟩ :=
      exists_nodup_sublist (Xrem \ qX1.toFinset) (Y0.card - qX1_len) (by
        rw [Finset.card_sdiff_of_subset (fun x hx => hX1_sub_rem (hqX1_mem x (List.mem_toFinset.mp hx))),
          List.toFinset_card_of_nodup hqX1_nd, hqX1_l]
        omega)
    let qX := qX1 ++ qX0
    have hqX_nd : qX.Nodup := List.nodup_append.mpr ⟨hqX1_nd, hqX0_nd, fun a ha b hb hab => by
      subst hab; exact (Finset.mem_sdiff.mp (hqX0_mem a hb)).2 (List.mem_toFinset.mpr ha)⟩
    have hqX_sub : ∀ x ∈ qX, x ∈ Xrem := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hX1_sub_rem (hqX1_mem x h1)
      · exact (Finset.mem_sdiff.mp (hqX0_mem x h2)).1
    have hqX_len : qX.length = Y0.card := by simp [qX, hqX1_l, hqX0_l]; omega
    let qY0 := Y0.toList
    have hQlen_eq : qY0.length = qX.length := by simp [qY0, hqX_len]
    have hQdisj0 : qY0.Disjoint qX := fun a ha hb =>
      Finset.disjoint_right.mp hdisj (hY0_sub (Finset.mem_toList.mp ha))
        (Finset.mem_sdiff.mp (hqX_sub a hb)).1
    have hQadj : ∀ y ∈ qY0, ∀ x ∈ qX, adj y x := fun y hy x hx =>
      hsym x y ((Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2 x
        (Finset.mem_sdiff.mp (hqX_sub x hx)).1)
    have hQch := isAdjChain_interleaveEq hsym qY0 qX hQlen_eq (Finset.nodup_toList Y0) hqX_nd hQdisj0 hQadj
    set Q := interleaveEq qY0 qX
    have hQ_len : Q.length = 2 * Y0.card := by rw [length_interleaveEq qY0 qX hQlen_eq]; simp [qY0]
    have hQ_ne : Q ≠ [] := by intro h; rw [h] at hQ_len; simp only [List.length_nil] at hQ_len; omega
    have hQ : IsAdjPath adj Q := ⟨hQ_ne, hQch⟩
    have hQ_hd : Q.head hQ_ne ∈ Y0 := by
      have hqY0_ne : qY0 ≠ [] := by intro h; have : qY0.length = Y0.card := Finset.length_toList Y0; rw [h] at this; simp at this; omega
      rw [interleaveEq_head qY0 qX hQlen_eq hqY0_ne hQ_ne]
      exact Finset.mem_toList.mp (List.head_mem _)
    have hPQ_disj : P.Disjoint Q := by
      intro v hvP hvQ
      rw [mem_interleavePlusOne pX0 pY1 hPlen_eq] at hvP
      rw [mem_interleaveEq qY0 qX hQlen_eq] at hvQ
      rcases hvP with hpx | hpy
      · rcases hvQ with hqy | hqx
        · exact Finset.disjoint_left.mp hdisj (hX0_sub (hpX0_mem v hpx)) (hY0_sub (Finset.mem_toList.mp hqy))
        · exact (Finset.mem_sdiff.mp (hqX_sub v hqx)).2 (List.mem_toFinset.mpr hpx)
      · rcases hvQ with hqy | hqx
        · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hpy)).2 (Finset.mem_toList.mp hqy)
        · exact Finset.disjoint_right.mp hdisj (hY1_sub (Finset.mem_toList.mp hpy))
            (Finset.mem_sdiff.mp (hqX_sub v hqx)).1
    have hR := isAdjPath_append hP hQ hPQ_disj
      ((Finset.mem_filter.mp hP_end).2 (Q.head hQ_ne) (hY0_sub hQ_hd))
    set R := P ++ Q
    have hR_sub : ∀ v ∈ R, v ∈ X ∪ Y := fun v hv => by
      rcases List.mem_append.mp hv with hvP | hvQ
      · rw [mem_interleavePlusOne pX0 pY1 hPlen_eq] at hvP
        rcases hvP with h1 | h2
        · exact Finset.mem_union_left _ (hX0_sub (hpX0_mem v h1))
        · exact Finset.mem_union_right _ (hY1_sub (Finset.mem_toList.mp h2))
      · rw [mem_interleaveEq qY0 qX hQlen_eq] at hvQ
        rcases hvQ with h1 | h2
        · exact Finset.mem_union_right _ (hY0_sub (Finset.mem_toList.mp h1))
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (hqX_sub v h2)).1
    have hR_covY : ∀ y ∈ Y, y ∈ R := fun y hy => by
      by_cases hy0 : y ∈ Y0
      · exact List.mem_append_right P ((mem_interleaveEq qY0 qX hQlen_eq y).mpr (Or.inl (Finset.mem_toList.mpr hy0)))
      · exact List.mem_append_left Q ((mem_interleavePlusOne pX0 pY1 hPlen_eq y).mpr
          (Or.inr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hy, hy0⟩))))
    let X' := X \ R.toFinset
    have hX'_card : X'.card = X.card - (Y.card + 1) := by
      have hRX_eq : X ∩ R.toFinset = pX0.toFinset ∪ qX.toFinset := by
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_union, R, List.mem_append]
        constructor
        · rintro ⟨hxX, hP' | hQ'⟩
          · rw [mem_interleavePlusOne pX0 pY1 hPlen_eq] at hP'
            rcases hP' with h1 | h2
            · exact Or.inl h1
            · exact absurd (hY1_sub (Finset.mem_toList.mp h2)) (Finset.disjoint_left.mp hdisj hxX)
          · rw [mem_interleaveEq qY0 qX hQlen_eq] at hQ'
            rcases hQ' with h1 | h2
            · exact absurd (hY0_sub (Finset.mem_toList.mp h1)) (Finset.disjoint_left.mp hdisj hxX)
            · exact Or.inr h2
        · rintro (h1 | h2)
          · exact ⟨hX0_sub (hpX0_mem x h1), Or.inl ((mem_interleavePlusOne pX0 pY1 hPlen_eq x).mpr (Or.inl h1))⟩
          · exact ⟨(Finset.mem_sdiff.mp (hqX_sub x h2)).1, Or.inr ((mem_interleaveEq qY0 qX hQlen_eq x).mpr (Or.inr h2))⟩
      have hd_pq : Disjoint pX0.toFinset qX.toFinset := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_sdiff.mp (hqX_sub x (List.mem_toFinset.mp h2))).2 h1
      have hcard_RX : (X ∩ R.toFinset).card = Y.card + 1 := by
        rw [hRX_eq, Finset.card_union_of_disjoint hd_pq,
          List.toFinset_card_of_nodup hpX0_nd, List.toFinset_card_of_nodup hqX_nd,
          hpX0_len, hqX_len]
        omega
      have hsdiff_eq : X \ R.toFinset = X \ (X ∩ R.toFinset) := by ext x; simp
      rw [show X' = X \ R.toFinset from rfl, hsdiff_eq,
        Finset.card_sdiff_of_subset Finset.inter_subset_left, hcard_RX]
    -- Base case 1: X' = ∅
    by_cases hX'e : X' = ∅
    · refine ⟨{R}, ?_, ?_, ?_⟩
      · simp only [Finset.card_singleton]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      · intro q hq; simp only [Finset.mem_singleton] at hq; subst hq; exact ⟨hR, hR_sub⟩
      · intro v hv
        rcases Finset.mem_union.mp hv with hvX | hvY
        · have hvR : v ∈ R.toFinset := by
            by_contra hn; exact Finset.notMem_empty v (hX'e ▸ Finset.mem_sdiff.mpr ⟨hvX, hn⟩)
          exact ⟨R, Finset.mem_singleton_self R, List.mem_toFinset.mp hvR⟩
        · exact ⟨R, Finset.mem_singleton_self R, hR_covY v hvY⟩
    -- Nonempty X'
    have hX'_pos : 1 ≤ X'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX'e)
    have hdisj' : Disjoint X' Y := hdisj.mono_left Finset.sdiff_subset
    let X0' := X'.filter (fun x => ∀ y ∈ Y, adj x y)
    let X1' := X' \ X0'
    let Y0' := Y.filter (fun y => ∀ x ∈ X', adj x y)
    let Y1' := Y \ Y0'
    have hY0_sub' : Y0 ⊆ Y0' := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨hY0_sub hy, fun x hx =>
        (Finset.mem_filter.mp hy).2 x (Finset.mem_sdiff.mp hx).1⟩
    have hY1'_sub : Y1' ⊆ Y1 := by
      intro y hy
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
        fun h => (Finset.mem_sdiff.mp hy).2 (hY0_sub' h)⟩
    have hX0'_eq : X0' = X0 \ (pX0.toFinset ∪ qX0.toFinset) := by
      ext x
      simp only [X0', X', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
        List.mem_toFinset, not_or]
      constructor
      · rintro ⟨⟨hxX, hxnotR⟩, hall⟩
        refine ⟨Finset.mem_filter.mpr ⟨hxX, hall⟩, fun h => hxnotR ?_, fun h => hxnotR ?_⟩
        · exact List.mem_append_left Q ((mem_interleavePlusOne pX0 pY1 hPlen_eq x).mpr (Or.inl h))
        · exact List.mem_append_right P ((mem_interleaveEq qY0 qX hQlen_eq x).mpr
            (Or.inr (List.mem_append_right qX1 h)))
      · rintro ⟨hx0, hxnotp, hxnotq0⟩
        have hxX := (Finset.mem_filter.mp hx0).1
        have hxnotR : x ∉ R := by
          intro hR'
          rcases List.mem_append.mp hR' with hP' | hQ'
          · rw [mem_interleavePlusOne pX0 pY1 hPlen_eq] at hP'
            rcases hP' with h1 | h2
            · exact hxnotp h1
            · exact Finset.disjoint_left.mp hdisj hxX (hY1_sub (Finset.mem_toList.mp h2))
          · rw [mem_interleaveEq qY0 qX hQlen_eq] at hQ'
            rcases hQ' with h1 | h2
            · exact Finset.disjoint_left.mp hdisj hxX (hY0_sub (Finset.mem_toList.mp h1))
            · rcases List.mem_append.mp h2 with h2a | h2b
              · exact (Finset.mem_sdiff.mp (hqX1_mem x h2a)).2 hx0
              · exact hxnotq0 h2b
        exact ⟨⟨hxX, hxnotR⟩, (Finset.mem_filter.mp hx0).2⟩
    have hX1'_eq : X1' = X1 \ qX1.toFinset := by
      ext x
      simp only [X1', X0', X', X1, Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨⟨hxX, hxnotR⟩, hnot⟩
        refine ⟨⟨hxX, fun h => hnot ⟨⟨hxX, hxnotR⟩, (Finset.mem_filter.mp h).2⟩⟩, fun h => hxnotR ?_⟩
        exact List.mem_append_right P ((mem_interleaveEq qY0 qX hQlen_eq x).mpr
          (Or.inr (List.mem_append_left qX0 h)))
      · rintro ⟨⟨hxX, hxnot0⟩, hxnotq⟩
        have hxnotR : x ∉ R := by
          intro hR'
          rcases List.mem_append.mp hR' with hP' | hQ'
          · rw [mem_interleavePlusOne pX0 pY1 hPlen_eq] at hP'
            rcases hP' with h1 | h2
            · exact hxnot0 (hpX0_mem x h1)
            · exact Finset.disjoint_left.mp hdisj hxX (hY1_sub (Finset.mem_toList.mp h2))
          · rw [mem_interleaveEq qY0 qX hQlen_eq] at hQ'
            rcases hQ' with h1 | h2
            · exact Finset.disjoint_left.mp hdisj hxX (hY0_sub (Finset.mem_toList.mp h1))
            · rcases List.mem_append.mp h2 with h2a | h2b
              · exact hxnotq h2a
              · -- Since h2b : x ∈ qX0, and qX1.length = min Y0.card X1.card:
                -- if X1.card ≤ Y0.card, then qX1 contains ALL of X1, so x ∈ X1 → x ∈ qX1 (contradiction).
                -- Otherwise qX0 = [] (contradiction).
                by_cases hle : X1.card ≤ Y0.card
                · have hqX1_eq : qX1.toFinset = X1 :=
                    Finset.eq_of_subset_of_card_le
                      (fun z hz => hqX1_mem z (List.mem_toFinset.mp hz))
                      (by rw [List.toFinset_card_of_nodup hqX1_nd, hqX1_l]; omega)
                  have hx1 : x ∈ X1 := Finset.mem_sdiff.mpr ⟨hxX, hxnot0⟩
                  rw [← hqX1_eq] at hx1
                  exact hxnotq (List.mem_toFinset.mp hx1)
                · have hq0_nil : qX0 = [] :=
                    List.eq_nil_of_length_eq_zero (by rw [hqX0_l]; omega)
                  simp [hq0_nil] at h2b
        exact ⟨⟨hxX, hxnotR⟩, fun h => hxnot0 (Finset.mem_filter.mpr ⟨hxX, h.2⟩)⟩
    have hX'_split : X0'.card + X1'.card = X'.card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => ∀ y ∈ Y, adj x y) X')
      change X1'.card + X0'.card = X'.card at this; omega
    have hY'_split : Y0'.card + Y1'.card = Y.card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => ∀ x ∈ X', adj x y) Y)
      change Y1'.card + Y0'.card = Y.card at this; omega
    have hdiv_step : (X'.card + Y.card) / (Y.card + 1) + 1 = (X.card + Y.card) / (Y.card + 1) := by
      have heq : X.card + Y.card = (X'.card + Y.card) + (Y.card + 1) := by omega
      rw [heq, Nat.add_div_right _ (by omega)]
    -- Case 2: X1' = ∅ or Y1' = ∅ ⇒ complete bipartite on X' × Y
    by_cases hcomp : X1' = ∅ ∨ Y1' = ∅
    · have hall' : ∀ x ∈ X', ∀ y ∈ Y, adj x y := by
        rcases hcomp with hX1e | hY1e
        · intro x hx y hy
          have hx0 : x ∈ X0' := by
            by_contra hn; exact Finset.notMem_empty x (hX1e ▸ Finset.mem_sdiff.mpr ⟨hx, hn⟩)
          exact (Finset.mem_filter.mp hx0).2 y hy
        · intro x hx y hy
          have hy0 : y ∈ Y0' := by
            by_contra hn; exact Finset.notMem_empty y (hY1e ▸ Finset.mem_sdiff.mpr ⟨hy, hn⟩)
          exact (Finset.mem_filter.mp hy0).2 x hx
      obtain ⟨P', hP'_card, hP'_valid, hP'_covX⟩ :=
        complete_bip_cover_X hsym X'.card X' Y rfl hdisj' hall'
      refine ⟨insert R P', (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact ⟨hR, hR_sub⟩
        · obtain ⟨hqp, hqs⟩ := hP'_valid q hq'
          exact ⟨hqp, fun v hv => (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) (hqs v hv)⟩
      · intro v hv
        rcases Finset.mem_union.mp hv with hvX | hvY
        · by_cases hvR : v ∈ R.toFinset
          · exact ⟨R, Finset.mem_insert_self _ _, List.mem_toFinset.mp hvR⟩
          · obtain ⟨q, hq, hvq⟩ := hP'_covX v (Finset.mem_sdiff.mpr ⟨hvX, hvR⟩)
            exact ⟨q, Finset.mem_insert_of_mem hq, hvq⟩
        · exact ⟨R, Finset.mem_insert_self _ _, hR_covY v hvY⟩
    · -- Both X1' and Y1' are nonempty!
      push Not at hcomp
      have hX1'_pos : 1 ≤ X1'.card := Finset.card_pos.mpr hcomp.1
      have hY1'_pos : 1 ≤ Y1'.card := Finset.card_pos.mpr hcomp.2
      have hX1_gt_Y0 : Y0.card < X1.card := by
        by_contra hle; push Not at hle
        have hqlen : qX1_len = X1.card := Nat.min_eq_right hle
        have hcard : X1'.card = 0 := by
          rw [hX1'_eq, Finset.card_sdiff_of_subset (fun x hx => hqX1_mem x (List.mem_toFinset.mp hx)),
            List.toFinset_card_of_nodup hqX1_nd, hqX1_l, hqlen]; omega
        omega
      have hqlen : qX1_len = Y0.card := Nat.min_eq_left (by omega)
      have hX1'_card : X1'.card = X1.card - Y0.card := by
        rw [hX1'_eq, Finset.card_sdiff_of_subset (fun x hx => hqX1_mem x (List.mem_toFinset.mp hx)),
          List.toFinset_card_of_nodup hqX1_nd, hqX1_l, hqlen]
      have hX0'_card : X0'.card = X0.card - (Y1.card + 1) := by
        have hqX0_zero : qX0 = [] := by
          apply List.eq_nil_of_length_eq_zero; rw [hqX0_l, hqlen]; omega
        rw [hX0'_eq, hqX0_zero]
        simp only [List.toFinset_nil, Finset.union_empty]
        rw [Finset.card_sdiff_of_subset (fun x hx => hpX0_mem x (List.mem_toFinset.mp hx)),
          List.toFinset_card_of_nodup hpX0_nd, hpX0_len]
      have hY1'_le : Y1'.card ≤ Y1.card := Finset.card_le_card hY1'_sub
      have hY0'_ge : Y0.card ≤ Y0'.card := Finset.card_le_card hY0_sub'
      have hcond' : 2 * X1'.card * Y1'.card < X0'.card * Y0'.card := by
        rcases hcond with ⟨hX1e, _⟩ | hmul
        · simp [hX1e] at hX1_gt_Y0
        · exact lemma24_mul_step hmul (by omega) (by omega) (by omega) hY1'_le hY0'_ge
      by_cases hX'_big : Y.card < X'.card
      · obtain ⟨P', hP'_card, hP'_valid, hP'_cov⟩ :=
          ih X'.card (by omega) X' Y rfl hdisj' hX'_big (hY0ne.mono hY0_sub') (Or.inr hcond')
        refine ⟨insert R P', (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hR, hR_sub⟩
          · obtain ⟨hqp, hqs⟩ := hP'_valid q hq'
            exact ⟨hqp, fun v hv => (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) (hqs v hv)⟩
        · intro v hv
          rcases Finset.mem_union.mp hv with hvX | hvY
          · by_cases hvR : v ∈ R.toFinset
            · exact ⟨R, Finset.mem_insert_self _ _, List.mem_toFinset.mp hvR⟩
            · obtain ⟨q, hq, hvq⟩ := hP'_cov v (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvX, hvR⟩))
              exact ⟨q, Finset.mem_insert_of_mem hq, hvq⟩
          · exact ⟨R, Finset.mem_insert_self _ _, hR_covY v hvY⟩
      · -- Case 4: 1 ≤ |X'| ≤ |Y|. Show |X1'| < |Y0'| and build single path R' covering X'!
        have hX1'_lt_Y0' : X1'.card < Y0'.card := by
          by_contra hle; push Not at hle
          have h2 : 2 * Y1'.card * Y0'.card ≤ 2 * X1'.card * Y1'.card := by
            have := Nat.mul_le_mul_left (2 * Y1'.card) hle
            linarith
          have h3 : 2 * Y1'.card < X0'.card := by
            have := Nat.lt_of_mul_lt_mul_right (show (2 * Y1'.card) * Y0'.card < X0'.card * Y0'.card from by linarith)
            exact this
          omega
        -- Take s = |X1'| vertices in Y0' to build Q' of length 2|X1'| on Y0' × X1' ending in X1'
        obtain ⟨uList, hu_nd, hu_mem, hu_len⟩ :=
          exists_nodup_sublist Y0' X1'.card (by omega)
        let wList := X1'.toList
        have hQ'len : uList.length = wList.length := by simp [wList, hu_len]
        have hQ'disj : uList.Disjoint wList := fun a ha hb =>
          Finset.disjoint_right.mp hdisj' (Finset.mem_filter.mp (hu_mem a ha)).1
            (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).1
        have hQ'adj : ∀ u ∈ uList, ∀ w ∈ wList, adj u w := fun u hu w hw =>
          hsym w u ((Finset.mem_filter.mp (hu_mem u hu)).2 w
            (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).1)
        have hQ'ch := isAdjChain_interleaveEq hsym uList wList hQ'len hu_nd (Finset.nodup_toList X1') hQ'disj hQ'adj
        set Q' := interleaveEq uList wList
        have hQ'_len : Q'.length = 2 * X1'.card := by rw [length_interleaveEq uList wList hQ'len, hu_len]
        have hQ'_ne : Q' ≠ [] := by intro h; rw [h] at hQ'_len; simp only [List.length_nil] at hQ'_len; omega
        have hQ' : IsAdjPath adj Q' := ⟨hQ'_ne, hQ'ch⟩
        have hQ'_last : Q'.getLast hQ'_ne ∈ X1' := by
          have hw_ne : wList ≠ [] := by intro h; have : wList.length = X1'.card := Finset.length_toList X1'; rw [h] at this; simp at this; omega
          rw [interleaveEq_getLast uList wList hQ'len hw_ne hQ'_ne]
          exact Finset.mem_toList.mp (List.getLast_mem _)
        -- Remaining Yrem = Y \ uList.toFinset has size |Y| - |X1'| ≥ |X'| - |X1'| = |X0'|
        let Yrem := Y \ uList.toFinset
        have hYrem_card : Yrem.card = Y.card - X1'.card := by
          rw [Finset.card_sdiff_of_subset (fun y hy => (Finset.mem_filter.mp (hu_mem y (List.mem_toFinset.mp hy))).1),
            List.toFinset_card_of_nodup hu_nd, hu_len]
        -- Build P' covering X0' alternating between Yrem and X0' (starting in Yrem, length 2|X0'|)
        have hR' : ∃ R' : List V, IsAdjPath adj R' ∧ (∀ v ∈ R', v ∈ X' ∪ Y) ∧ (∀ x ∈ X', x ∈ R') := by
          by_cases hX0'e : X0' = ∅
          · refine ⟨Q', hQ', ?_, ?_⟩
            · intro v hv
              rw [mem_interleaveEq uList wList hQ'len] at hv
              rcases hv with h1 | h2
              · exact Finset.mem_union_right _ (Finset.mem_filter.mp (hu_mem v h1)).1
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).1
            · intro x hx
              have hx1 : x ∈ X1' := Finset.mem_sdiff.mpr ⟨hx, by simp [hX0'e]⟩
              exact (mem_interleaveEq uList wList hQ'len x).mpr (Or.inr (Finset.mem_toList.mpr hx1))
          · have hX0'_pos : 1 ≤ X0'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX0'e)
            obtain ⟨y0rem, hy0rem_mem⟩ := Finset.card_pos.mp (by
              rw [Finset.card_sdiff_of_subset (fun y hy => hu_mem y (List.mem_toFinset.mp hy)),
                List.toFinset_card_of_nodup hu_nd, hu_len]
              omega : 0 < (Y0' \ uList.toFinset).card)
            obtain ⟨vList, hv_nd, hv_mem, hv_len, hv_ne, hv_hd⟩ :=
              exists_nodup_sublist_head Yrem y0rem
                (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hy0rem_mem).1).1,
                  (Finset.mem_sdiff.mp hy0rem_mem).2⟩)
                X0'.card hX0'_pos (by omega)
            let zList := X0'.toList
            have hP'len : vList.length = zList.length := by simp [zList, hv_len]
            have hP'disj : vList.Disjoint zList := fun a ha hb =>
              Finset.disjoint_right.mp hdisj' (Finset.mem_sdiff.mp (hv_mem a ha)).1
                (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).1
            have hP'adj : ∀ v ∈ vList, ∀ z ∈ zList, adj v z := fun v hv z hz =>
              hsym z v ((Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2 v
                (Finset.mem_sdiff.mp (hv_mem v hv)).1)
            have hP'ch := isAdjChain_interleaveEq hsym vList zList hP'len hv_nd (Finset.nodup_toList X0') hP'disj hP'adj
            set P' := interleaveEq vList zList
            have hP'_len : P'.length = 2 * X0'.card := by rw [length_interleaveEq vList zList hP'len, hv_len]
            have hP'_ne : P' ≠ [] := by intro h; rw [h] at hP'_len; simp only [List.length_nil] at hP'_len; omega
            have hP' : IsAdjPath adj P' := ⟨hP'_ne, hP'ch⟩
            have hP'_hd : P'.head hP'_ne = y0rem := by
              rw [interleaveEq_head vList zList hP'len hv_ne hP'_ne, hv_hd]
            have hQ'P'_disj : Q'.Disjoint P' := by
              intro a ha hb
              rw [mem_interleaveEq uList wList hQ'len] at ha
              rw [mem_interleaveEq vList zList hP'len] at hb
              rcases ha with h1 | h2
              · rcases hb with h3 | h4
                · exact (Finset.mem_sdiff.mp (hv_mem a h3)).2 (List.mem_toFinset.mpr h1)
                · exact Finset.disjoint_right.mp hdisj' (Finset.mem_filter.mp (hu_mem a h1)).1
                    (Finset.mem_filter.mp (Finset.mem_toList.mp h4)).1
              · rcases hb with h3 | h4
                · exact Finset.disjoint_left.mp hdisj' (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).1
                    (Finset.mem_sdiff.mp (hv_mem a h3)).1
                · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).2 (Finset.mem_toList.mp h4)
            have hjoin : adj (Q'.getLast hQ'_ne) (P'.head hP'_ne) := by
              rw [hP'_hd]
              exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy0rem_mem).1).2 _
                (Finset.mem_sdiff.mp hQ'_last).1
            refine ⟨Q' ++ P', isAdjPath_append hQ' hP' hQ'P'_disj hjoin, ?_, ?_⟩
            · intro v hv
              rcases List.mem_append.mp hv with hv1 | hv2
              · rw [mem_interleaveEq uList wList hQ'len] at hv1
                rcases hv1 with h1 | h2
                · exact Finset.mem_union_right _ (Finset.mem_filter.mp (hu_mem v h1)).1
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).1
              · rw [mem_interleaveEq vList zList hP'len] at hv2
                rcases hv2 with h1 | h2
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (hv_mem v h1)).1
                · exact Finset.mem_union_left _ (Finset.mem_filter.mp (Finset.mem_toList.mp h2)).1
            · intro x hx
              by_cases hx0 : x ∈ X0'
              · exact List.mem_append_right Q' ((mem_interleaveEq vList zList hP'len x).mpr (Or.inr (Finset.mem_toList.mpr hx0)))
              · exact List.mem_append_left P' ((mem_interleaveEq uList wList hQ'len x).mpr (Or.inr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hx, hx0⟩))))
        obtain ⟨R', hR'_path, hR'_sub, hR'_covX⟩ := hR'
        refine ⟨{R, R'}, ?_, ?_, ?_⟩
        · calc ({R, R'} : Finset (List V)).card ≤ 2 := Finset.card_le_two
            _ ≤ (X.card + Y.card) / (Y.card + 1) := by
              rw [Nat.le_div_iff_mul_le (by omega)]; omega
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact ⟨hR, hR_sub⟩
          · exact ⟨hR'_path, fun v hv => (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) (hR'_sub v hv)⟩
        · intro v hv
          rcases Finset.mem_union.mp hv with hvX | hvY
          · by_cases hvR : v ∈ R.toFinset
            · exact ⟨R, Finset.mem_insert_self _ _, List.mem_toFinset.mp hvR⟩
            · exact ⟨R', Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                hR'_covX v (Finset.mem_sdiff.mpr ⟨hvX, hvR⟩)⟩
          · exact ⟨R, Finset.mem_insert_self _ _, hR_covY v hvY⟩

end AdjPath

end JSP415
