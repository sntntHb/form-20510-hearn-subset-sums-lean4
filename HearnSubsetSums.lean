/-
  FORM-20510: Open Problems at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory
  (Demaine, Fleischer, Fraenkel, Nowakowski, Theoretical Computer Science 313(3), 2004, pp. 539-543)

  Complete Resolution of Problem 4 (Bob Hearn's Subset Sums Problem):
  Given any finite set S of n positive real numbers, there exists a finite set T of m positive
  real numbers such that:
    (a) every subset sum of S can be represented as a subset sum of T; and
    (b) the numbers in T grow exponentially (superincreasing), i.e., each member of T is
        strictly larger than the sum of all the smaller numbers in T.

  Pure standalone Lean 4 (v4.36.0, Init-only, zero external imports, zero sorry, standard axioms only).
-/

namespace HearnSubsetSums

/-! ## Part 1: 2-Divisible Linearly Ordered Abelian Groups -/

class DivOrdAbGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  half : G → G
  lt : G → G → Prop
  add_comm : ∀ a b : G, add a b = add b a
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  zero_add : ∀ a : G, add zero a = a
  add_neg : ∀ a : G, add a (neg a) = zero
  half_add_half : ∀ a : G, add (half a) (half a) = a
  lt_irrefl : ∀ a : G, ¬ lt a a
  lt_trans : ∀ a b c : G, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : G, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : G, lt a b → lt (add c a) (add c b)

section GroupLemmas

variable {G : Type} [DivOrdAbGroup G]

def gZero : G := DivOrdAbGroup.zero
def gAdd (a b : G) : G := DivOrdAbGroup.add a b
def gNeg (a : G) : G := DivOrdAbGroup.neg a
def gSub (a b : G) : G := gAdd a (gNeg b)
def gHalf (a : G) : G := DivOrdAbGroup.half a
def gLt (a b : G) : Prop := DivOrdAbGroup.lt a b
def gLe (a b : G) : Prop := gLt a b ∨ a = b

local infixl:65 " +ᵍ " => gAdd
local infixl:65 " -ᵍ " => gSub
local prefix:75 "-ᵍ" => gNeg
local infix:50 " <ᵍ " => gLt
local infix:50 " ≤ᵍ " => gLe

theorem gAdd_comm (a b : G) : a +ᵍ b = b +ᵍ a := DivOrdAbGroup.add_comm a b
theorem gAdd_assoc (a b c : G) : (a +ᵍ b) +ᵍ c = a +ᵍ (b +ᵍ c) := DivOrdAbGroup.add_assoc a b c
theorem gZero_add (a : G) : gZero +ᵍ a = a := DivOrdAbGroup.zero_add a
theorem gAdd_zero (a : G) : a +ᵍ gZero = a := by rw [gAdd_comm, gZero_add]
theorem gAdd_neg (a : G) : a +ᵍ (-ᵍa) = gZero := DivOrdAbGroup.add_neg a
theorem gNeg_add (a : G) : (-ᵍa) +ᵍ a = gZero := by rw [gAdd_comm, gAdd_neg]
theorem gHalf_add_half (a : G) : gHalf a +ᵍ gHalf a = a := DivOrdAbGroup.half_add_half a

theorem gSub_self (a : G) : a -ᵍ a = gZero := gAdd_neg a

theorem gAdd_sub_cancel (a b : G) : (a +ᵍ b) -ᵍ b = a := by
  unfold gSub
  rw [gAdd_assoc, gAdd_neg, gAdd_zero]

theorem gSub_add_cancel (a b : G) : (a -ᵍ b) +ᵍ b = a := by
  unfold gSub
  rw [gAdd_assoc, gNeg_add, gAdd_zero]

theorem gAdd_left_cancel {a b c : G} (h : c +ᵍ a = c +ᵍ b) : a = b := by
  have h1 : (-ᵍc) +ᵍ (c +ᵍ a) = (-ᵍc) +ᵍ (c +ᵍ b) := congrArg (gAdd (-ᵍc)) h
  rw [← gAdd_assoc, ← gAdd_assoc, gNeg_add, gZero_add, gZero_add] at h1
  exact h1

theorem gAdd_right_cancel {a b c : G} (h : a +ᵍ c = b +ᵍ c) : a = b := by
  rw [gAdd_comm a c, gAdd_comm b c] at h
  exact gAdd_left_cancel h

theorem gNeg_zero : (-ᵍ(gZero : G)) = gZero := by
  apply gAdd_left_cancel (c := gZero)
  rw [gAdd_neg, gZero_add]

theorem gNeg_neg (a : G) : -ᵍ(-ᵍa) = a := by
  apply gAdd_left_cancel (c := -ᵍa)
  rw [gAdd_neg, gNeg_add]

theorem gNeg_add_rev (a b : G) : -ᵍ(a +ᵍ b) = (-ᵍa) +ᵍ (-ᵍb) := by
  apply gAdd_left_cancel (c := a +ᵍ b)
  rw [gAdd_neg]
  symm
  calc (a +ᵍ b) +ᵍ ((-ᵍa) +ᵍ (-ᵍb))
      = a +ᵍ (b +ᵍ ((-ᵍa) +ᵍ (-ᵍb))) := gAdd_assoc _ _ _
    _ = a +ᵍ ((b +ᵍ (-ᵍb)) +ᵍ (-ᵍa)) := by rw [gAdd_comm (-ᵍa) (-ᵍb), ← gAdd_assoc b (-ᵍb) (-ᵍa)]
    _ = a +ᵍ (gZero +ᵍ (-ᵍa)) := by rw [gAdd_neg]
    _ = a +ᵍ (-ᵍa) := by rw [gZero_add]
    _ = gZero := gAdd_neg a

theorem gLt_irrefl (a : G) : ¬ (a <ᵍ a) := DivOrdAbGroup.lt_irrefl a
theorem gLt_trans {a b c : G} (h1 : a <ᵍ b) (h2 : b <ᵍ c) : a <ᵍ c := DivOrdAbGroup.lt_trans a b c h1 h2

theorem gLt_asymm {a b : G} (h : a <ᵍ b) : ¬ (b <ᵍ a) := fun h2 => gLt_irrefl a (gLt_trans h h2)

theorem gLt_ne {a b : G} (h : a <ᵍ b) : a ≠ b := fun heq => gLt_irrefl a (heq ▸ h)

theorem gLe_refl (a : G) : a ≤ᵍ a := Or.inr rfl

theorem gLe_trans {a b c : G} (h1 : a ≤ᵍ b) (h2 : b ≤ᵍ c) : a ≤ᵍ c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (gLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem gLt_of_lt_of_le {a b c : G} (h1 : a <ᵍ b) (h2 : b ≤ᵍ c) : a <ᵍ c := by
  rcases h2 with h2 | rfl
  · exact gLt_trans h1 h2
  · exact h1

theorem gLt_of_le_of_lt {a b c : G} (h1 : a ≤ᵍ b) (h2 : b <ᵍ c) : a <ᵍ c := by
  rcases h1 with h1 | rfl
  · exact gLt_trans h1 h2
  · exact h2

theorem gLe_antisymm {a b : G} (h1 : a ≤ᵍ b) (h2 : b ≤ᵍ a) : a = b := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact False.elim (gLt_asymm h1 h2)
    · rfl
  · rfl

theorem gLe_total (a b : G) : a ≤ᵍ b ∨ b ≤ᵍ a := by
  rcases DivOrdAbGroup.lt_trichotomy a b with h | rfl | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl h)

theorem gNot_le_iff_lt {a b : G} : ¬ (a ≤ᵍ b) ↔ b <ᵍ a := by
  constructor
  · intro h
    rcases DivOrdAbGroup.lt_trichotomy a b with hab | rfl | hba
    · exact False.elim (h (Or.inl hab))
    · exact False.elim (h (Or.inr rfl))
    · exact hba
  · intro hba hab
    rcases hab with hab | rfl
    · exact gLt_asymm hab hba
    · exact gLt_irrefl a hba

theorem gNot_lt_iff_le {a b : G} : ¬ (a <ᵍ b) ↔ b ≤ᵍ a := by
  constructor
  · intro h
    rcases DivOrdAbGroup.lt_trichotomy a b with hab | rfl | hba
    · exact False.elim (h hab)
    · exact Or.inr rfl
    · exact Or.inl hba
  · intro hba hab
    exact gLt_irrefl a (gLt_of_lt_of_le hab hba)

theorem gAdd_lt_add_left {a b : G} (c : G) (h : a <ᵍ b) : c +ᵍ a <ᵍ c +ᵍ b :=
  DivOrdAbGroup.add_lt_add_left a b c h

theorem gAdd_lt_add_right {a b : G} (c : G) (h : a <ᵍ b) : a +ᵍ c <ᵍ b +ᵍ c := by
  rw [gAdd_comm a c, gAdd_comm b c]
  exact gAdd_lt_add_left c h

theorem gAdd_lt_add {a b c d : G} (h1 : a <ᵍ b) (h2 : c <ᵍ d) : a +ᵍ c <ᵍ b +ᵍ d :=
  gLt_trans (gAdd_lt_add_right c h1) (gAdd_lt_add_left b h2)

theorem gAdd_le_add_left {a b : G} (c : G) (h : a ≤ᵍ b) : c +ᵍ a ≤ᵍ c +ᵍ b := by
  rcases h with h | rfl
  · exact Or.inl (gAdd_lt_add_left c h)
  · exact Or.inr rfl

theorem gAdd_le_add_right {a b : G} (c : G) (h : a ≤ᵍ b) : a +ᵍ c ≤ᵍ b +ᵍ c := by
  rcases h with h | rfl
  · exact Or.inl (gAdd_lt_add_right c h)
  · exact Or.inr rfl

theorem gAdd_le_add {a b c d : G} (h1 : a ≤ᵍ b) (h2 : c ≤ᵍ d) : a +ᵍ c ≤ᵍ b +ᵍ d :=
  gLe_trans (gAdd_le_add_right c h1) (gAdd_le_add_left b h2)

theorem gSub_pos_iff {a b : G} : gZero <ᵍ a -ᵍ b ↔ b <ᵍ a := by
  constructor
  · intro h
    have h1 := gAdd_lt_add_right b h
    rw [gZero_add, gSub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := gAdd_lt_add_right (-ᵍb) h
    rw [gAdd_neg] at h1
    exact h1

theorem gSub_nonneg_iff {a b : G} : gZero ≤ᵍ a -ᵍ b ↔ b ≤ᵍ a := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (gSub_pos_iff.mp h)
    · have h1 : gZero +ᵍ b = (a -ᵍ b) +ᵍ b := congrArg (fun x => x +ᵍ b) h
      rw [gZero_add, gSub_add_cancel] at h1
      exact Or.inr h1
  · intro h
    rcases h with h | rfl
    · exact Or.inl (gSub_pos_iff.mpr h)
    · rw [gSub_self]; exact Or.inr rfl

theorem gSub_lt_sub_right {a b : G} (c : G) (h : a <ᵍ b) : a -ᵍ c <ᵍ b -ᵍ c :=
  gAdd_lt_add_right (-ᵍc) h

theorem gSub_le_sub_right {a b : G} (c : G) (h : a ≤ᵍ b) : a -ᵍ c ≤ᵍ b -ᵍ c :=
  gAdd_le_add_right (-ᵍc) h

theorem gSub_lt_sub_left {a b : G} (c : G) (h : a <ᵍ b) : c -ᵍ b <ᵍ c -ᵍ a := by
  have hneg : -ᵍb <ᵍ -ᵍa := by
    have h1 := gAdd_lt_add_left (-ᵍa) (gAdd_lt_add_right (-ᵍb) h)
    rw [gAdd_neg, gAdd_zero, ← gAdd_assoc, gNeg_add, gZero_add] at h1
    exact h1
  exact gAdd_lt_add_left c hneg

theorem gHalf_lt_half {a b : G} (h : a <ᵍ b) : gHalf a <ᵍ gHalf b := by
  rcases DivOrdAbGroup.lt_trichotomy (gHalf a) (gHalf b) with hlt | heq | hgt
  · exact hlt
  · have : a = b := by rw [← gHalf_add_half a, ← gHalf_add_half b, heq]
    exact False.elim (gLt_ne h this)
  · have : b <ᵍ a := by
      rw [← gHalf_add_half b, ← gHalf_add_half a]
      exact gAdd_lt_add hgt hgt
    exact False.elim (gLt_asymm h this)

theorem gHalf_zero : gHalf (gZero : G) = gZero := by
  rcases DivOrdAbGroup.lt_trichotomy (gHalf (gZero : G)) gZero with hlt | heq | hgt
  · have : (gZero : G) <ᵍ gZero := by
      have h1 := gAdd_lt_add hlt hlt
      rw [gHalf_add_half, gZero_add] at h1
      exact h1
    exact False.elim (gLt_irrefl _ this)
  · exact heq
  · have : (gZero : G) <ᵍ gZero := by
      have h1 := gAdd_lt_add hgt hgt
      rw [gHalf_add_half, gZero_add] at h1
      exact h1
    exact False.elim (gLt_irrefl _ this)

theorem gHalf_pos {a : G} (h : gZero <ᵍ a) : gZero <ᵍ gHalf a := by
  rw [← gHalf_zero]
  exact gHalf_lt_half h

theorem gHalf_lt_self {a : G} (h : gZero <ᵍ a) : gHalf a <ᵍ a := by
  have hp := gHalf_pos h
  have h1 := gAdd_lt_add_left (gHalf a) hp
  rw [gAdd_zero, gHalf_add_half] at h1
  exact h1

theorem gLt_sub_iff {a b c : G} : a <ᵍ b -ᵍ c ↔ a +ᵍ c <ᵍ b := by
  constructor
  · intro h
    have h1 := gAdd_lt_add_right c h
    rw [gSub_add_cancel] at h1
    exact h1
  · intro h
    have h1 : (a +ᵍ c) -ᵍ c <ᵍ b -ᵍ c := gSub_lt_sub_right c h
    rw [gAdd_sub_cancel] at h1
    exact h1

theorem gSub_lt_iff {a b c : G} : a -ᵍ c <ᵍ b ↔ a <ᵍ b +ᵍ c := by
  constructor
  · intro h
    have h1 := gAdd_lt_add_right c h
    rw [gSub_add_cancel] at h1
    exact h1
  · intro h
    have h1 : a -ᵍ c <ᵍ (b +ᵍ c) -ᵍ c := gSub_lt_sub_right c h
    rw [gAdd_sub_cancel] at h1
    exact h1

theorem gSub_le_iff {a b c : G} : a -ᵍ c ≤ᵍ b ↔ a ≤ᵍ b +ᵍ c := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (gSub_lt_iff.mp h)
    · rw [← h, gSub_add_cancel]; exact Or.inr rfl
  · intro h
    rcases h with h | h
    · exact Or.inl (gSub_lt_iff.mpr h)
    · rw [h, gAdd_sub_cancel]; exact Or.inr rfl

theorem gLe_sub_iff {a b c : G} : a ≤ᵍ b -ᵍ c ↔ a +ᵍ c ≤ᵍ b := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (gLt_sub_iff.mp h)
    · rw [h, gSub_add_cancel]; exact Or.inr rfl
  · intro h
    rcases h with h | h
    · exact Or.inl (gLt_sub_iff.mpr h)
    · rw [← h, gAdd_sub_cancel]; exact Or.inr rfl

end GroupLemmas

/-! ## Part 2: Subset Sums, Superincreasing Lists, and the Main Constructive Theorem -/

section MainTheorem

open Classical

variable {G : Type} [DivOrdAbGroup G]

local infixl:65 " +ᵍ " => gAdd
local infixl:65 " -ᵍ " => gSub
local prefix:75 "-ᵍ" => gNeg
local infix:50 " <ᵍ " => gLt
local infix:50 " ≤ᵍ " => gLe

noncomputable def gMin (a b : G) : G := if a ≤ᵍ b then a else b
noncomputable def gMax (a b : G) : G := if a ≤ᵍ b then b else a

theorem gMin_le_left (a b : G) : gMin a b ≤ᵍ a := by
  unfold gMin; split
  · exact gLe_refl a
  · next h => exact Or.inl (gNot_le_iff_lt.mp h)

theorem gMin_le_right (a b : G) : gMin a b ≤ᵍ b := by
  unfold gMin; split
  · next h => exact h
  · exact gLe_refl b

theorem gMin_eq_left_or_right (a b : G) : gMin a b = a ∨ gMin a b = b := by
  unfold gMin; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gLt_min {a b c : G} (h1 : c <ᵍ a) (h2 : c <ᵍ b) : c <ᵍ gMin a b := by
  unfold gMin; split
  · exact h1
  · exact h2

theorem gLe_max_left (a b : G) : a ≤ᵍ gMax a b := by
  unfold gMax; split
  · next h => exact h
  · exact gLe_refl a

theorem gLe_max_right (a b : G) : b ≤ᵍ gMax a b := by
  unfold gMax; split
  · exact gLe_refl b
  · next h => exact Or.inl (gNot_le_iff_lt.mp h)

theorem gMax_le {a b c : G} (h1 : a ≤ᵍ c) (h2 : b ≤ᵍ c) : gMax a b ≤ᵍ c := by
  unfold gMax; split
  · exact h2
  · exact h1

def listSum : List G → G
  | [] => gZero
  | x :: xs => x +ᵍ listSum xs

theorem listSum_append (l₁ l₂ : List G) : listSum (l₁ ++ l₂) = listSum l₁ +ᵍ listSum l₂ := by
  induction l₁ with
  | nil => simp [listSum, gZero_add]
  | cons x xs ih => simp [listSum, ih, gAdd_assoc]

theorem listSum_reverse (l : List G) : listSum l.reverse = listSum l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, listSum_append, listSum, ih, gAdd_zero, gAdd_comm]

theorem listSum_nonneg {l : List G} (h : ∀ x ∈ l, gZero ≤ᵍ x) : gZero ≤ᵍ listSum l := by
  induction l with
  | nil => exact gLe_refl gZero
  | cons x xs ih =>
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    have hadd := gAdd_le_add hx hxs
    rw [gZero_add] at hadd
    exact hadd

def IsSubsetSum (x : G) (L : List G) : Prop :=
  ∃ sub : List G, sub.Sublist L ∧ listSum sub = x

theorem isSubsetSum_zero (L : List G) : IsSubsetSum gZero L :=
  ⟨[], List.nil_sublist L, rfl⟩

theorem isSubsetSum_cons_of_tail {x t : G} {ts : List G} (h : IsSubsetSum x ts) :
    IsSubsetSum x (t :: ts) := by
  rcases h with ⟨sub, hsub, hsum⟩
  exact ⟨sub, List.Sublist.cons t hsub, hsum⟩

theorem isSubsetSum_cons_add {x t : G} {ts : List G} (h : IsSubsetSum x ts) :
    IsSubsetSum (t +ᵍ x) (t :: ts) := by
  rcases h with ⟨sub, hsub, hsum⟩
  exact ⟨t :: sub, List.Sublist.cons_cons t hsub, by simp [listSum, hsum]⟩

theorem isSubsetSum_reverse {x : G} {L : List G} (h : IsSubsetSum x L) :
    IsSubsetSum x L.reverse := by
  rcases h with ⟨sub, hsub, hsum⟩
  refine ⟨sub.reverse, List.Sublist.reverse hsub, ?_⟩
  rw [listSum_reverse, hsum]

/-- Descending superincreasing list: each head is strictly greater than the sum of its tail. -/
def SuperincreasingDesc : List G → Prop
  | [] => True
  | t :: ts => SuperincreasingDesc ts ∧ listSum ts <ᵍ t

theorem superincreasingDesc_pos {T : List G} (hT : SuperincreasingDesc T) :
    ∀ t ∈ T, gZero <ᵍ t := by
  induction T with
  | nil => intro t ht; cases ht
  | cons x xs ih =>
    rcases hT with ⟨hxs, hsum⟩
    have hpos_xs := ih hxs
    have hnonneg : gZero ≤ᵍ listSum xs := listSum_nonneg (fun y hy => Or.inl (hpos_xs y hy))
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact gLt_of_le_of_lt hnonneg hsum
    · exact hpos_xs t hmem

theorem superincreasingDesc_mem_lt_head {x : G} {xs : List G} (h : SuperincreasingDesc (x :: xs)) :
    ∀ y ∈ xs, y <ᵍ x := by
  rcases h with ⟨hxs, hsum⟩
  have hpos := superincreasingDesc_pos hxs
  intro y hy
  have hle : y ≤ᵍ listSum xs := by
    clear hsum hxs
    induction xs with
    | nil => cases hy
    | cons a as iha =>
      rcases List.mem_cons.mp hy with rfl | hmem
      · have hnn := listSum_nonneg (fun z hz => Or.inl (hpos z (List.Mem.tail _ hz)))
        have h1 := gAdd_le_add_left y hnn
        rw [gAdd_zero] at h1
        exact h1
      · have hle_as := iha (fun z hz => hpos z (List.Mem.tail _ hz)) hmem
        have ha : gZero ≤ᵍ a := Or.inl (hpos a (List.Mem.head _))
        have h1 := gAdd_le_add ha hle_as
        rw [gZero_add] at h1
        exact h1
  exact gLt_of_le_of_lt hle hsum

theorem superincreasingDesc_nodup {T : List G} (hT : SuperincreasingDesc T) : T.Nodup := by
  induction T with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hnotmem : x ∉ xs := fun hmem =>
      gLt_irrefl x (superincreasingDesc_mem_lt_head hT x hmem)
    exact List.nodup_cons.mpr ⟨hnotmem, ih hT.1⟩

theorem superincreasingDesc_filter_lt {T : List G} (hT : SuperincreasingDesc T) :
    ∀ t ∈ T, listSum (T.filter (fun u => decide (u <ᵍ t))) <ᵍ t := by
  induction T with
  | nil => intro t ht; cases ht
  | cons x xs ih =>
    intro t ht
    have hlt_all := superincreasingDesc_mem_lt_head hT
    rcases List.mem_cons.mp ht with rfl | hmem
    · have hfilt : (t :: xs).filter (fun u => decide (u <ᵍ t)) = xs := by
        simp only [List.filter_cons]
        have hx : decide (t <ᵍ t) = false := decide_eq_false (gLt_irrefl t)
        rw [hx]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hkeep : ∀ y ∈ xs, decide (y <ᵍ t) = true :=
          fun y hy => decide_eq_true (hlt_all y hy)
        clear ih hT hlt_all hx ht
        induction xs with
        | nil => rfl
        | cons a as iha =>
          simp only [List.filter_cons, hkeep a (List.Mem.head _), ↓reduceIte]
          exact congrArg (List.cons a) (iha (fun y hy => hkeep y (List.Mem.tail _ hy)))
      rw [hfilt]
      exact hT.2
    · have htx : t <ᵍ x := hlt_all t hmem
      have hx : decide (x <ᵍ t) = false := decide_eq_false (gLt_asymm htx)
      simp only [List.filter_cons, hx]
      exact ih hT.1 t hmem

theorem filter_reverse_sum (T : List G) (p : G → Bool) :
    listSum (T.reverse.filter p) = listSum (T.filter p) := by
  rw [List.filter_reverse, listSum_reverse]

/-- Deduplication of a list using classical equality. -/
noncomputable def dedup : List G → List G
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

omit [DivOrdAbGroup G] in
theorem mem_dedup {x : G} {l : List G} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    simp only [dedup]
    split
    · next h =>
      rw [ih]
      constructor
      · intro hx; exact List.Mem.tail _ hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact hx
    · next h =>
      simp only [List.mem_cons, ih]

omit [DivOrdAbGroup G] in
theorem length_dedup_le (l : List G) : (dedup l).length ≤ l.length := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    simp only [dedup, List.length_cons]
    split
    · omega
    · simp only [List.length_cons]; omega

omit [DivOrdAbGroup G] in
theorem length_dedup_append_lt {w : G} {l₁ l₂ : List G} (h1 : w ∈ l₁) (h2 : w ∈ l₂) :
    (dedup (l₁ ++ l₂)).length < l₁.length + l₂.length := by
  induction l₁ with
  | nil => cases h1
  | cons a as ih =>
    simp only [List.cons_append, dedup, List.length_cons]
    rcases List.mem_cons.mp h1 with rfl | hmem
    · have hmem2 : w ∈ as ++ l₂ := List.mem_append_right as h2
      split
      · have hle := length_dedup_le (as ++ l₂)
        rw [List.length_append] at hle
        omega
      · next hn => exact False.elim (hn hmem2)
    · have ih' := ih hmem
      split
      · omega
      · simp only [List.length_cons]; omega

omit [DivOrdAbGroup G] in
theorem filter_partition_length (l : List G) (p : G → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- Maximum of a list of non-negative elements (0 for empty list). -/
noncomputable def listMax : List G → G
  | [] => gZero
  | x :: xs => gMax x (listMax xs)

theorem listMax_nonneg {X : List G} : gZero ≤ᵍ listMax X := by
  induction X with
  | nil => exact gLe_refl gZero
  | cons x xs ih => exact gLe_trans ih (gLe_max_right x (listMax xs))

theorem le_listMax {x : G} {X : List G} (hx : x ∈ X) : x ≤ᵍ listMax X := by
  induction X with
  | nil => cases hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact gLe_max_left x (listMax as)
    · exact gLe_trans (ih hmem) (gLe_max_right a (listMax as))

theorem listMax_le {b : G} {X : List G} (hb : gZero ≤ᵍ b) (h : ∀ x ∈ X, x ≤ᵍ b) :
    listMax X ≤ᵍ b := by
  induction X with
  | nil => exact hb
  | cons a as ih =>
    exact gMax_le (h a (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem listMax_mem_of_nonempty {X : List G} (hne : X ≠ []) (hnn : ∀ x ∈ X, gZero ≤ᵍ x) :
    listMax X ∈ X := by
  induction X with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [listMax]
      unfold gMax
      have ha : gZero ≤ᵍ a := hnn a (List.Mem.head _)
      split
      · next hle =>
        have heq : a = gZero := gLe_antisymm hle ha
        rw [← heq]
        exact List.Mem.head _
      · exact List.Mem.head _
    | cons b bs =>
      have hmem := ih (List.cons_ne_nil b bs) (fun y hy => hnn y (List.Mem.tail _ hy))
      change gMax a (listMax (b :: bs)) ∈ a :: b :: bs
      unfold gMax
      split
      · exact List.Mem.tail _ hmem
      · exact List.Mem.head _

/-- Minimum of a nonempty list. -/
noncomputable def listMin (a : G) : List G → G
  | [] => a
  | b :: bs => gMin a (listMin b bs)

theorem listMin_mem (a : G) (l : List G) : listMin a l ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.Mem.head _
  | cons b bs ih =>
    simp only [listMin]
    rcases gMin_eq_left_or_right a (listMin b bs) with h | h
    · rw [h]; exact List.Mem.head _
    · rw [h]; exact List.Mem.tail _ (ih b)

theorem listMin_le (a : G) (l : List G) : ∀ x ∈ a :: l, listMin a l ≤ᵍ x := by
  induction l generalizing a with
  | nil =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact gLe_refl x
    · cases hmem
  | cons b bs ih =>
    intro x hx
    simp only [listMin]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact gMin_le_left x (listMin b bs)
    · exact gLe_trans (gMin_le_right a (listMin b bs)) (ih b x hmem)

theorem lt_listMin {c a : G} {l : List G} (h : ∀ x ∈ a :: l, c <ᵍ x) : c <ᵍ listMin a l := by
  have hmem := listMin_mem a l
  exact h (listMin a l) hmem

/-- Repeated halving: powHalf M k = M / 2^k. -/
def powHalf (M : G) : Nat → G
  | 0 => M
  | k + 1 => gHalf (powHalf M k)

theorem powHalf_succ_eq (M : G) (k : Nat) : powHalf (gHalf M) k = powHalf M (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [powHalf, ih]

theorem powHalf_pos {M : G} (hM : gZero <ᵍ M) (k : Nat) : gZero <ᵍ powHalf M k := by
  induction k with
  | zero => exact hM
  | succ k ih => exact gHalf_pos ih

theorem powHalf_succ_lt {M : G} (hM : gZero <ᵍ M) (k : Nat) : powHalf M (k + 1) <ᵍ powHalf M k :=
  gHalf_lt_self (powHalf_pos hM k)

theorem powHalf_strict_anti {M : G} (hM : gZero <ᵍ M) {i j : Nat} (hij : i < j) :
    powHalf M j <ᵍ powHalf M i := by
  induction hij with
  | refl => exact powHalf_succ_lt hM i
  | step _ ih => exact gLt_trans (powHalf_succ_lt hM _) ih

theorem powHalf_inj {M : G} (hM : gZero <ᵍ M) {i j : Nat} (heq : powHalf M i = powHalf M j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq' | hgt
  · exact False.elim (gLt_ne (powHalf_strict_anti hM hlt) heq.symm)
  · exact heq'
  · exact False.elim (gLt_ne (powHalf_strict_anti hM hgt) heq)

omit [DivOrdAbGroup G] in
theorem filter_eq_self_of_forall {α : Type} (p : α → Bool) (l : List α) (h : ∀ x ∈ l, p x = true) :
    l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, h a (List.Mem.head _)]
    exact congrArg (List.cons a) (ih (fun x hx => h x (List.Mem.tail _ hx)))

omit [DivOrdAbGroup G] in
theorem length_filter_ne_inj {f : Nat → G} (hf : ∀ i j, f i = f j → i = j) (a : G) :
    ∀ (S : List Nat), S.Nodup → S.length ≤ (S.filter (fun i => decide (f i ≠ a))).length + 1 := by
  intro S hnd
  induction S with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
    simp only [List.filter_cons, List.length_cons]
    by_cases hfx : f x = a
    · have hd : decide (f x ≠ a) = false := decide_eq_false (fun h => h hfx)
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hall : xs.filter (fun i => decide (f i ≠ a)) = xs := by
        apply filter_eq_self_of_forall
        intro y hy
        have hyne : y ≠ x := fun heq => hxnot (heq ▸ hy)
        have hfy : f y ≠ a := fun h => hyne (hf y x (h.trans hfx.symm))
        exact decide_eq_true hfy
      rw [hall]
      omega
    · have hd : decide (f x ≠ a) = true := decide_eq_true hfx
      rw [hd]
      simp only [↓reduceIte, List.length_cons]
      have := ih hxs
      omega

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rcases List.nodup_cons.mp h with ⟨hx, hxs⟩
    simp only [List.filter_cons]
    cases p x
    · exact ih hxs
    · refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
      intro hmem
      exact hx (List.mem_filter.mp hmem).1

omit [DivOrdAbGroup G] in
theorem pigeonhole_inj {f : Nat → G} (hf : ∀ i j, f i = f j → i = j) :
    ∀ (X : List G) (S : List Nat), S.Nodup → X.length < S.length → ∃ i ∈ S, f i ∉ X := by
  intro X
  induction X with
  | nil =>
    intro S _ hlen
    cases S with
    | nil => simp at hlen
    | cons x xs => exact ⟨x, List.Mem.head _, by simp⟩
  | cons a as ih =>
    intro S hnd hlen
    let S' := S.filter (fun i => decide (f i ≠ a))
    have hnd' : S'.Nodup := nodup_filter _ hnd
    have hle : S.length ≤ S'.length + 1 := length_filter_ne_inj hf a S hnd
    have hlen' : as.length < S'.length := by simp only [List.length_cons] at hlen; omega
    rcases ih S' hnd' hlen' with ⟨i, hiS', hiNotAs⟩
    have hiPair := List.mem_filter.mp hiS'
    refine ⟨i, hiPair.1, ?_⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hne : f i ≠ f i := of_decide_eq_true hiPair.2
      exact hne rfl
    · exact hiNotAs hmem'

def rangeSucc : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: rangeSucc n

theorem rangeSucc_length (n : Nat) : (rangeSucc n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rangeSucc, ih]

theorem rangeSucc_mem {n i : Nat} : i ∈ rangeSucc n ↔ 1 ≤ i ∧ i ≤ n := by
  induction n with
  | zero =>
    simp only [rangeSucc, List.not_mem_nil, false_iff]
    omega
  | succ n ih =>
    simp only [rangeSucc, List.mem_cons, ih]
    omega

theorem rangeSucc_nodup (n : Nat) : (rangeSucc n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    have := rangeSucc_mem.mp hmem
    omega

theorem exists_powHalf_not_mem (X : List G) {M : G} (hM : gZero <ᵍ M) :
    ∃ k : Nat, powHalf M (k + 1) ∉ X := by
  let S := rangeSucc (X.length + 1)
  have hnd : S.Nodup := rangeSucc_nodup (X.length + 1)
  have hlen : X.length < S.length := by rw [rangeSucc_length]; omega
  rcases pigeonhole_inj (fun _ _ => powHalf_inj hM) X S hnd hlen with ⟨i, hiS, hiNot⟩
  have hge : 1 ≤ i := (rangeSucc_mem.mp hiS).1
  have hsub : i - 1 + 1 = i := by omega
  exact ⟨i - 1, hsub ▸ hiNot⟩

/-- Core inductive theorem: every finite set X ⊆ [0, ∞) containing 0 can be covered by a
    superincreasing list T with sum(T) < max(X) + ε. -/
theorem exists_superincreasing_cover_bound :
    ∀ (N : Nat) (X : List G),
      X.length ≤ N →
      gZero ∈ X →
      (∀ x ∈ X, gZero ≤ᵍ x) →
      ∀ (ε : G), gZero <ᵍ ε →
      ∃ T : List G,
        SuperincreasingDesc T ∧
        (∀ x ∈ X, IsSubsetSum x T) ∧
        listSum T <ᵍ listMax X +ᵍ ε := by
  intro N
  induction N with
  | zero =>
    intro X hlen h0 _ _ _
    cases X with
    | nil => cases h0
    | cons _ _ => simp at hlen
  | succ N ihN =>
    -- First prove the inner induction on halving depth k for lists X with X.length ≤ N + 1 and 0 < listMax X
    have hInner :
        ∀ (k : Nat) (X : List G),
          X.length ≤ N + 1 →
          gZero ∈ X →
          (∀ x ∈ X, gZero ≤ᵍ x) →
          gZero <ᵍ listMax X →
          powHalf (listMax X) (k + 1) ∉ X →
          ∀ (ε : G), gZero <ᵍ ε →
          ∃ T : List G,
            SuperincreasingDesc T ∧
            (∀ x ∈ X, IsSubsetSum x T) ∧
            listSum T <ᵍ listMax X +ᵍ ε := by
      -- Helper for Case 1: when half (listMax X) ∉ X
      have hCase1 :
          ∀ (X : List G),
            X.length ≤ N + 1 →
            gZero ∈ X →
            (∀ x ∈ X, gZero ≤ᵍ x) →
            gZero <ᵍ listMax X →
            gHalf (listMax X) ∉ X →
            ∀ (ε : G), gZero <ᵍ ε →
            ∃ T : List G,
              SuperincreasingDesc T ∧
              (∀ x ∈ X, IsSubsetSum x T) ∧
              listSum T <ᵍ listMax X +ᵍ ε := by
        intro X hlen h0 hnn hMpos hHalfNotMem ε hε
        let M := listMax X
        let halfM := gHalf M
        let X0 := X.filter (fun x => decide (x ≤ᵍ halfM))
        let X1 := X.filter (fun x => !decide (x ≤ᵍ halfM))
        have hX0_mem : ∀ x, x ∈ X0 ↔ x ∈ X ∧ x ≤ᵍ halfM := by
          intro x; simp [X0, List.mem_filter]
        have hX1_mem : ∀ x, x ∈ X1 ↔ x ∈ X ∧ halfM <ᵍ x := by
          intro x; simp [X1, List.mem_filter, gNot_le_iff_lt]
        have h0_in_X0 : gZero ∈ X0 := (hX0_mem gZero).mpr ⟨h0, Or.inl (gHalf_pos hMpos)⟩
        have hX0_ne : X0 ≠ [] := fun h => by rw [h] at h0_in_X0; cases h0_in_X0
        have hM_mem : M ∈ X := listMax_mem_of_nonempty (fun h => by rw [h] at h0; cases h0) hnn
        have hM_in_X1 : M ∈ X1 := (hX1_mem M).mpr ⟨hM_mem, gHalf_lt_self hMpos⟩
        have hX1_ne : X1 ≠ [] := fun h => by rw [h] at hM_in_X1; cases hM_in_X1
        -- y = max(X0), z = min(X1)
        let y := listMax X0
        have hy_mem_X0 : y ∈ X0 := listMax_mem_of_nonempty hX0_ne (fun x hx => hnn x ((hX0_mem x).mp hx).1)
        have hy_mem_X : y ∈ X := ((hX0_mem y).mp hy_mem_X0).1
        have hy_le_half : y ≤ᵍ halfM := ((hX0_mem y).mp hy_mem_X0).2
        have hy_lt_half : y <ᵍ halfM := by
          rcases hy_le_half with hlt | heq
          · exact hlt
          · have hmem : halfM ∈ X := heq ▸ hy_mem_X
            exact False.elim (hHalfNotMem hmem)
        -- Extract head and tail of X1 to compute z = min(X1)
        cases hX1_eq : X1 with
        | nil => exact False.elim (hX1_ne hX1_eq)
        | cons x1h x1t =>
          let z := listMin x1h x1t
          have hz_mem_X1 : z ∈ X1 := by rw [hX1_eq]; exact listMin_mem x1h x1t
          have hz_gt_half : halfM <ᵍ z := ((hX1_mem z).mp hz_mem_X1).2
          have hz_le_all : ∀ x ∈ X1, z ≤ᵍ x := by
            intro x hx; rw [hX1_eq] at hx; exact listMin_le x1h x1t x hx
          -- Choose t = min(z, M - y)
          let t := gMin z (M -ᵍ y)
          have hMy_gt_half : halfM <ᵍ M -ᵍ y := by
            rw [gLt_sub_iff]
            have h1 := gAdd_lt_add_left halfM hy_lt_half
            rw [gHalf_add_half] at h1
            exact h1
          have ht_gt_half : halfM <ᵍ t := gLt_min hz_gt_half hMy_gt_half
          have ht_le_z : t ≤ᵍ z := gMin_le_left z (M -ᵍ y)
          have ht_le_My : t ≤ᵍ M -ᵍ y := gMin_le_right z (M -ᵍ y)
          have h2t_gt_M : M <ᵍ t +ᵍ t := by
            have h1 := gAdd_lt_add ht_gt_half ht_gt_half
            rw [gHalf_add_half] at h1
            exact h1
          -- Define X' = dedup (X0 ++ X1.map (· - t))
          let X1s := X1.map (fun x => x -ᵍ t)
          let X' := dedup (X0 ++ X1s)
          have hX'_mem : ∀ u, u ∈ X' ↔ u ∈ X0 ∨ u ∈ X1s := by
            intro u; rw [mem_dedup, List.mem_append]
          -- Show 0 ∈ X'
          have h0_in_X' : gZero ∈ X' := (hX'_mem gZero).mpr (Or.inl h0_in_X0)
          -- Show all elements of X' are ≥ 0
          have hX'_nn : ∀ u ∈ X', gZero ≤ᵍ u := by
            intro u hu
            rcases (hX'_mem u).mp hu with h0u | h1u
            · exact hnn u ((hX0_mem u).mp h0u).1
            · rcases List.mem_map.mp h1u with ⟨x, hx1, rfl⟩
              exact gSub_nonneg_iff.mpr (gLe_trans ht_le_z (hz_le_all x hx1))
          -- Show X'.length < X.length, hence X'.length ≤ N
          have hOverlap : ∃ w, w ∈ X0 ∧ w ∈ X1s := by
            rcases gMin_eq_left_or_right z (M -ᵍ y) with htz | htMy
            · refine ⟨gZero, h0_in_X0, List.mem_map.mpr ⟨z, hz_mem_X1, ?_⟩⟩
              change z -ᵍ t = gZero
              dsimp only [t]
              rw [htz, gSub_self]
            · refine ⟨y, hy_mem_X0, List.mem_map.mpr ⟨M, hM_in_X1, ?_⟩⟩
              change M -ᵍ t = y
              dsimp only [t]
              rw [htMy]
              unfold gSub
              rw [gNeg_add_rev, gNeg_neg, ← gAdd_assoc, gAdd_neg, gZero_add]
          rcases hOverlap with ⟨w, hw0, hw1⟩
          have hX'_lt : X'.length < X.length := by
            have h1 : X'.length < X0.length + X1s.length := length_dedup_append_lt hw0 hw1
            have h2 : X1s.length = X1.length := List.length_map _
            have h3 : X0.length + X1.length = X.length :=
              filter_partition_length X (fun x => decide (x ≤ᵍ halfM))
            omega
          have hX'_len : X'.length ≤ N := by omega
          -- Show listMax X' ≤ M - t
          have hMt_nonneg : gZero ≤ᵍ M -ᵍ t :=
            gSub_nonneg_iff.mpr (gLe_trans ht_le_z (hz_le_all M hM_in_X1))
          have hX'_max_le : listMax X' ≤ᵍ M -ᵍ t := by
            apply listMax_le hMt_nonneg
            intro u hu
            rcases (hX'_mem u).mp hu with h0u | h1u
            · have huy : u ≤ᵍ y := le_listMax h0u
              have hyMt : y ≤ᵍ M -ᵍ t := by
                rw [gLe_sub_iff, gAdd_comm]
                exact gLe_sub_iff.mp ht_le_My
              exact gLe_trans huy hyMt
            · rcases List.mem_map.mp h1u with ⟨x, hx1, rfl⟩
              have hxM : x ≤ᵍ M := le_listMax ((hX1_mem x).mp hx1).1
              exact gSub_le_sub_right t hxM
          -- Choose ε' = min((t + t) - M, ε) > 0
          have hgap_pos : gZero <ᵍ (t +ᵍ t) -ᵍ M := gSub_pos_iff.mpr h2t_gt_M
          let ε' := gMin ((t +ᵍ t) -ᵍ M) ε
          have hε'_pos : gZero <ᵍ ε' := gLt_min hgap_pos hε
          -- Apply outer IH ihN to X' and ε'
          rcases ihN X' hX'_len h0_in_X' hX'_nn ε' hε'_pos with ⟨T', hT'sup, hT'cov, hT'sum⟩
          -- Set T = t :: T'
          refine ⟨t :: T', ?_, ?_, ?_⟩
          · -- SuperincreasingDesc (t :: T')
            refine ⟨hT'sup, ?_⟩
            have h1 : listMax X' +ᵍ ε' ≤ᵍ (M -ᵍ t) +ᵍ ((t +ᵍ t) -ᵍ M) :=
              gAdd_le_add hX'_max_le (gMin_le_left _ _)
            have h2 : (M -ᵍ t) +ᵍ ((t +ᵍ t) -ᵍ M) = t := by
              calc (M -ᵍ t) +ᵍ ((t +ᵍ t) -ᵍ M)
                  = ((t +ᵍ t) -ᵍ M) +ᵍ (M -ᵍ t) := gAdd_comm _ _
                _ = (((t +ᵍ t) -ᵍ M) +ᵍ M) -ᵍ t := by unfold gSub; rw [← gAdd_assoc]
                _ = (t +ᵍ t) -ᵍ t := by rw [gSub_add_cancel]
                _ = t := gAdd_sub_cancel t t
            rw [h2] at h1
            exact gLt_of_lt_of_le hT'sum h1
          · -- Coverage: ∀ x ∈ X, IsSubsetSum x (t :: T')
            intro x hx
            by_cases hle : x ≤ᵍ halfM
            · have hx0 : x ∈ X0 := (hX0_mem x).mpr ⟨hx, hle⟩
              have hx' : x ∈ X' := (hX'_mem x).mpr (Or.inl hx0)
              exact isSubsetSum_cons_of_tail (hT'cov x hx')
            · have hx1 : x ∈ X1 := (hX1_mem x).mpr ⟨hx, gNot_le_iff_lt.mp hle⟩
              have hxs : x -ᵍ t ∈ X1s := List.mem_map.mpr ⟨x, hx1, rfl⟩
              have hx' : x -ᵍ t ∈ X' := (hX'_mem (x -ᵍ t)).mpr (Or.inr hxs)
              have hcov := isSubsetSum_cons_add (t := t) (hT'cov (x -ᵍ t) hx')
              have heq : t +ᵍ (x -ᵍ t) = x := by rw [gAdd_comm, gSub_add_cancel]
              rw [heq] at hcov
              exact hcov
          · -- Sum bound: t + listSum T' < M + ε
            change t +ᵍ listSum T' <ᵍ M +ᵍ ε
            have h1 : listMax X' +ᵍ ε' ≤ᵍ (M -ᵍ t) +ᵍ ε :=
              gAdd_le_add hX'_max_le (gMin_le_right _ _)
            have h2 : listSum T' <ᵍ (M -ᵍ t) +ᵍ ε := gLt_of_lt_of_le hT'sum h1
            have h3 := gAdd_lt_add_left t h2
            have h4 : t +ᵍ ((M -ᵍ t) +ᵍ ε) = M +ᵍ ε := by
              rw [← gAdd_assoc, gAdd_comm t (M -ᵍ t), gSub_add_cancel]
            rw [h4] at h3
            exact h3

      -- Now prove hInner by induction on k
      intro k
      induction k with
      | zero =>
        intro X hlen h0 hnn hMpos hNotMem ε hε
        exact hCase1 X hlen h0 hnn hMpos hNotMem ε hε
      | succ k ihk =>
        intro X hlen h0 hnn hMpos hNotMem ε hε
        let M := listMax X
        let halfM := gHalf M
        by_cases hHalfMem : halfM ∈ X
        · -- Case 2: halfM ∈ X, and powHalf M (k + 2) ∉ X
          let X0 := X.filter (fun x => decide (x ≤ᵍ halfM))
          let X1 := X.filter (fun x => !decide (x ≤ᵍ halfM))
          have hX0_mem : ∀ x, x ∈ X0 ↔ x ∈ X ∧ x ≤ᵍ halfM := by
            intro x; simp [X0, List.mem_filter]
          have hX1_mem : ∀ x, x ∈ X1 ↔ x ∈ X ∧ halfM <ᵍ x := by
            intro x; simp [X1, List.mem_filter, gNot_le_iff_lt]
          have h0_in_X0 : gZero ∈ X0 := (hX0_mem gZero).mpr ⟨h0, Or.inl (gHalf_pos hMpos)⟩
          have hHalf_in_X0 : halfM ∈ X0 := (hX0_mem halfM).mpr ⟨hHalfMem, gLe_refl halfM⟩
          have hM_mem : M ∈ X := listMax_mem_of_nonempty (fun h => by rw [h] at h0; cases h0) hnn
          have hM_in_X1 : M ∈ X1 := (hX1_mem M).mpr ⟨hM_mem, gHalf_lt_self hMpos⟩
          have hX1_ne : X1 ≠ [] := fun h => by rw [h] at hM_in_X1; cases hM_in_X1
          cases hX1_eq : X1 with
          | nil => exact False.elim (hX1_ne hX1_eq)
          | cons x1h x1t =>
            let z := listMin x1h x1t
            have hz_mem_X1 : z ∈ X1 := by rw [hX1_eq]; exact listMin_mem x1h x1t
            have hz_gt_half : halfM <ᵍ z := ((hX1_mem z).mp hz_mem_X1).2
            have hz_le_all : ∀ x ∈ X1, z ≤ᵍ x := by
              intro x hx; rw [hX1_eq] at hx; exact listMin_le x1h x1t x hx
            -- Target = powHalf M (k + 2) ∉ X
            let target := powHalf M (k + 2)
            -- Construct positive bad candidates: { x - halfM - target | x ∈ X1 } ∩ (0, ∞)
            let bad := (X1.map (fun x => (x -ᵍ halfM) -ᵍ target)).filter (fun d => decide (gZero <ᵍ d))
            let η := listMin (gMin (gHalf ε) (z -ᵍ halfM)) bad
            have hη_pos : gZero <ᵍ η := by
              apply lt_listMin
              intro d hd
              rcases List.mem_cons.mp hd with rfl | hbad
              · exact gLt_min (gHalf_pos hε) (gSub_pos_iff.mpr hz_gt_half)
              · exact of_decide_eq_true (List.mem_filter.mp hbad).2
            have hη_le_halfε : η ≤ᵍ gHalf ε :=
              gLe_trans (listMin_le _ _ _ (List.Mem.head _)) (gMin_le_left _ _)
            have hη_le_zhalf : η ≤ᵍ z -ᵍ halfM :=
              gLe_trans (listMin_le _ _ _ (List.Mem.head _)) (gMin_le_right _ _)
            -- Set δ = half η, t = halfM + δ
            let δ := gHalf η
            have hδ_pos : gZero <ᵍ δ := gHalf_pos hη_pos
            have hδ_lt_η : δ <ᵍ η := gHalf_lt_self hη_pos
            have hδ_lt_halfε : δ <ᵍ gHalf ε := gLt_of_lt_of_le hδ_lt_η hη_le_halfε
            have hδ_lt_zhalf : δ <ᵍ z -ᵍ halfM := gLt_of_lt_of_le hδ_lt_η hη_le_zhalf
            let t := halfM +ᵍ δ
            have ht_lt_z : t <ᵍ z := by
              have h1 := gLt_sub_iff.mp hδ_lt_zhalf
              rw [gAdd_comm] at h1
              exact h1
            -- Define X' = dedup (X0 ++ X1.map (· - t))
            let X1s := X1.map (fun x => x -ᵍ t)
            let X' := dedup (X0 ++ X1s)
            have hX'_mem : ∀ u, u ∈ X' ↔ u ∈ X0 ∨ u ∈ X1s := by
              intro u; rw [mem_dedup, List.mem_append]
            have h0_in_X' : gZero ∈ X' := (hX'_mem gZero).mpr (Or.inl h0_in_X0)
            have hX'_nn : ∀ u ∈ X', gZero ≤ᵍ u := by
              intro u hu
              rcases (hX'_mem u).mp hu with h0u | h1u
              · exact hnn u ((hX0_mem u).mp h0u).1
              · rcases List.mem_map.mp h1u with ⟨x, hx1, rfl⟩
                exact gSub_nonneg_iff.mpr (Or.inl (gLt_of_lt_of_le ht_lt_z (hz_le_all x hx1)))
            -- Length: X'.length ≤ X.length ≤ N + 1
            have hX'_len : X'.length ≤ N + 1 := by
              have h1 : X'.length ≤ (X0 ++ X1s).length := length_dedup_le _
              rw [List.length_append, List.length_map] at h1
              have h2 : X0.length + X1.length = X.length :=
                filter_partition_length X (fun x => decide (x ≤ᵍ halfM))
              omega
            -- Exact maximum: listMax X' = halfM
            have hX'_max : listMax X' = halfM := by
              apply gLe_antisymm
              · apply listMax_le (Or.inl (gHalf_pos hMpos))
                intro u hu
                rcases (hX'_mem u).mp hu with h0u | h1u
                · exact ((hX0_mem u).mp h0u).2
                · rcases List.mem_map.mp h1u with ⟨x, hx1, rfl⟩
                  have hxM : x ≤ᵍ M := le_listMax ((hX1_mem x).mp hx1).1
                  have h1 : x -ᵍ t ≤ᵍ M -ᵍ t := gSub_le_sub_right t hxM
                  have h2 : M -ᵍ t <ᵍ halfM := by
                    rw [gSub_lt_iff]
                    have h3 := gAdd_lt_add_left halfM hδ_pos
                    rw [gAdd_zero] at h3
                    have h4 := gAdd_lt_add_left halfM h3
                    rw [gHalf_add_half] at h4
                    have h5 : halfM +ᵍ (halfM +ᵍ δ) = halfM +ᵍ t := rfl
                    rw [h5] at h4
                    exact h4
                  exact Or.inl (gLt_of_le_of_lt h1 h2)
              · exact le_listMax ((hX'_mem halfM).mpr (Or.inl hHalf_in_X0))
            -- Show target = powHalf (listMax X') (k + 1) ∉ X'
            have hTargetNotMem : powHalf (listMax X') (k + 1) ∉ X' := by
              rw [hX'_max, powHalf_succ_eq]
              intro hmem
              rcases (hX'_mem target).mp hmem with h0t | h1t
              · exact hNotMem ((hX0_mem target).mp h0t).1
              · rcases List.mem_map.mp h1t with ⟨x, hx1, heq⟩
                -- x - (halfM + δ) = target => (x - halfM) - target = δ
                have hδeq : (x -ᵍ halfM) -ᵍ target = δ := by
                  have h1 : x = target +ᵍ (halfM +ᵍ δ) := by
                    rw [← heq, gSub_add_cancel]
                  rw [h1]
                  calc ((target +ᵍ (halfM +ᵍ δ)) -ᵍ halfM) -ᵍ target
                      = ((target +ᵍ (δ +ᵍ halfM)) -ᵍ halfM) -ᵍ target := by rw [gAdd_comm halfM δ]
                    _ = (((target +ᵍ δ) +ᵍ halfM) -ᵍ halfM) -ᵍ target := by rw [gAdd_assoc]
                    _ = (target +ᵍ δ) -ᵍ target := by rw [gAdd_sub_cancel]
                    _ = (δ +ᵍ target) -ᵍ target := by rw [gAdd_comm]
                    _ = δ := gAdd_sub_cancel δ target
                have hd_in_bad : δ ∈ bad := by
                  rw [← hδeq]
                  exact List.mem_filter.mpr
                    ⟨List.mem_map.mpr ⟨x, hx1, rfl⟩, decide_eq_true (hδeq.symm ▸ hδ_pos)⟩
                have hη_le_δ : η ≤ᵍ δ := listMin_le _ _ δ (List.Mem.tail _ hd_in_bad)
                exact gLt_irrefl δ (gLt_of_lt_of_le hδ_lt_η hη_le_δ)
            -- Apply inner IH ihk to X' and ε' = δ
            have hM'_pos : gZero <ᵍ listMax X' := by rw [hX'_max]; exact gHalf_pos hMpos
            rcases ihk X' hX'_len h0_in_X' hX'_nn hM'_pos hTargetNotMem δ hδ_pos with
              ⟨T', hT'sup, hT'cov, hT'sum⟩
            rw [hX'_max] at hT'sum
            -- Set T = t :: T'
            refine ⟨t :: T', ?_, ?_, ?_⟩
            · exact ⟨hT'sup, hT'sum⟩
            · intro x hx
              by_cases hle : x ≤ᵍ halfM
              · exact isSubsetSum_cons_of_tail (hT'cov x ((hX'_mem x).mpr (Or.inl ((hX0_mem x).mpr ⟨hx, hle⟩))))
              · have hx1 : x ∈ X1 := (hX1_mem x).mpr ⟨hx, gNot_le_iff_lt.mp hle⟩
                have hx' : x -ᵍ t ∈ X' := (hX'_mem (x -ᵍ t)).mpr (Or.inr (List.mem_map.mpr ⟨x, hx1, rfl⟩))
                have hcov := isSubsetSum_cons_add (t := t) (hT'cov (x -ᵍ t) hx')
                have heq : t +ᵍ (x -ᵍ t) = x := by rw [gAdd_comm, gSub_add_cancel]
                rw [heq] at hcov
                exact hcov
            · change t +ᵍ listSum T' <ᵍ M +ᵍ ε
              have h1 : t +ᵍ listSum T' <ᵍ t +ᵍ t := gAdd_lt_add_left t hT'sum
              have h2 : t +ᵍ t = M +ᵍ (δ +ᵍ δ) := by
                calc (halfM +ᵍ δ) +ᵍ (halfM +ᵍ δ)
                    = halfM +ᵍ (δ +ᵍ (halfM +ᵍ δ)) := gAdd_assoc _ _ _
                  _ = halfM +ᵍ ((halfM +ᵍ δ) +ᵍ δ) := by rw [gAdd_comm δ (halfM +ᵍ δ)]
                  _ = halfM +ᵍ (halfM +ᵍ (δ +ᵍ δ)) := by rw [gAdd_assoc]
                  _ = (halfM +ᵍ halfM) +ᵍ (δ +ᵍ δ) := by rw [← gAdd_assoc]
                  _ = M +ᵍ (δ +ᵍ δ) := by rw [gHalf_add_half]
              have h3 : δ +ᵍ δ <ᵍ ε := by
                have hlt := gAdd_lt_add hδ_lt_halfε hδ_lt_halfε
                rw [gHalf_add_half ε] at hlt
                exact hlt
              rw [h2] at h1
              exact gLt_trans h1 (gAdd_lt_add_left M h3)
        · -- Case 1: halfM ∉ X
          exact hCase1 X hlen h0 hnn hMpos hHalfMem ε hε

    -- Finish the outer inductive step for X with X.length ≤ N + 1
    intro X hlen h0 hnn ε hε
    rcases DivOrdAbGroup.lt_trichotomy gZero (listMax X) with hMpos | hMzero | hMneg
    · rcases exists_powHalf_not_mem X hMpos with ⟨k, hk⟩
      exact hInner k X hlen h0 hnn hMpos hk ε hε
    · -- listMax X = 0, so every x ∈ X is 0; take T = []
      refine ⟨[], trivial, ?_, ?_⟩
      · intro x hx
        have hle : x ≤ᵍ gZero := hMzero ▸ le_listMax hx
        have hge : gZero ≤ᵍ x := hnn x hx
        have heq : x = gZero := gLe_antisymm hle hge
        rw [heq]
        exact isSubsetSum_zero []
      · change gZero <ᵍ listMax X +ᵍ ε
        rw [← hMzero, gZero_add]
        exact hε
    · exact False.elim (gLt_irrefl gZero (gLt_of_le_of_lt listMax_nonneg hMneg))

/-- Build the explicit list of all subset sums of S. -/
def subsetSumsList : List G → List G
  | [] => [gZero]
  | s :: ss =>
    let rest := subsetSumsList ss
    rest ++ rest.map (fun x => s +ᵍ x)

theorem mem_subsetSumsList_iff (S : List G) (x : G) :
    x ∈ subsetSumsList S ↔ IsSubsetSum x S := by
  induction S generalizing x with
  | nil =>
    simp only [subsetSumsList, List.mem_singleton, IsSubsetSum]
    constructor
    · intro h; rw [h]; exact ⟨[], List.Sublist.slnil, rfl⟩
    · rintro ⟨sub, hsub, rfl⟩
      cases hsub
      rfl
  | cons s ss ih =>
    simp only [subsetSumsList, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact isSubsetSum_cons_of_tail h
      · exact isSubsetSum_cons_add hy
    · rintro ⟨sub, hsub, rfl⟩
      cases hsub with
      | cons _ hsub' => exact Or.inl ⟨sub, hsub', rfl⟩
      | cons_cons _ hsub' =>
        right
        exact ⟨listSum _, ⟨_, hsub', rfl⟩, rfl⟩

theorem zero_mem_subsetSumsList (S : List G) : gZero ∈ subsetSumsList S :=
  (mem_subsetSumsList_iff S gZero).mpr (isSubsetSum_zero S)

theorem subsetSumsList_nonneg {S : List G} (hS : ∀ s ∈ S, gZero <ᵍ s) :
    ∀ x ∈ subsetSumsList S, gZero ≤ᵍ x := by
  intro x hx
  rcases (mem_subsetSumsList_iff S x).mp hx with ⟨sub, hsub, rfl⟩
  exact listSum_nonneg (fun y hy => Or.inl (hS y (List.Sublist.subset hsub hy)))

theorem nodup_append {α : Type} {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hdisj : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a as ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha, has⟩
    refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx => hdisj x (List.Mem.tail _ hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1' | h2'
    · exact ha h1'
    · exact hdisj a (List.Mem.head _) h2'

theorem nodup_reverse_of_nodup {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp h with ⟨ha, has⟩
    rw [List.reverse_cons]
    refine nodup_append (ih has) (List.nodup_cons.mpr ⟨(fun hm => by cases hm), List.nodup_nil⟩) ?_
    intro x hx hmem
    rcases List.mem_cons.mp hmem with rfl | hnil
    · exact ha (List.mem_reverse.mp hx)
    · cases hnil

/-- General resolution of Problem 4 in any 2-divisible linearly ordered abelian group G. -/
theorem hearn_subset_sums_general (S : List G) (hS : ∀ s ∈ S, gZero <ᵍ s) :
    ∃ T : List G,
      (∀ t ∈ T, gZero <ᵍ t) ∧
      T.Nodup ∧
      (∀ t ∈ T, listSum (T.filter (fun u => decide (u <ᵍ t))) <ᵍ t) ∧
      (∀ sub : List G, sub.Sublist S →
        ∃ subT : List G, subT.Sublist T ∧ listSum sub = listSum subT) := by
  cases S with
  | nil =>
    refine ⟨[], (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h), ?_⟩
    intro sub hsub
    cases hsub
    exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons s₀ ss =>
    let S' := s₀ :: ss
    have hε : gZero <ᵍ s₀ := hS s₀ (List.Mem.head _)
    let X := subsetSumsList S'
    rcases exists_superincreasing_cover_bound X.length X (Nat.le_refl _)
      (zero_mem_subsetSumsList S') (subsetSumsList_nonneg hS) s₀ hε with
      ⟨Tdesc, hTsup, hTcov, _⟩
    refine ⟨Tdesc.reverse, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact superincreasingDesc_pos hTsup t (List.mem_reverse.mp ht)
    · exact nodup_reverse_of_nodup (superincreasingDesc_nodup hTsup)
    · intro t ht
      rw [filter_reverse_sum]
      exact superincreasingDesc_filter_lt hTsup t (List.mem_reverse.mp ht)
    · intro sub hsub
      have hx : listSum sub ∈ X := (mem_subsetSumsList_iff S' (listSum sub)).mpr ⟨sub, hsub, rfl⟩
      rcases isSubsetSum_reverse (hTcov (listSum sub) hx) with ⟨subT, hsubT, hsumT⟩
      exact ⟨subT, hsubT, hsumT.symm⟩

end MainTheorem

/-! ## Part 3: Concrete Construction of the Real Numbers via Cauchy Sequences of Rationals -/

section ConcreteReals

/-- Raw rational numbers `num / den` with `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

def qZero : Q := ⟨0, 1, Nat.zero_lt_one⟩
def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def qSub (a b : Q) : Q := qAdd a (qNeg b)
def qHalf (a : Q) : Q := ⟨a.num, 2 * a.den, Nat.mul_pos (by omega) a.den_pos⟩
def qAbs (a : Q) : Q := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩
def qInvPos (k : Nat) : Q := ⟨1, k + 1, Nat.succ_pos k⟩

def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qEq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qDen_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem int_mul_lt_of_pos_right {x y z : Int} (h : x < y) (hz : 0 < z) : x * z < y * z :=
  Int.mul_lt_mul_of_pos_right h hz

theorem int_mul_le_of_pos_right {x y z : Int} (h : x ≤ y) (hz : 0 < z) : x * z ≤ y * z :=
  Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hz)

theorem int_lt_of_mul_lt_right {x y z : Int} (h : x * z < y * z) (hz : 0 < z) : x < y := by
  by_cases hle : y ≤ x
  · have := int_mul_le_of_pos_right hle hz; omega
  · omega

theorem int_le_of_mul_le_right {x y z : Int} (h : x * z ≤ y * z) (hz : 0 < z) : x ≤ y := by
  by_cases hlt : y < x
  · have := int_mul_lt_of_pos_right hlt hz; omega
  · omega

theorem int_eq_of_mul_eq_right {x y z : Int} (h : x * z = y * z) (hz : 0 < z) : x = y := by
  have h1 := int_le_of_mul_le_right (Int.le_of_eq h) hz
  have h2 := int_le_of_mul_le_right (Int.le_of_eq h.symm) hz
  omega

theorem qLe_refl (a : Q) : qLe a a := Int.le_refl _
theorem qLe_of_qEq {a b : Q} (h : qEq a b) : qLe a b := Int.le_of_eq h

theorem qLt_trans {a b c : Q} (h1 : qLt a b) (h2 : qLt b c) : qLt a c := by
  unfold qLt at *
  have m1 := int_mul_lt_of_pos_right h1 (qDen_pos c)
  have m2 := int_mul_lt_of_pos_right h2 (qDen_pos a)
  have e1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e2 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [e1] at m1
  have m3 := Int.lt_trans m1 m2
  rw [e2, e3] at m3
  exact int_lt_of_mul_lt_right m3 (qDen_pos b)

theorem qLt_of_le_of_lt {a b c : Q} (h1 : qLe a b) (h2 : qLt b c) : qLt a c := by
  unfold qLe qLt at *
  have m1 := int_mul_le_of_pos_right h1 (qDen_pos c)
  have m2 := int_mul_lt_of_pos_right h2 (qDen_pos a)
  have e1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e2 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [e1] at m1
  have m3 := Int.lt_of_le_of_lt m1 m2
  rw [e2, e3] at m3
  exact int_lt_of_mul_lt_right m3 (qDen_pos b)

theorem qLt_of_lt_of_le {a b c : Q} (h1 : qLt a b) (h2 : qLe b c) : qLt a c := by
  unfold qLe qLt at *
  have m1 := int_mul_lt_of_pos_right h1 (qDen_pos c)
  have m2 := int_mul_le_of_pos_right h2 (qDen_pos a)
  have e1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e2 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [e1] at m1
  have m3 := Int.lt_of_lt_of_le m1 m2
  rw [e2, e3] at m3
  exact int_lt_of_mul_lt_right m3 (qDen_pos b)

theorem qLe_trans {a b c : Q} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at *
  have m1 := int_mul_le_of_pos_right h1 (qDen_pos c)
  have m2 := int_mul_le_of_pos_right h2 (qDen_pos a)
  have e1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e2 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [e1] at m1
  have m3 := Int.le_trans m1 m2
  rw [e2, e3] at m3
  exact int_le_of_mul_le_right m3 (qDen_pos b)

theorem qAdd_lt_add {a b c d : Q} (h1 : qLt a b) (h2 : qLt c d) : qLt (qAdd a c) (qAdd b d) := by
  unfold qLt qAdd at *
  simp only [Int.natCast_mul]
  have m1 := int_mul_lt_of_pos_right h1 (Int.mul_pos (qDen_pos c) (qDen_pos d))
  have m2 := int_mul_lt_of_pos_right h2 (Int.mul_pos (qDen_pos a) (qDen_pos b))
  have hsum := Int.add_lt_add m1 m2
  have hlhs : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  have hrhs : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  rw [hlhs, hrhs]
  exact hsum

theorem qAdd_le_add {a b c d : Q} (h1 : qLe a b) (h2 : qLe c d) : qLe (qAdd a c) (qAdd b d) := by
  unfold qLe qAdd at *
  simp only [Int.natCast_mul]
  have m1 := int_mul_le_of_pos_right h1 (Int.mul_pos (qDen_pos c) (qDen_pos d))
  have m2 := int_mul_le_of_pos_right h2 (Int.mul_pos (qDen_pos a) (qDen_pos b))
  have hsum := Int.add_le_add m1 m2
  have hlhs : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  have hrhs : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  rw [hlhs, hrhs]
  exact hsum

theorem qAdd_lt_of_le_of_lt {a b c d : Q} (h1 : qLe a b) (h2 : qLt c d) : qLt (qAdd a c) (qAdd b d) := by
  unfold qLe qLt qAdd at *
  simp only [Int.natCast_mul]
  have m1 := int_mul_le_of_pos_right h1 (Int.mul_pos (qDen_pos c) (qDen_pos d))
  have m2 := int_mul_lt_of_pos_right h2 (Int.mul_pos (qDen_pos a) (qDen_pos b))
  have hsum := Int.add_lt_add_of_le_of_lt m1 m2
  have hlhs : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  have hrhs : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  rw [hlhs, hrhs]
  exact hsum

theorem int_natAbs_mul_nat (x : Int) (n : Nat) :
    ((x * (n : Int)).natAbs : Int) = (x.natAbs : Int) * (n : Int) := by
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]

theorem qAbs_add_le (a b : Q) : qLe (qAbs (qAdd a b)) (qAdd (qAbs a) (qAbs b)) := by
  unfold qLe qAbs qAdd
  simp only [Int.natCast_mul]
  have h1 : ((a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int) ≤
      ((a.num * (b.den : Int)).natAbs : Int) + ((b.num * (a.den : Int)).natAbs : Int) := by omega
  rw [int_natAbs_mul_nat a.num b.den, int_natAbs_mul_nat b.num a.den] at h1
  exact int_mul_le_of_pos_right h1 (Int.mul_pos (qDen_pos a) (qDen_pos b))

theorem qAbs_sub_symm (a b : Q) : qEq (qAbs (qSub a b)) (qAbs (qSub b a)) := by
  unfold qEq qAbs qSub qAdd qNeg
  simp only [Int.natCast_mul, Int.neg_mul]
  have h1 : (a.num * (b.den : Int) + -(b.num * (a.den : Int))).natAbs =
      (b.num * (a.den : Int) + -(a.num * (b.den : Int))).natAbs := by omega
  rw [h1]
  ac_rfl

theorem qSub_eq_add_sub (a b c : Q) : qEq (qSub a c) (qAdd (qSub a b) (qSub b c)) := by
  unfold qEq qSub qAdd qNeg
  simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul]
  have p1 : a.num * (b.den : Int) * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      a.num * (c.den : Int) * ((a.den : Int) * (b.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  have p2 : b.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      b.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have p3 : c.num * (b.den : Int) * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      c.num * (a.den : Int) * ((a.den : Int) * (b.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  rw [p1, p2, p3]
  omega

theorem qAbs_congr {a b : Q} (h : qEq a b) : qEq (qAbs a) (qAbs b) := by
  unfold qEq qAbs at *
  have h1 : (a.num * (b.den : Int)).natAbs = (b.num * (a.den : Int)).natAbs := congrArg Int.natAbs h
  have h2 : ((a.num * (b.den : Int)).natAbs : Int) = ((b.num * (a.den : Int)).natAbs : Int) := congrArg Int.ofNat h1
  rw [int_natAbs_mul_nat a.num b.den, int_natAbs_mul_nat b.num a.den] at h2
  exact h2

theorem qAbs_sub_triangle (a b c : Q) : qLe (qAbs (qSub a c)) (qAdd (qAbs (qSub a b)) (qAbs (qSub b c))) :=
  qLe_trans (qLe_of_qEq (qAbs_congr (qSub_eq_add_sub a b c))) (qAbs_add_le (qSub a b) (qSub b c))

theorem qInvPos_two (k : Nat) : qLe (qAdd (qInvPos (2 * k + 1)) (qInvPos (2 * k + 1))) (qInvPos k) := by
  unfold qLe qAdd qInvPos
  simp only [Int.natCast_mul, Int.natCast_add]
  have h : (1 * (2 * (k : Int) + 1 + 1) + 1 * (2 * (k : Int) + 1 + 1)) * ((k : Int) + 1) =
      1 * ((2 * (k : Int) + 1 + 1) * (2 * (k : Int) + 1 + 1)) := by
    have h1 : 1 * (2 * (k : Int) + 1 + 1) + 1 * (2 * (k : Int) + 1 + 1) = 2 * (2 * (k : Int) + 1 + 1) := by omega
    have h2 : 2 * ((k : Int) + 1) = 2 * (k : Int) + 1 + 1 := by omega
    rw [h1, Int.one_mul, Int.mul_assoc, Int.mul_comm (2 * (k : Int) + 1 + 1) ((k : Int) + 1),
        ← Int.mul_assoc, h2]
  exact Int.le_of_eq h

theorem qSub_zero_of_qEq {a b : Q} (h : qEq a b) (k : Nat) : qLt (qAbs (qSub a b)) (qInvPos k) := by
  unfold qLt qAbs qSub qAdd qNeg qInvPos qEq at *
  dsimp only at *
  simp only [Int.natCast_mul, Int.neg_mul]
  have h0 : a.num * (b.den : Int) + -(b.num * (a.den : Int)) = 0 := by omega
  rw [h0]
  simp only [Int.natAbs_zero, Int.natCast_zero, Int.zero_mul, Int.one_mul]
  exact Int.mul_pos (qDen_pos a) (qDen_pos b)

theorem qAbs_lt_of_bounds {a b : Q} (h1 : qLt (qNeg b) a) (h2 : qLt a b) : qLt (qAbs a) b := by
  unfold qLt qAbs qNeg at *
  dsimp only at *
  simp only [Int.neg_mul] at h1
  have ha := qDen_pos a
  have hb := qDen_pos b
  by_cases hneg : 0 ≤ a.num
  · have hnat : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg hneg
    rw [hnat]; exact h2
  · have hnat : (a.num.natAbs : Int) = -a.num := by omega
    rw [hnat, Int.neg_mul]; omega

theorem qSub_lt_of_abs_lt {a b : Q} (h : qLt (qAbs a) b) : qLt (qNeg b) a ∧ qLt a b := by
  unfold qLt qAbs qNeg at *
  dsimp only at *
  simp only [Int.neg_mul]
  by_cases hneg : 0 ≤ a.num
  · have hnat : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg hneg
    rw [hnat] at h
    have hnn : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg hneg (Int.le_of_lt (qDen_pos b))
    omega
  · have hnat : (a.num.natAbs : Int) = -a.num := by omega
    rw [hnat, Int.neg_mul] at h
    have hnp : a.num * (b.den : Int) ≤ 0 := by
      have : 0 ≤ (-a.num) * (b.den : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt (qDen_pos b))
      rw [Int.neg_mul] at this; omega
    omega

theorem qInvPos_low_bound (k : Nat) :
    qLe (qInvPos (3 * k + 2))
      (qAdd (qAdd (qInvPos k) (qNeg (qInvPos (3 * k + 2)))) (qNeg (qInvPos (3 * k + 2)))) := by
  unfold qLe qAdd qNeg qInvPos
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_add, Int.one_mul, Int.neg_mul]
  have c1 : ((1 : Nat) : Int) = 1 := rfl
  have c2 : ((2 : Nat) : Int) = 2 := rfl
  have c3 : ((3 : Nat) : Int) = 3 := rfl
  rw [c1, c2, c3]
  have hsub : (3 * (k : Int) + 2 + 1) + -((k : Int) + 1) = 2 * ((k : Int) + 1) := by omega
  rw [hsub]
  have hr : 2 * ((k : Int) + 1) * (3 * (k : Int) + 2 + 1) +
      -(((k : Int) + 1) * (3 * (k : Int) + 2 + 1)) =
      ((k : Int) + 1) * (3 * (k : Int) + 2 + 1) := by
    rw [Int.mul_assoc 2 ((k : Int) + 1)]; omega
  rw [hr]
  exact Int.le_of_eq rfl

theorem qSub_combine_le (a b a' b' : Q) :
    qLe (qAdd (qAdd (qSub b a) (qSub b' b)) (qSub a a')) (qSub b' a') := by
  have hcomm : qEq (qAdd (qSub b a) (qSub b' b)) (qAdd (qSub b' b) (qSub b a)) := by
    unfold qEq qAdd; simp only [Int.natCast_mul]; rw [Int.add_comm]; ac_rfl
  have h12 : qLe (qAdd (qSub b a) (qSub b' b)) (qSub b' a) :=
    qLe_trans (qLe_of_qEq hcomm) (qLe_of_qEq (qSub_eq_add_sub b' b a).symm)
  exact qLe_trans (qAdd_le_add h12 (qLe_refl _)) (qLe_of_qEq (qSub_eq_add_sub b' a a').symm)

theorem qSub_gt_of_close_le {a b a' b' : Q} {k : Nat}
    (h1 : qLe (qInvPos k) (qSub b a))
    (ha : qLt (qAbs (qSub a a')) (qInvPos (3 * k + 2)))
    (hb : qLt (qAbs (qSub b b')) (qInvPos (3 * k + 2))) :
    qLt (qInvPos (3 * k + 2)) (qSub b' a') := by
  have ha_bounds := qSub_lt_of_abs_lt ha
  have hb_sym := qLt_of_le_of_lt (qLe_of_qEq (qAbs_sub_symm b' b)) hb
  have hb_bounds := qSub_lt_of_abs_lt hb_sym
  have hsum1 := qAdd_lt_of_le_of_lt h1 hb_bounds.1
  have hsum2 := qAdd_lt_add hsum1 ha_bounds.1
  exact qLt_of_lt_of_le (qLt_of_le_of_lt (qInvPos_low_bound k) hsum2) (qSub_combine_le a b a' b')

/-- Cauchy sequences of rationals `Q`. -/
def IsCauchy (f : Nat → Q) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → qLt (qAbs (qSub (f m) (f n))) (qInvPos k)

structure CauchySeq where
  seq : Nat → Q
  cauchy : IsCauchy seq

def CauchyEquiv (f g : CauchySeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → qLt (qAbs (qSub (f.seq n) (g.seq n))) (qInvPos k)

theorem cauchyEquiv_refl (f : CauchySeq) : CauchyEquiv f f :=
  fun k => ⟨0, fun _ _ => qSub_zero_of_qEq rfl k⟩

theorem cauchyEquiv_symm {f g : CauchySeq} (h : CauchyEquiv f g) : CauchyEquiv g f := by
  intro k
  rcases h k with ⟨N, hN⟩
  exact ⟨N, fun n hn => qLt_of_le_of_lt (qLe_of_qEq (qAbs_sub_symm (g.seq n) (f.seq n))) (hN n hn)⟩

theorem cauchyEquiv_trans {f g h : CauchySeq} (h1 : CauchyEquiv f g) (h2 : CauchyEquiv g h) :
    CauchyEquiv f h := by
  intro k
  rcases h1 (2 * k + 1) with ⟨N1, hN1⟩
  rcases h2 (2 * k + 1) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  exact qLt_of_lt_of_le (qLt_of_le_of_lt (qAbs_sub_triangle (f.seq n) (g.seq n) (h.seq n)) (qAdd_lt_add ha hb))
    (qInvPos_two k)

instance cauchySetoid : Setoid CauchySeq where
  r := CauchyEquiv
  iseqv := ⟨cauchyEquiv_refl, cauchyEquiv_symm, cauchyEquiv_trans⟩

/-- The concrete real numbers ℝ, constructed as the quotient of Cauchy sequences of rationals. -/
def Real : Type := Quotient cauchySetoid

def cauchyConst (q : Q) : CauchySeq :=
  ⟨fun _ => q, fun k => ⟨0, fun _ _ _ _ => qSub_zero_of_qEq rfl k⟩⟩

def Real.ofRat (q : Q) : Real := Quotient.mk cauchySetoid (cauchyConst q)
def Real.zero : Real := Real.ofRat qZero

theorem qSub_add_eq (a b c d : Q) : qEq (qSub (qAdd a b) (qAdd c d)) (qAdd (qSub a c) (qSub b d)) := by
  unfold qEq qSub qAdd qNeg
  simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul, Int.neg_add]
  have p1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) *
      ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (d.den : Int))) =
      a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) *
      ((a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int))) := by ac_rfl
  have p2 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) *
      ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (d.den : Int))) =
      b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) *
      ((a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int))) := by ac_rfl
  have p3 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) *
      ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (d.den : Int))) =
      c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) *
      ((a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int))) := by ac_rfl
  have p4 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) *
      ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (d.den : Int))) =
      d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) *
      ((a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int))) := by ac_rfl
  rw [p1, p2, p3, p4]
  omega

theorem cauchy_add_isCauchy (f g : CauchySeq) : IsCauchy (fun n => qAdd (f.seq n) (g.seq n)) := by
  intro k
  rcases f.cauchy (2 * k + 1) with ⟨N1, hN1⟩
  rcases g.cauchy (2 * k + 1) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
  have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq := qAbs_congr (qSub_add_eq (f.seq m) (g.seq m) (f.seq n) (g.seq n))
  have htri := qAbs_add_le (qSub (f.seq m) (f.seq n)) (qSub (g.seq m) (g.seq n))
  exact qLt_of_lt_of_le (qLt_of_le_of_lt (qLe_of_qEq heq) (qLt_of_le_of_lt htri (qAdd_lt_add h1 h2)))
    (qInvPos_two k)

def cauchyAdd (f g : CauchySeq) : CauchySeq :=
  ⟨fun n => qAdd (f.seq n) (g.seq n), cauchy_add_isCauchy f g⟩

theorem cauchyAdd_respects {f1 f2 g1 g2 : CauchySeq} (hf : CauchyEquiv f1 f2) (hg : CauchyEquiv g1 g2) :
    CauchyEquiv (cauchyAdd f1 g1) (cauchyAdd f2 g2) := by
  intro k
  rcases hf (2 * k + 1) with ⟨N1, hN1⟩
  rcases hg (2 * k + 1) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq := qAbs_congr (qSub_add_eq (f1.seq n) (g1.seq n) (f2.seq n) (g2.seq n))
  have htri := qAbs_add_le (qSub (f1.seq n) (f2.seq n)) (qSub (g1.seq n) (g2.seq n))
  exact qLt_of_lt_of_le (qLt_of_le_of_lt (qLe_of_qEq heq) (qLt_of_le_of_lt htri (qAdd_lt_add h1 h2)))
    (qInvPos_two k)

def Real.add : Real → Real → Real :=
  Quotient.lift₂ (fun f g => Quotient.mk cauchySetoid (cauchyAdd f g))
    (fun _ _ _ _ hf hg => Quotient.sound (cauchyAdd_respects hf hg))

theorem qAbs_sub_neg (a b : Q) : qEq (qAbs (qSub (qNeg a) (qNeg b))) (qAbs (qSub a b)) := by
  unfold qEq qAbs qSub qAdd qNeg
  simp only [Int.natCast_mul, Int.neg_neg, Int.neg_mul]
  have h : (-(a.num * (b.den : Int)) + b.num * (a.den : Int)).natAbs =
           (a.num * (b.den : Int) + -(b.num * (a.den : Int))).natAbs := by omega
  rw [h]

def cauchyNeg (f : CauchySeq) : CauchySeq :=
  ⟨fun n => qNeg (f.seq n), fun k => by
    rcases f.cauchy k with ⟨N, hN⟩
    exact ⟨N, fun m n hm hn => qLt_of_le_of_lt (qLe_of_qEq (qAbs_sub_neg _ _)) (hN m n hm hn)⟩⟩

theorem cauchyNeg_respects {f g : CauchySeq} (h : CauchyEquiv f g) :
    CauchyEquiv (cauchyNeg f) (cauchyNeg g) := by
  intro k
  rcases h k with ⟨N, hN⟩
  exact ⟨N, fun n hn => qLt_of_le_of_lt (qLe_of_qEq (qAbs_sub_neg _ _)) (hN n hn)⟩

def Real.neg : Real → Real :=
  Quotient.lift (fun f => Quotient.mk cauchySetoid (cauchyNeg f))
    (fun _ _ h => Quotient.sound (cauchyNeg_respects h))

theorem qAbs_sub_half_le (a b : Q) : qLe (qAbs (qSub (qHalf a) (qHalf b))) (qAbs (qSub a b)) := by
  unfold qLe qAbs qSub qAdd qNeg qHalf
  dsimp only
  simp only [Int.natCast_mul, Int.neg_mul]
  have c2 : ((2 : Nat) : Int) = 2 := rfl
  rw [c2]
  have h1 : a.num * (2 * (b.den : Int)) + -(b.num * (2 * (a.den : Int))) =
      2 * (a.num * (b.den : Int) + -(b.num * (a.den : Int))) := by
    rw [Int.mul_add, Int.mul_neg]
    congr 1
    · ac_rfl
    · congr 1; ac_rfl
  rw [h1]
  have h2 : ((2 * (a.num * (b.den : Int) + -(b.num * (a.den : Int)))).natAbs : Int) =
      2 * ((a.num * (b.den : Int) + -(b.num * (a.den : Int))).natAbs : Int) := by omega
  rw [h2]
  have hpos : (0 : Int) ≤ ((a.num * (b.den : Int) + -(b.num * (a.den : Int))).natAbs : Int) *
      ((a.den : Int) * (b.den : Int)) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (Int.mul_pos (qDen_pos a) (qDen_pos b)))
  have hL : 2 * ((a.num * (b.den : Int) + -(b.num * (a.den : Int))).natAbs : Int) * ((a.den : Int) * (b.den : Int)) =
      2 * (((a.num * (b.den : Int) + -(b.num * (a.den : Int))).natAbs : Int) * ((a.den : Int) * (b.den : Int))) := by ac_rfl
  have hR : ((a.num * (b.den : Int) + -(b.num * (a.den : Int))).natAbs : Int) * (2 * (a.den : Int) * (2 * (b.den : Int))) =
      4 * (((a.num * (b.den : Int) + -(b.num * (a.den : Int))).natAbs : Int) * ((a.den : Int) * (b.den : Int))) := by
    have h4 : 2 * (a.den : Int) * (2 * (b.den : Int)) = 4 * ((a.den : Int) * (b.den : Int)) := by
      have : (2 : Int) * 2 = 4 := rfl
      rw [← this]; ac_rfl
    rw [h4]; ac_rfl
  rw [hL, hR]
  omega

def cauchyHalf (f : CauchySeq) : CauchySeq :=
  ⟨fun n => qHalf (f.seq n), fun k => by
    rcases f.cauchy k with ⟨N, hN⟩
    exact ⟨N, fun m n hm hn => qLt_of_le_of_lt (qAbs_sub_half_le _ _) (hN m n hm hn)⟩⟩

theorem cauchyHalf_respects {f g : CauchySeq} (h : CauchyEquiv f g) :
    CauchyEquiv (cauchyHalf f) (cauchyHalf g) := by
  intro k
  rcases h k with ⟨N, hN⟩
  exact ⟨N, fun n hn => qLt_of_le_of_lt (qAbs_sub_half_le _ _) (hN n hn)⟩

def Real.half : Real → Real :=
  Quotient.lift (fun f => Quotient.mk cauchySetoid (cauchyHalf f))
    (fun _ _ h => Quotient.sound (cauchyHalf_respects h))

/-- Strict order on Cauchy sequences: `g - f` is eventually bounded below by `1 / (k + 1)`. -/
def CauchyLt (f g : CauchySeq) : Prop :=
  ∃ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → qLt (qInvPos k) (qSub (g.seq n) (f.seq n))

theorem cauchyLt_respects {f1 f2 g1 g2 : CauchySeq} (hf : CauchyEquiv f1 f2) (hg : CauchyEquiv g1 g2) :
    CauchyLt f1 g1 → CauchyLt f2 g2 := by
  rintro ⟨k, N0, hN0⟩
  rcases hf (3 * k + 2) with ⟨Nf, hNf⟩
  rcases hg (3 * k + 2) with ⟨Ng, hNg⟩
  refine ⟨3 * k + 2, Nat.max N0 (Nat.max Nf Ng), fun n hn => ?_⟩
  have h0 := Int.le_of_lt (hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn))
  have h1 := hNf n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
  have h2 := hNg n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
  exact qSub_gt_of_close_le h0 h1 h2

def Real.lt : Real → Real → Prop :=
  Quotient.lift₂ CauchyLt (fun _ _ _ _ hf hg =>
    propext ⟨cauchyLt_respects hf hg, cauchyLt_respects (cauchyEquiv_symm hf) (cauchyEquiv_symm hg)⟩)

theorem cauchyEquiv_of_pointwise_qEq {f g : CauchySeq} (h : ∀ n, qEq (f.seq n) (g.seq n)) :
    CauchyEquiv f g :=
  fun k => ⟨0, fun n _ => qSub_zero_of_qEq (h n) k⟩

theorem real_add_comm (x y : Real) : Real.add x y = Real.add y x := by
  refine Quotient.inductionOn₂ x y fun f g => Quotient.sound (cauchyEquiv_of_pointwise_qEq fun n => ?_)
  unfold cauchyAdd qEq qAdd
  simp only [Int.natCast_mul]
  rw [Int.add_comm]; ac_rfl

theorem real_add_assoc (x y z : Real) : Real.add (Real.add x y) z = Real.add x (Real.add y z) := by
  refine Quotient.inductionOn₃ x y z fun f g h => Quotient.sound (cauchyEquiv_of_pointwise_qEq fun n => ?_)
  unfold cauchyAdd qEq qAdd
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : (f.seq n).num * ((g.seq n).den : Int) * ((h.seq n).den : Int) *
      (((f.seq n).den : Int) * (((g.seq n).den : Int) * ((h.seq n).den : Int))) =
      (f.seq n).num * (((g.seq n).den : Int) * ((h.seq n).den : Int)) *
      (((f.seq n).den : Int) * ((g.seq n).den : Int) * ((h.seq n).den : Int)) := by ac_rfl
  have e2 : (g.seq n).num * ((f.seq n).den : Int) * ((h.seq n).den : Int) *
      (((f.seq n).den : Int) * (((g.seq n).den : Int) * ((h.seq n).den : Int))) =
      (g.seq n).num * ((h.seq n).den : Int) * ((f.seq n).den : Int) *
      (((f.seq n).den : Int) * ((g.seq n).den : Int) * ((h.seq n).den : Int)) := by ac_rfl
  have e3 : (h.seq n).num * (((f.seq n).den : Int) * ((g.seq n).den : Int)) *
      (((f.seq n).den : Int) * (((g.seq n).den : Int) * ((h.seq n).den : Int))) =
      (h.seq n).num * ((g.seq n).den : Int) * ((f.seq n).den : Int) *
      (((f.seq n).den : Int) * ((g.seq n).den : Int) * ((h.seq n).den : Int)) := by ac_rfl
  rw [e1, e2, e3, Int.add_assoc]

theorem real_zero_add (x : Real) : Real.add Real.zero x = x := by
  refine Quotient.inductionOn x fun f => Quotient.sound (cauchyEquiv_of_pointwise_qEq fun n => ?_)
  unfold cauchyAdd cauchyConst qEq qAdd qZero
  dsimp only
  simp only [Int.natCast_mul, Int.zero_mul, Int.zero_add]
  ac_rfl

theorem real_add_neg (x : Real) : Real.add x (Real.neg x) = Real.zero := by
  refine Quotient.inductionOn x fun f => Quotient.sound (cauchyEquiv_of_pointwise_qEq fun n => ?_)
  unfold cauchyAdd cauchyNeg cauchyConst qEq qAdd qNeg qZero
  dsimp only
  simp only [Int.natCast_mul, Int.zero_mul, Int.neg_mul]
  omega

theorem real_half_add_half (x : Real) : Real.add (Real.half x) (Real.half x) = x := by
  refine Quotient.inductionOn x fun f => Quotient.sound (cauchyEquiv_of_pointwise_qEq fun n => ?_)
  unfold cauchyAdd cauchyHalf qEq qAdd qHalf
  dsimp only
  simp only [Int.natCast_mul]
  have c2 : ((2 : Nat) : Int) = 2 := rfl
  rw [c2]
  have h1 : (f.seq n).num * (2 * ((f.seq n).den : Int)) + (f.seq n).num * (2 * ((f.seq n).den : Int)) =
      2 * ((f.seq n).num * (2 * ((f.seq n).den : Int))) := by omega
  rw [h1]
  ac_rfl

theorem real_lt_irrefl (x : Real) : ¬ Real.lt x x := by
  refine Quotient.inductionOn x fun f h => ?_
  rcases h with ⟨k, N, hN⟩
  have h1 := hN N (Nat.le_refl N)
  unfold qLt qSub qAdd qNeg qInvPos at h1
  simp only [Int.natCast_mul, Int.one_mul, Int.neg_mul] at h1
  have h0 : (f.seq N).num * ((f.seq N).den : Int) + -((f.seq N).num * ((f.seq N).den : Int)) = 0 := by omega
  rw [h0, Int.zero_mul] at h1
  have hpos := Int.mul_pos (qDen_pos (f.seq N)) (qDen_pos (f.seq N))
  omega

theorem real_lt_trans (x y z : Real) : Real.lt x y → Real.lt y z → Real.lt x z := by
  refine Quotient.inductionOn₃ x y z fun f g h h1 h2 => ?_
  rcases h1 with ⟨k1, N1, hN1⟩
  rcases h2 with ⟨k2, N2, hN2⟩
  refine ⟨k1, Nat.max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hpos2 : qLt qZero (qSub (h.seq n) (g.seq n)) :=
    qLt_trans (by unfold qLt qZero qInvPos; dsimp only; omega) hb
  have hsum := qAdd_lt_add ha hpos2
  have heq0 : qEq (qInvPos k1) (qAdd (qInvPos k1) qZero) := by
    unfold qEq qAdd qZero; dsimp only; simp only [Int.natCast_mul, Int.zero_mul, Int.add_zero]; ac_rfl
  have hcomm : qEq (qAdd (qSub (g.seq n) (f.seq n)) (qSub (h.seq n) (g.seq n)))
                   (qAdd (qSub (h.seq n) (g.seq n)) (qSub (g.seq n) (f.seq n))) := by
    unfold qEq qAdd; simp only [Int.natCast_mul]; rw [Int.add_comm]; ac_rfl
  have hsub := qSub_eq_add_sub (h.seq n) (g.seq n) (f.seq n)
  exact qLt_of_lt_of_le (qLt_of_lt_of_le (qLt_of_le_of_lt (qLe_of_qEq heq0) hsum) (qLe_of_qEq hcomm))
    (qLe_of_qEq hsub.symm)

theorem real_lt_trichotomy (x y : Real) : Real.lt x y ∨ x = y ∨ Real.lt y x := by
  refine Quotient.inductionOn₂ x y fun f g => ?_
  by_cases hfg : CauchyLt f g
  · exact Or.inl hfg
  · by_cases hgf : CauchyLt g f
    · exact Or.inr (Or.inr hgf)
    · refine Or.inr (Or.inl (Quotient.sound ?_))
      intro k
      rcases f.cauchy (3 * k + 2) with ⟨Nf, hNf⟩
      rcases g.cauchy (3 * k + 2) with ⟨Ng, hNg⟩
      refine ⟨Nat.max Nf Ng, fun n hn => ?_⟩
      have hnf := Nat.le_trans (Nat.le_max_left _ _) hn
      have hng := Nat.le_trans (Nat.le_max_right _ _) hn
      have hnot1 : qLt (qSub (g.seq n) (f.seq n)) (qInvPos k) := by
        by_cases hge : qLe (qInvPos k) (qSub (g.seq n) (f.seq n))
        · exfalso; apply hfg
          refine ⟨3 * k + 2, Nat.max Nf Ng, fun m hm => ?_⟩
          exact qSub_gt_of_close_le hge
            (hNf n m hnf (Nat.le_trans (Nat.le_max_left _ _) hm))
            (hNg n m hng (Nat.le_trans (Nat.le_max_right _ _) hm))
        · unfold qLe at hge; unfold qLt; omega
      have hnot2 : qLt (qSub (f.seq n) (g.seq n)) (qInvPos k) := by
        by_cases hge : qLe (qInvPos k) (qSub (f.seq n) (g.seq n))
        · exfalso; apply hgf
          refine ⟨3 * k + 2, Nat.max Nf Ng, fun m hm => ?_⟩
          exact qSub_gt_of_close_le hge
            (hNg n m hng (Nat.le_trans (Nat.le_max_right _ _) hm))
            (hNf n m hnf (Nat.le_trans (Nat.le_max_left _ _) hm))
        · unfold qLe at hge; unfold qLt; omega
      apply qAbs_lt_of_bounds
      · unfold qLt qSub qAdd qNeg at hnot1
        unfold qLt qSub qAdd qNeg
        dsimp only at hnot1 ⊢
        simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul] at hnot1 ⊢
        rw [Int.mul_comm ((f.seq n).den : Int) ((g.seq n).den : Int)]
        omega
      · exact hnot2

theorem real_add_lt_add_left (x y z : Real) : Real.lt x y → Real.lt (Real.add z x) (Real.add z y) := by
  refine Quotient.inductionOn₃ x y z fun f g h hlt => ?_
  rcases hlt with ⟨k, N, hN⟩
  refine ⟨k, N, fun n hn => ?_⟩
  have h1 := hN n hn
  have heq : qEq (qSub (g.seq n) (f.seq n)) (qSub (qAdd (h.seq n) (g.seq n)) (qAdd (h.seq n) (f.seq n))) := by
    unfold qEq qSub qAdd qNeg
    simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul, Int.neg_add]
    have c1 : (h.seq n).num * ((g.seq n).den : Int) * (((h.seq n).den : Int) * ((f.seq n).den : Int)) *
        (((g.seq n).den : Int) * ((f.seq n).den : Int)) =
        (h.seq n).num * ((f.seq n).den : Int) * (((h.seq n).den : Int) * ((g.seq n).den : Int)) *
        (((g.seq n).den : Int) * ((f.seq n).den : Int)) := by ac_rfl
    have c2 : (g.seq n).num * ((h.seq n).den : Int) * (((h.seq n).den : Int) * ((f.seq n).den : Int)) *
        (((g.seq n).den : Int) * ((f.seq n).den : Int)) =
        (g.seq n).num * ((f.seq n).den : Int) *
        ((((h.seq n).den : Int) * ((g.seq n).den : Int)) * (((h.seq n).den : Int) * ((f.seq n).den : Int))) := by ac_rfl
    have c3 : (f.seq n).num * ((h.seq n).den : Int) * (((h.seq n).den : Int) * ((g.seq n).den : Int)) *
        (((g.seq n).den : Int) * ((f.seq n).den : Int)) =
        (f.seq n).num * ((g.seq n).den : Int) *
        ((((h.seq n).den : Int) * ((g.seq n).den : Int)) * (((h.seq n).den : Int) * ((f.seq n).den : Int))) := by ac_rfl
    rw [c1, c2, c3]
    omega
  exact qLt_of_lt_of_le h1 (qLe_of_qEq heq)

instance : DivOrdAbGroup Real where
  zero := Real.zero
  add := Real.add
  neg := Real.neg
  half := Real.half
  lt := Real.lt
  add_comm := real_add_comm
  add_assoc := real_add_assoc
  zero_add := real_zero_add
  add_neg := real_add_neg
  half_add_half := real_half_add_half
  lt_irrefl := real_lt_irrefl
  lt_trans := real_lt_trans
  lt_trichotomy := real_lt_trichotomy
  add_lt_add_left := real_add_lt_add_left

end ConcreteReals

/-! ## Part 4: Main Theorem — Complete Resolution of Problem 4 on the Real Numbers ℝ -/

section FinalTheorem

open Classical

/--
  **Main Theorem (Resolution of Problem 4, Dagstuhl 2002 / Bob Hearn's Subset Sums Problem):**
  For any finite list (set) `S` of positive real numbers `Real`, there exists a finite list `T`
  of distinct (`T.Nodup`) positive real numbers such that:
    1. Every element of `T` is strictly positive (`∀ t ∈ T, Real.zero < t`);
    2. `T` has no duplicates (`T.Nodup`);
    3. `T` grows exponentially (is superincreasing): every member `t ∈ T` is strictly larger
       than the sum of all smaller members of `T`; and
    4. Every subset sum of `S` can be represented as a subset sum of `T`.
-/
theorem hearn_subset_sums_real (S : List Real) (hS : ∀ s ∈ S, Real.lt Real.zero s) :
    ∃ T : List Real,
      (∀ t ∈ T, Real.lt Real.zero t) ∧
      T.Nodup ∧
      (∀ t ∈ T, Real.lt (listSum (T.filter (fun u => decide (Real.lt u t)))) t) ∧
      (∀ sub : List Real, sub.Sublist S →
        ∃ subT : List Real, subT.Sublist T ∧ listSum sub = listSum subT) :=
  hearn_subset_sums_general S hS

end FinalTheorem

end HearnSubsetSums

#print axioms HearnSubsetSums.hearn_subset_sums_general
#print axioms HearnSubsetSums.hearn_subset_sums_real
