module

public import Blocks.Estimates
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Choosing terms at regularly spaced sites
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset


/-- A group of h+1 candidates supplies h terms. Its first two candidates are
alternatives, selected by one bit. The remaining h-1 are compulsory. -/
def rank (h : ℕ) (B : Finset ℕ) (i : ℕ) :=
  i + i/h + if h ∣ i ∧ i/h ∉ B then 0 else 1

def pick (y : ℕ) (B : Finset ℕ) (i : ℕ) : ℕ :=
  if e : rank (ht y) B i < (pool y (width y)).card then
    (pool y (width y)).orderEmbOfFin rfl ⟨_, e⟩
  else 0

variable {y h i j k p c d : ℕ} {B C : Finset ℕ}

private theorem rank_lt (hh : 0 < h) (hi : i < j) (B C : Finset ℕ) :
    rank h B i < rank h C j := by
  have h1 := Nat.div_le_div_right (c:=h) hi.le
  unfold rank
  by_cases hj : h ∣ j ∧ j/h ∉ C
  · have := (Nat.div_lt_iff_lt_mul hh).mpr (show i < j / h * h by
      rw [Nat.div_mul_cancel hj.1]
      exact hi)
    rw [ite_eq_left hj]
    split <;> omega
  · rw [ite_eq_right hj]
    split <;> omega

theorem rank_bound (hy : Ready y) (hi : i < size y) (B : Finset ℕ) :
    rank (ht y) B i < (pool y (width y)).card := by
  have hd := (Nat.div_lt_iff_lt_mul hy.hp).mpr (show i < groups y * ht y from hi)
  have he : size y + groups y ≤ (pool y (width y)).card := by
    simpa [size, mul_add] using groups_le y
  unfold rank
  split <;> omega

theorem pick_mem (hy : Ready y) (hi : i < size y) (B : Finset ℕ) :
    pick y B i ∈ pool y (width y) := by
  rw [pick,dite_eq_left (rank_bound hy hi B)]
  exact orderEmbOfFin_mem _ _ _

theorem pick_bounds (hy : Ready y) (hi : i < size y) (B : Finset ℕ) :
    y ≤ pick y B i ∧ pick y B i < y + width y := (mem_pool.mp (pick_mem hy hi B)).1

theorem pick_inc (hy : Ready y) (hi : i < j) (hj : j < size y) (B C : Finset ℕ) :
    pick y B i < pick y C j := by
  rw [pick,dite_eq_left (rank_bound hy (hi.trans hj) B), pick, dite_eq_left (rank_bound hy hj C)]
  exact (orderEmbOfFin _ rfl).strictMono (Fin.mk_lt_mk.mpr (rank_lt hy.hp hi B C))

theorem pick_equal (hy : Ready y) (hi : i < size y) (hj : j < size y)
    (he : pick y B i = pick y C j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((pick_inc hy h hj B C).ne he)
  · exact h
  · exact False.elim ((pick_inc hy h hi C B).ne he.symm)

theorem pick_bit (hy : Ready y) (hi : j * ht y < size y)
    (he : pick y B (j*ht y) = pick y C (j*ht y)) : j ∈ B ↔ j ∈ C := by
  rw [pick, dite_eq_left (rank_bound hy hi B), pick, dite_eq_left (rank_bound hy hi C)] at he
  have hr := congrArg Fin.val ((orderEmbOfFin _ rfl).injective he)
  change rank (ht y) B (j*ht y) = rank (ht y) C (j*ht y) at hr
  by_cases hb : j ∈ B <;> by_cases hc : j ∈ C <;>
    simp [rank,Nat.mul_div_cancel _ hy.hp,hb,hc] at hr ⊢

/-- Number of entries of this window seen by [c,d). -/
def touch (p y c d : ℕ) := min d (p + size y) - max c p

/-- Indices of variable sites seen by [c,d). -/
def active (p y c d : ℕ) :=
  Ico ((c-p) ⌈/⌉ ht y) ((min d (p+size y) - p) ⌈/⌉ ht y)

theorem active_iff (hy : Ready y) :
    j ∈ active p y c d ↔ j < groups y ∧ c ≤ p + j * ht y ∧ p + j * ht y < d := by
  have hd : j < groups y ↔ j * ht y < size y :=
    (Nat.mul_lt_mul_right hy.hp).symm
  rw [active, mem_Ico, ceilDiv_le_iff_le_mul hy.hp, lt_iff_not_ge,
    ceilDiv_le_iff_le_mul hy.hp, mul_comm (ht y) j, hd]
  omega

theorem active_sub (hy : Ready y) (p c d : ℕ) :
    active p y c d ⊆ range (groups y) :=
  fun _ h => mem_range.mpr ((active_iff hy).mp h).1

private theorem rounds (hh : 0 < h) (i : ℕ) :
    i ≤ (i ⌈/⌉ h)*h ∧ (i ⌈/⌉ h)*h ≤ i + h := by
  constructor
  · rw [mul_comm]
    exact (ceilDiv_le_iff_le_mul hh).mp le_rfl
  · rw [Nat.ceilDiv_eq_add_pred_div]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem active_count (hy : Ready y) (p c d : ℕ) :
    touch p y c d ≤ (active p y c d).card * ht y + ht y ∧
      (active p y c d).card * ht y ≤ touch p y c d + ht y := by
  have := rounds hy.hp (c-p)
  have := rounds hy.hp (min d (p + size y) - p)
  rw [active,Nat.card_Ico, Nat.sub_mul,touch]
  omega

end Blocks
