module

public import Blocks.Sites

/-!
# Appending one or two windows
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset


def put (f : ℕ → ℕ) (p y : ℕ) (B : Finset ℕ) (i : ℕ) :=
  if i < p then f i else pick y B (i-p)

def two (f : ℕ → ℕ) (p y x : ℕ) (B C : Finset ℕ) :=
  put (put f p y B) (p+size y) x C

structure Frame (f : ℕ → ℕ) (p y : ℕ) : Prop where
  ready : Ready y
  rise : Rise f p
  lt : ∀ i, i < p → f i < y

structure Stage (f : ℕ → ℕ) (p y x : ℕ) : Prop extends Frame f p y where
  next : Ready x
  gap : y + width y ≤ x
  upper : x ≤ 2*y

variable {f : ℕ → ℕ} {p x y i j u v c d : ℕ} {B B' C C' : Finset ℕ}

theorem put_old (hj : j < p) : put f p y B j = f j := ite_eq_left hj
theorem put_new (hj : p ≤ j) : put f p y B j = pick y B (j-p) :=
  ite_eq_right (not_lt.mpr hj)

theorem put_bound (hy : Ready y) (h : p ≤ i) (hi : i < p + size y) (B : Finset ℕ) :
    y ≤ put f p y B i ∧ put f p y B i < y + width y := by
  rw [put_new h]
  exact pick_bounds hy (by omega) B

theorem Ready.low (hy : Ready y) : 2 ≤ y := by
  have := hy.small
  have := hy.width_pos
  omega

theorem Frame.more (h : Frame f p y) (B : Finset ℕ) :
    Rise (put f p y B) (p+size y) := by
  have hy := h.ready
  constructor
  · intro i hi
    rcases lt_or_ge i p with a|a
    · rw [put_old a]; exact h.rise.large _ a
    exact hy.low.trans (put_bound hy a hi B).1
  · intro i j a b
    rcases lt_or_ge j p with z|z
    · rw [put_old z, put_old (a.trans z)]
      exact h.rise.inc i j a z
    rcases lt_or_ge i p with k|k
    · rw [put_old k]
      exact (h.lt i k).trans_le (put_bound hy z b B).1
    rw [put_new k, put_new z]
    exact pick_inc hy (by omega) (by omega) _ _

theorem Frame.end_lt (h : Frame f p y) (B : Finset ℕ) (i) (hi : i < p + size y) :
    put f p y B i < y + width y := by
  have hy := h.ready
  · rcases lt_or_ge i p with a|a
    · rw [put_old a]
      exact (h.lt i a).trans_le (by omega)
    exact (put_bound hy a hi B).2

theorem Stage.extend (h : Stage f p y x) (B : Finset ℕ) :
    Frame (put f p y B) (p+size y) x :=
  ⟨h.next,h.more B,fun i hi => (h.end_lt B i hi).trans_le h.gap⟩

theorem two_old (hi : i < p) : two f p y x B C i = f i := by
  rw [two,put_old (show i < p+size y by omega),put_old hi]

theorem two_first (hi : i < p + size y) : two f p y x B C i = put f p y B i :=
  put_old hi

theorem two_second (hi : p + size y ≤ i) :
    two f p y x B C i = pick x C (i-(p+size y)) := put_new hi

theorem Stage.both (h : Stage f p y x) (B C : Finset ℕ) :
    Rise (two f p y x B C) (p + size y + size x) :=
  (h.extend B).more C

theorem Stage.bounded (h : Stage f p y x) (B C : Finset ℕ)
    (hi : i < p + size y + size x) : two f p y x B C i ≤ 3*y := by
  have a := (h.extend B).end_lt C i hi
  have b := h.next.small
  have d := h.upper
  unfold two
  omega

theorem Stage.count (h : Stage f p y x) : p+size y+size x ≤ 3*y := by
  have a := h.next.length_pos
  let j := p+size y+size x-1
  have b : j < p+size y+size x := by unfold j; omega
  have c := (h.both ∅ ∅).index b
  have d := h.bounded ∅ ∅ b
  unfold j at c d
  omega

end Blocks
