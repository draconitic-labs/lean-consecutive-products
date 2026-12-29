module

public import Blocks.Survive

/-!
# Skipped starts and their charges
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

/-- A possible small collision if the second window is started at x.
The left interval is in the committed prefix. The numbers a and b count
the entries of the right interval from each of the next two windows. -/
structure Charge (f : ℕ → ℕ) (p y x u k a b : ℕ) : Prop where
  inside : u+k ≤ p
  diff : a+b < k
  small : a+b < ht y^3
  last : 0 < b
  lower : y^a * x^b ≤ seg f u (u+k)
  upper : seg f u (u+k) ≤ (y+width y)^a * (x+width x)^b

def Reject (f : ℕ → ℕ) (p y x : ℕ) :=
  ∃ u k a b, Charge f p y x u k a b

variable {f g : ℕ → ℕ} {p q y x u k a b Y X : ℕ}

theorem Charge.lift (h : Charge f p y x u k a b) (hp : p ≤ q)
    (he : ∀ i, i < p → f i = g i) : Charge g q y x u k a b := by
  have e : seg f u (u+k) = seg g u (u+k) := seg_congr fun i _ hi => he i (hi.trans_le h.inside)
  exact ⟨h.inside.trans hp,h.diff,h.small,h.last,e ▸ h.lower,e ▸ h.upper⟩

theorem Charge.bounds (h : Charge f p y x u k a b) (r : Rise f p)
    (hxy : y + width y ≤ x) (hx : Ready x) (hX : Ready X) (hxx : x ≤ X) :
    2^ht X * (u+1) ≤ 2*X ∧ k ≤ ht X^8 ∧ a < ht X^3 ∧ b < ht X^3 := by
  have h1 := h.diff
  have hm := h.inside
  have h2 : a+b < ht X^3 := h.small.trans_le
    (Nat.pow_le_pow_left (ht_mono (by omega : y ≤ X)) _)
  have h3 := hx.small
  have h4 : seg f u (u+k) ≤ (2*X)^(a+b) := by
    rw [pow_add]
    exact h.upper.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (by omega) _))
  have h5 := r.lower hm u
  rw [Nat.add_sub_cancel_left] at h5
  have h6 : 2^k ≤ (3*X)^(a+b) := h5.trans
    (h4.trans (Nat.pow_le_pow_left (by omega) _))
  have h7 : k ≤ ht X^8 := hX.length_bound h2.le h6
  refine ⟨hX.small_base h2 (by omega) ?_,h7,by omega⟩
  have h8 : (u+1)^(u+k-u) ≤ seg f u (u+k) :=
    seg_lower fun i hi hj => by have := r.index (hj.trans_le hm); omega
  rw [Nat.add_sub_cancel_left] at h8
  exact (Nat.pow_le_pow_right (by omega : 0 < u+1) h1).trans (h8.trans h4)

/-- Compare two products with a relative error at most 2D/x per factor. -/
theorem two_close {D : ℕ} (hx : 0 < x) (hxy : x ≤ 2*y)
    (ht : 4*(a+b)*D ≤ x) :
    x*((y+D)^a*(x+D)^b) ≤ (x+4*(a+b)*D)*(y^a*x^b) := by
  have h : 2*(a+b)*(2*D) ≤ x := by rw [show 2*(a+b)*(2*D)=4*(a+b)*D by ring];exact ht
  have p : x*(y+D) ≤ (x+2*D)*y := by nlinarith only [Nat.mul_le_mul_right D hxy]
  have q : x*(x+D) ≤ (x+2*D)*x := by nlinarith
  have j : x^(a+b)*((y+D)^a*(x+D)^b) ≤ (x+2*D)^(a+b)*(y^a*x^b) := by
    rw [pow_add,pow_add]
    have l := Nat.mul_le_mul (Nat.pow_le_pow_left p a) (Nat.pow_le_pow_left q b)
    simp only [mul_pow] at l
    exact le_trans (le_of_eq (by ring)) (l.trans (le_of_eq (by ring)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=a+b) hx)
  calc
    _ = x*(x^(a+b)*((y+D)^a*(x+D)^b)) := by ring
    _ ≤ x*((x+2*D)^(a+b)*(y^a*x^b)) := Nat.mul_le_mul_left _ j
    _ = x*(x+2*D)^(a+b)*(y^a*x^b) := by rw [mul_assoc]
    _ ≤ (x+2*(a+b)*(2*D))*x^(a+b)*(y^a*x^b) := Nat.mul_le_mul_right _ (pow_close h)
    _ = _ := by ring

theorem Charge.near (h : Charge f p y x u k a b) (j : Charge f p Y X u k a b)
    (hy : Ready y) (hx : Ready x) (hxy : y ≤ x) (hp : x ≤ 2*y)
    (hxX : x ≤ X) (hyY : y ≤ Y) : X-x < ht X^15 := by
  have hs := h.small.trans_le (Nat.pow_le_pow_left (ht_mono hxy) 3)
  have hw : 4*(a+b)*width x < ht x^15 := calc
    _ ≤ 4*ht x^3*ht x^10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hs.le)
    _ = 4*ht x^13 := by ring
    _ ≤ ht x^14 := absorb hx.hp (hx.bound (by decide)) (by decide)
    _ < _ := Nat.pow_lt_pow_right (hx.bound (by decide : 2 ≤ 2^22)) (by decide)
  have ht : 4*(a+b)*width x ≤ x := by
    have := hx.poly (by decide : 1 ≤ 2^22) (by decide : 15 < 400)
    omega
  have hl : X*(y^a*x^b) ≤ x*(Y^a*X^b) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero h.last.ne'
    rw [ht,pow_succ,pow_succ]
    calc
      _ = (X*x)*(y^a*x^t) := by ring
      _ ≤ (X*x)*(Y^a*X^t) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_left hyY _) (Nat.pow_le_pow_left hxX _))
      _ = _ := by ring
  have h1 : Y^a*X^b ≤ (y+width x)^a*(x+width x)^b := by
    refine j.lower.trans (h.upper.trans ?_)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_left (width_mono hxy) _) _)
  have h2 := hl.trans ((Nat.mul_le_mul_left x h1).trans (two_close hx.pos hp ht))
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos (Nat.pow_pos hy.pos) (Nat.pow_pos hx.pos))
  have h4 := hw.trans_le (Nat.pow_le_pow_left (ht_mono hxX) _)
  omega

end Blocks
