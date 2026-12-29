module

public import Blocks.Parameters
public import Blocks.Segments

/-!
# Elementary estimates used at every step
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset


/-- Absorb a fixed coefficient by increasing the exponent. -/
theorem absorb {h c a b : ℕ} (hp : 0 < h) (hc : c ≤ h) (hab : a < b) :
    c * h^a ≤ h^b := by
  calc
    _ ≤ h*h^a := Nat.mul_le_mul_right _ hc
    _ = h^(a+1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right hp hab

namespace Ready
variable {y x : ℕ} (hy : Ready y)
include hy

theorem hp : 0 < ht y := by have := hy.big; omega

theorem bound {c : ℕ} (hc : c ≤ 2^22) : c ≤ ht y := hc.trans hy.big

theorem poly {c a : ℕ} (hc : c ≤ 2^22) (ha : a < 400) :
    c * ht y^a < y := calc
  _ ≤ ht y^400 := absorb hy.hp (hy.bound hc) ha
  _ < 2 ^ ht y := hy.fast
  _ ≤ 2^(ht y^4) := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  _ ≤ y := ht_lower hy.pos

theorem small : 4 * width y < y :=
  hy.poly (by decide : 4 ≤ 2^22) (by decide : 10 < 400)

theorem many : 16384 * ht y^8 ≤ size y := by
  have h1 := absorb hy.hp (hy.bound (by decide : 32768 ≤ 2^22)) (by decide : 8 < 10)
  have h2 := hy.mass
  unfold width at h2
  omega

theorem length_pos : 0 < size y := by
  have hp := hy.hp
  have h := hy.many
  have : 0 < ht y ^ 8 := by positivity
  omega

theorem width_pos : 0 < width y := (hy.length_pos).trans_le (size_le y)

theorem next_ht (hx : x ≤ 2*y) : ht x ≤ 2 * ht y := by
  have := ht_step hy.pos hx
  have := hy.hp
  omega

theorem next_width (hx : x ≤ 2*y) : width x ≤ 1024 * ht y^10 := calc
  _ ≤ (2*ht y)^10 := Nat.pow_le_pow_left (hy.next_ht hx) 10
  _ = _ := by rw [mul_pow]; rfl

theorem next_many (hx : x ≤ 2*y) : 64 * ht x^8 ≤ size y := by
  have h := Nat.pow_le_pow_left (hy.next_ht hx) 8
  rw [mul_pow] at h
  have := hy.many
  omega

theorem hi : 3*y+1 ≤ 2^(18*ht y^4) := by
  have h : ht y+1 ≤ 2*ht y := by have := hy.hp; omega
  have h1 := Nat.pow_le_pow_left h 4
  rw [mul_pow] at h1
  have hp := Nat.pow_pos (n:=4) hy.hp
  calc
    _ ≤ 2^2 * 2^((ht y+1)^4) := by have := ht_upper hy.pos; omega
    _ = 2^(2 + (ht y+1)^4) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Separating short products from the neighborhood of y. -/
theorem small_base {v l Z : ℕ} (hl : l < ht y ^ 3) (hz : y ≤ Z)
    (h : v^(l+1) ≤ Z^l) : 2^(ht y) * v ≤ Z := by
  have he : ht y * (l+1) ≤ ht y^4 := by
    calc
      _ ≤ ht y * ht y ^ 3 := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  have hp := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
    ((ht_lower hy.pos).trans hz)
  rw [pow_mul] at hp
  apply le_of_not_gt
  intro hh
  have h1 := Nat.pow_lt_pow_left hh (Nat.succ_ne_zero l)
  rw [mul_pow] at h1
  have h2 := Nat.mul_le_mul hp h
  rw [mul_comm Z (Z^l), ← pow_succ] at h2
  exact h1.not_ge h2

theorem length_bound {k l b : ℕ} (hl : l ≤ ht y ^ b) (h : 2^k ≤ (3*y)^l) :
    k ≤ ht y ^ (b+5) := by
  have h1 : 2^k ≤ 2^(18*ht y^4*l) := by
    rw [pow_mul]
    exact h.trans (Nat.pow_le_pow_left (le_trans (Nat.le_succ _) hy.hi) _)
  have h2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  calc
    k ≤ _ := h2
    _ ≤ ht y ^ 5 * ht y ^ b :=
      Nat.mul_le_mul (absorb hy.hp (hy.bound (by decide)) (by decide)) hl
    _ = _ := by rw [←pow_add, add_comm]

theorem short_first {v l : ℕ} (hl : l < ht y ^ 3) (h : v^(l+1) ≤ (3*y)^l) :
    2*v < y := by
  have he := hy.small_base hl (by omega) h
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (hy.bound (by decide : 3 ≤ 2^22))
  have : 8*v ≤ 3*y := (Nat.mul_le_mul_right _ hc).trans he
  have := hy.pos
  omega

end Ready
end Blocks
