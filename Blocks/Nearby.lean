module

public import Blocks.Bad

/-!
# Short intervals restrict the possible left endpoints
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

variable {f : ℕ → ℕ} {p y x u v w z c d i : ℕ} {B C B' C' : Finset ℕ}

theorem Stage.k_bound (s : Stage f p y x) {b : ℕ}
    (h : Hit (two f p y x B C) u v c d) (hd : d ≤ p+size y+size x) (hl : d-c ≤ ht y^b) :
    v-u ≤ ht y^(b+5) := by
  refine s.ready.length_bound hl ?_
  have hm := (s.both B C).lower ((h.vc.trans h.cd.le).trans hd) u
  rw [h.eq] at hm
  exact hm.trans (seg_upper fun _ _ h2 => s.bounded B C (h2.trans_le hd))

theorem Stage.changed (s : Stage f p y x) (hi : i < p+size y+size x) :
    y * two f p y x B C i ≤ (y+width x) * two f p y x B' C' i := by
  rcases lt_or_ge i p with h|h
  · rw [two_old h,two_old h]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hyx := (Nat.le_add_right _ _).trans s.gap
  rcases lt_or_ge i (p+size y) with a|a
  · rw [two_first a,two_first a]
    obtain ⟨_,h1⟩ := put_bound (f:=f) s.ready h a B
    obtain ⟨h2,_⟩ := put_bound (f:=f) s.ready h a B'
    rw [mul_comm (y+width x)]
    exact Nat.mul_le_mul h2 (h1.le.trans (Nat.add_le_add_left (width_mono hyx) _))
  have h1 := (put_bound (f:=put f p y B) s.next a hi C).2
  have h2 := (put_bound (f:=put f p y B') s.next a hi C').1
  calc
    _ ≤ y * (x+width x) := Nat.mul_le_mul_left _ h1.le
    _ ≤ (y+width x)*x := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem Stage.radius (s : Stage f p y x) (hl : d-c ≤ ht y^20) :
    2*(d-c)*width x < ht y^34 ∧ 2*(d-c)*width x ≤ y := by
  have a : 2*(d-c)*width x ≤ ht y ^ 32 := calc
    _ ≤ 2*ht y^20*(1024*ht y^10) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl) (s.ready.next_width s.upper)
    _ = 2048*ht y^30 := by ring
    _ ≤ _ := absorb s.ready.hp (s.ready.bound (by decide)) (by decide)
  have b := s.ready.poly (by decide : 1 ≤ 2^22) (by decide : 32 < 400)
  have e : 1 < ht y := s.ready.bound (by decide)
  exact ⟨a.trans_lt (Nat.pow_lt_pow_right e (by decide)),by omega⟩

theorem Stage.nearby (s : Stage f p y x)
    (h : Hit (two f p y x B C) u v c d)
    (h' : Hit (two f p y x B' C') w z c d)
    (hd : d ≤ p+size y+size x) (hl : d-c ≤ ht y^20)
    (he : v-u = z-w) (hv : v ≤ z) (hz : z ≤ p) : z-v < ht y^34 := by
  have a := h.uv
  have b := h'.uv
  have huw : u ≤ w := by omega
  have l := s.rise.shift a huw hz he (s.lt _ (by omega : u < p)).le
  have e1 : seg f u v = seg (two f p y x B C) c d :=
    (seg_congr (fun _ _ h2 => (two_old (h2.trans_le (hv.trans hz))).symm)).trans h.eq
  have e2 : seg f w z = seg (two f p y x B' C') c d :=
    (seg_congr (fun _ _ h2 => (two_old (h2.trans_le hz)).symm)).trans h'.eq
  obtain ⟨h1,h2⟩ := s.radius hl
  have j : y * seg f w z ≤ (y+2*(d-c)*width x) * seg f u v := by
    rw [e2,e1]
    exact seg_close s.ready.pos h2 fun _ _ hi => s.changed (hi.trans_le hd)
  have := Nat.le_of_mul_le_mul_right (l.trans j) (s.rise.seg_pos (hv.trans hz) u)
  omega

end Blocks
