module

public import Blocks.Threshold

/-!
# Closing the short and long cases
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

variable {f : ℕ → ℕ} {p y x u v c d : ℕ} {B C : Finset ℕ}

/-- No equal products on disjoint, nonempty blocks within this prefix. -/
def Clear (f : ℕ → ℕ) (p : ℕ) :=
  ∀ ⦃u v c d⦄, d ≤ p → ¬ Hit f u v c d

lemma Frame.start (s : Frame f 0 y) : Safe f 0 y := by
  intro B u v c d hd h
  have a := s.ready
  have hc := h.cd
  have hv := h.vc
  have hu := h.uv
  by_cases l : d-c < ht y^3
  · have w : seg (put f 0 y B) c d ≤ (3*y)^(d-c) := by
      apply seg_upper
      intro i _ hi
      have := s.end_lt B i (hi.trans_le hd)
      have := a.small
      omega
    have := a.short_first l ((h.first (s.more B) hd).trans w)
    have := (put_bound (f:=f) a (Nat.zero_le u) (by omega) B).1
    omega
  have := a.tiny
  have e : ht y^3 ≤ ht y^20 := Nat.pow_le_pow_right a.hp (by decide)
  have t : ht y^8 ≤ ht y^20 := Nat.pow_le_pow_right a.hp (by decide)
  unfold Risk touch
  omega

lemma Stage.early (s : Stage f p y x) (recent : Recent f p y)
    (hd : d ≤ p+size y+size x) (hl : d-c < ht y^3) (h : Hit (two f p y x B C) u v c d) :
    v ≤ p := by
  have hu := h.uv
  have hv := h.vc
  have hc := h.cd
  have w : seg (two f p y x B C) c d ≤ (3*y)^(d-c) :=
    seg_upper fun _ _ hi => s.bounded B C (hi.trans_le hd)
  have small := s.ready.short_first hl ((h.first (s.both B C) hd).trans w)
  by_contra! big
  have bl : v-u ≤ ht y^8 := s.k_bound (b:=3) h hd hl.le
  by_cases t : u < p
  · rw [two_old t] at small
    have := recent u t (by omega)
    omega
  by_cases t' : u < p+size y
  · rw [two_first t'] at small
    have := (put_bound (f:=f) s.ready (by omega : p ≤ u) t' B).1
    omega
  have := (put_bound (f:=put f p y B) s.next (by omega : p+size y ≤ u) (by omega) C).1
  have := s.gap
  unfold two at small
  omega

lemma Step.short (s : Step f p y x) (recent : Recent f p y)
    (he : p+size y < d) (hd : d ≤ p+size y+size x) (hl : d-c < ht y^3) :
    ¬ Hit (two f p y x B C) u v c d := by
  intro h
  have hv := s.early recent hd hl h
  have hu := h.uv
  have hc := h.cd
  have pc : p ≤ c := by have := s.ready.volume; omega
  let m := max c (p+size y)
  have cm : c ≤ m := le_max_left ..
  have pm : p+size y ≤ m := le_max_right ..
  have md : m < d := max_lt hc he
  have el : seg f u v = seg (two f p y x B C) c m * seg (two f p y x B C) m d := by
    rw [seg_mul _ cm md.le, ← h.eq]
    exact seg_congr fun _ _ hi => (two_old (hi.trans_le hv)).symm
  have a i (l : c ≤ i) (t : i < m) :
      y ≤ two f p y x B C i ∧ two f p y x B C i < y+width y := by
    have z : i < p+size y := by unfold m at t; omega
    rw [two_first z]
    exact put_bound s.ready (pc.trans l) z B
  have b i (l : m ≤ i) (t : i < d) :
      x ≤ two f p y x B C i ∧ two f p y x B C i < x+width x :=
    put_bound s.next (pm.trans l) (t.trans_le hd) C
  have len := h.longer (s.both B C) hd
  apply s.valid
  refine ⟨u,v-u,m-c,d-m,by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.add_sub_of_le hu.le,el]
    exact Nat.mul_le_mul (seg_lower fun i l t => (a i l t).1) (seg_lower fun i l t => (b i l t).1)
  rw [Nat.add_sub_of_le hu.le,el]
  exact Nat.mul_le_mul (seg_upper fun i l t => (a i l t).2.le) (seg_upper fun i l t => (b i l t).2.le)

theorem Safe.commit (old : Safe f p y) (good : Survives f p y x B) :
    Clear (put f p y B) (p+size y) := by
  intro u v c d hd h
  obtain ⟨a,b⟩ := old hd h
  have e : Hit (two f p y x B ∅) u v c d :=
    h.congr fun _ hi => (two_first (hi.trans_le hd)).symm
  exact good (by omega) a (by unfold touch; omega) b e

theorem Step.advance (s : Step f p y x) (old : Safe f p y) (recent : Recent f p y)
    (good : Survives f p y x B) : Safe (put f p y B) (p+size y) x := by
  intro C u v c d hd h
  by_cases e : d ≤ p+size y
  · exact (old.commit good e (h.congr fun _ hi => put_old (hi.trans_le e))).elim
  by_cases l : d-c < ht y^3
  · exact (s.short recent (lt_of_not_ge e) hd l h).elim
  rcases s.cover (lt_of_not_ge e) hd (not_lt.mp l) with ⟨⟨a,t⟩,b⟩ | k
  · exact (good hd a b t h).elim
  exact k

end Blocks
