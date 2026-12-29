module

public import Blocks.Choose

/-!
# Covering every right interval by the two tests
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

variable {f : ℕ → ℕ} {p y x c d : ℕ}

/-- A hit not yet excluded must meet the threshold for choosing the
pending word. In particular it cannot end in the committed prefix. -/
def Risk (p y c d : ℕ) :=
  4*ht y^2 ≤ touch p y c d ∧ (d-c ≤ ht y^20 ∨ ht y^8 ≤ touch p y c d)

def Safe (f : ℕ → ℕ) (p y : ℕ) :=
  ∀ ⦃B u v c d⦄, d ≤ p+size y → Hit (put f p y B) u v c d → Risk p y c d

/-- Recent terms are still comparable to the next start. -/
def Recent (f : ℕ → ℕ) (p y : ℕ) :=
  ∀ i, i < p → p ≤ i + ht y^8 → y ≤ 2*f i

lemma Stage.recent (s : Stage f p y x) (B : Finset ℕ) :
    Recent (put f p y B) (p+size y) x := by
  intro i hi a
  have := s.ready.next_many s.upper
  have h := (put_bound (f:=f) s.ready (by omega : p ≤ i) hi B).1
  have := s.upper
  omega

lemma Ready.tiny {y : ℕ} (h : Ready y) : 256*ht y^2 ≤ ht y^3 :=
  absorb h.hp (h.bound (by decide)) (by decide)

lemma Ready.threshold {y : ℕ} (h : Ready y) : 4*ht y^2 ≤ ht y^8 :=
  absorb h.hp (h.bound (by decide)) (by decide)

lemma Ready.volume {y : ℕ} (h : Ready y) : ht y^3 ≤ size y :=
  (Nat.pow_le_pow_right h.hp (by decide : 3 ≤ 8)).trans (by have := h.many; omega)

lemma Stage.fit (s : Stage f p y x) : size y+size x ≤ ht y^20 := by
  have h := (size_le x).trans (s.ready.next_width s.upper)
  have l : size y ≤ ht y^10 := size_le _
  have a := absorb s.ready.hp (s.ready.bound (by decide : 1025 ≤ 2^22)) (by decide : 10 < 20)
  omega

/-- If the length is not small then one of the two windows must take
responsibility for this interval. -/
lemma Stage.cover (s : Stage f p y x) (hd : p+size y < d)
    (he : d ≤ p+size y+size x) (hl : ht y^3 ≤ d-c) :
    (Risk p y c d ∧ 8*touch (p+size y) x c d ≤ touch p y c d) ∨
    Risk (p+size y) x c d := by
  have hu := s.ready.next_many s.upper
  have hv := s.ready.many
  have h1 := s.ready.tiny
  have h2 := s.ready.threshold
  have h3 := s.next.threshold
  have h4 : ht x^2 ≤ 4*ht y^2 := by
    have := Nat.pow_le_pow_left (s.ready.next_ht s.upper) 2
    nlinarith only [this]
  have h5 : ht y^20 ≤ ht x^20 := Nat.pow_le_pow_left
    (ht_mono ((Nat.le_add_right _ _).trans s.gap)) _
  have h6 := s.fit
  unfold Risk touch
  by_cases a : c < p
  · omega
  omega

end Blocks
