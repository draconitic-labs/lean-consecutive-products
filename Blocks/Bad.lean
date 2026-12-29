module

public import Blocks.Bits
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-!
# The fraction excluded for a fixed pair of intervals
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

open scoped Classical

variable {f : ℕ → ℕ} {p y x u v c d r : ℕ} {B C : Finset ℕ}

/-- Words that can participate in a collision for some continuation. -/
def bad (f : ℕ → ℕ) (p y x u v c d : ℕ) :=
  (range (groups y)).powerset.filter fun B =>
    ∃ C, Hit (two f p y x B C) u v c d

theorem mem_bad : B ∈ bad f p y x u v c d ↔
    B ⊆ range (groups y) ∧ ∃ C, Hit (two f p y x B C) u v c d := by
  rw [bad,mem_filter,mem_powerset]

/-- Store all bits outside the right interval. Inside, one needs to store only
the bits of the following window in a witness to the collision. -/
theorem Stage.bad_card (s : Stage f p y x) (hd : d ≤ p + size y + size x)
    (ht : 0 < touch p y c d)
    (hr : (active (p+size y) x c d).card + r ≤ (active p y c d).card) :
    (bad f p y x u v c d).card * 2^r ≤ 2^groups y := by
  let A := active p y c d
  let Q := active (p+size y) x c d
  let R := range (groups y)
  have hA : A ⊆ R := active_sub s.ready _ _ _
  have hc : c < p+size y := by unfold touch at ht; omega
  have hp : p < d := by unfold touch at ht; omega
  let w B := Classical.epsilon fun C => Hit (two f p y x B C) u v c d
  have hw (B) (hB : B ∈ bad f p y x u v c d) :
      Hit (two f p y x B (w B)) u v c d :=
    Classical.epsilon_spec (mem_bad.mp hB).2
  have count : (bad f p y x u v c d).card ≤
      ((R \ A).powerset ×ˢ Q.powerset).card := by
    apply card_le_card_of_injOn (fun B => (B \ A, w B ∩ Q))
    · intro B hB
      exact mem_product.mpr ⟨mem_powerset.mpr
        (sdiff_subset_sdiff (mem_bad.mp hB).1 (Subset.refl A)),
        mem_powerset.mpr inter_subset_right⟩
    intro B hB T hT he
    have he1 : B \ A = T \ A := congrArg Prod.fst he
    have he2 : w B ∩ Q = w T ∩ Q := congrArg Prod.snd he
    have outer (j) (h : j ∉ A) : j ∈ B ↔ j ∈ T := by
      simpa [h] using Finset.ext_iff.mp he1 j
    have future (j) (h : j ∈ Q) : j ∈ w B ↔ j ∈ w T := by
      simpa [h] using Finset.ext_iff.mp he2 j
    have h := hw B hB
    have same : seg (two f p y x B (w B)) u v = seg (two f p y x T (w T)) u v := by
      apply seg_congr
      intro i h1 h2
      have hi := h2.trans_le h.vc
      rw [two_first (hi.trans hc),two_first (hi.trans hc)]
      apply put_congr s.ready h1 h2 (hi.trans hc) (fun _ => rfl)
      intro j hj
      exact outer j fun e => (not_lt_of_ge ((active_iff s.ready).mp e).2.1)
        (((active_iff s.ready).mp hj).2.2.trans_le h.vc)
    have inside := s.bits hc hp hd h.cd (h.eq.symm.trans (same.trans (hw T hT).eq)) future
    ext j
    exact if hj : j ∈ A then inside j hj else outer j hj
  rw [card_product, card_powerset, card_powerset, card_sdiff_of_subset hA, card_range] at count
  refine (Nat.mul_le_mul_right _ count).trans ?_
  rw [←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a := card_le_card hA
  rw [show R = range (groups y) from rfl,card_range] at a
  change Q.card + r ≤ A.card at hr
  omega

/-- Encountering a sufficiently large part of this window and only a small
part of the following one gives a surplus of independent choices. -/
theorem Stage.surplus (s : Stage f p y x)
    (ha : 4 * ht y ^ 2 ≤ touch p y c d)
    (hb : 8 * touch (p+size y) x c d ≤ touch p y c d)
    (hr : 2 * r * ht y ≤ touch p y c d) :
    (active (p+size y) x c d).card + r ≤ (active p y c d).card := by
  have h1 := (active_count s.ready p c d).1
  have h2 := (active_count s.next (p+size y) c d).2
  have h3 := s.ready.next_ht s.upper
  have h4 : ht y ≤ ht x := ht_mono ((Nat.le_add_right _ _).trans s.gap)
  have h5 := (Nat.mul_le_mul_left _ h4).trans h2
  have h6 : 2 * ht y ≤ ht y^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (s.ready.bound (by decide))
  apply Nat.le_of_mul_le_mul_right _ s.ready.hp
  rw [Nat.add_mul]
  rw [Nat.mul_assoc] at hr
  omega

theorem medium {y c d p : ℕ} (ha : 4 * ht y ^ 2 ≤ touch p y c d) :
    2 * ht y * ht y ≤ touch p y c d := by rw [Nat.mul_assoc,←sq]; omega

theorem Ready.huge {y c d p : ℕ} (h : Ready y) (ha : ht y ^ 8 ≤ touch p y c d) :
    2 * (100 * ht y ^ 4) * ht y ≤ touch p y c d := by
  refine le_trans ?_ ha
  calc
    _ = 200 * ht y ^ 5 := by ring
    _ ≤ _ := absorb h.hp (h.bound (by decide)) (by decide)

end Blocks
