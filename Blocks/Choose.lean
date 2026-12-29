module

public import Blocks.Waste

/-!
# The first permitted start for the following window
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

variable {f t : ℕ → ℕ} {p y x : ℕ} {D : Finset ℕ}

def mark (t : ℕ → ℕ) (y : ℕ) := fun a => if a ≤ y then t a else y

def skips (D : Finset ℕ) (y x : ℕ) := D ∪ Ico (y+width y) x

theorem History.card (h : History f p y D t) (hy : Ready y) :
    (skips D y x).card = D.card + (x-(y+width y)) := by
  have h1 : Disjoint D (Ico (y+width y) x) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have := h.le _ ha
    have := (mem_Ico.mp hb).1
    have := hy.width_pos
    omega
  rw [skips,card_union_of_disjoint h1,Nat.card_Ico]

theorem History.mark (h : History f p y D t) (hy : Large y) (hx : y+width y ≤ x)
    (he : x ≤ 2*y) (hj : ∀ z, y+width y ≤ z → z < x → Reject f p y z) :
    History f p x (skips D y x) (Blocks.mark t y) := by
  have ha : ∀ z ∈ D, t z ≤ y := fun z hz =>
    (le_trans (Nat.le_add_right _ _) (h.data z hz).2.2.1).trans (h.le _ hz)
  have hb := hy.here.width_pos
  have hc (z) (hz : z ∈ skips D y x) : z ∈ D ∨ y+width y ≤ z ∧ z < x := by
    simpa only [skips,mem_union,mem_Ico] using hz
  have hd (z) (hz : z ∈ skips D y x) (hl : z ≤ y) : z ∈ D := (hc z hz).resolve_right (by omega)
  constructor
  · intro z hz
    rcases hc z hz with a|a
    · have := h.le z a; omega
    omega
  · intro u a v b q
    unfold Blocks.mark
    by_cases hu : u ≤ y
    · rw [ite_eq_left hu]
      by_cases hv : v ≤ y
      · rw [ite_eq_left hv]
        exact h.mono _ (hd _ a hu) _ (hd _ b hv) q
      rw [ite_eq_right hv]
      exact ha _ (hd _ a hu)
    rw [ite_eq_right hu,ite_eq_right (by omega : ¬v ≤ y)]
  intro z hz
  unfold Blocks.mark
  by_cases hl : z ≤ y
  · rw [ite_eq_left hl]
    exact h.data _ (hd _ hz hl)
  rw [ite_eq_right hl]
  obtain ⟨a,b⟩ := (hc z hz).resolve_left (fun e => hl (h.le z e))
  exact ⟨hy.here,hy z (by omega),a,b.le.trans he,hj z a b⟩

structure Step (f : ℕ → ℕ) (p y x : ℕ) : Prop extends Stage f p y x where
  valid : ¬ Reject f p y x
  first : ∀ z, y+width y ≤ z → z < x → Reject f p y z

theorem History.choose (h : History f p y D t) (hy : Large y) (g : Frame f p y) :
    ∃ x, Step f p y x := by
  classical
  have hw := hy.here.small
  have w : ∃ x, y+width y ≤ x ∧ x ≤ 2*y ∧ ¬ Reject f p y x := by
    by_contra! e
    have a := h.mark hy (by omega : y+width y ≤ 2*y) le_rfl
      (fun z l r => e z l r.le)
    have b := a.sparse g.rise (hy _ (by omega))
    rw [h.card hy.here] at b
    omega
  let x := Nat.find w
  obtain ⟨a,b,c⟩ := Nat.find_spec w
  refine ⟨x,⟨⟨g,hy x (by unfold x;omega),a,b⟩,c,?_⟩⟩
  intro z l r
  by_contra e
  exact Nat.find_min w r ⟨l,r.le.trans b,e⟩

end Blocks
