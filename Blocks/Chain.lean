module

public import Blocks.Close

/-!
# A chain of compatible prefixes
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset Filter

/-- The start value y is already fixed, while the window at y has
not yet been committed. D records the gaps between complete windows. -/
structure State where
  f : ℕ → ℕ
  p : ℕ
  y : ℕ
  D : Finset ℕ
  t : ℕ → ℕ
  large : Large y
  frame : Frame f p y
  recent : Recent f p y
  safe : Safe f p y
  history : History f p y D t
  clear : Clear f p

structure Follows (s z : State) : Prop where
  length : z.p = s.p + size s.y
  gap : s.y + width s.y ≤ z.y
  upper : z.y ≤ 2*s.y
  skipped : z.D.card = s.D.card + (z.y-(s.y+width s.y))
  agree : ∀ i, i < s.p → z.f i = s.f i

theorem initial : Nonempty State := by
  obtain ⟨y,h⟩ := eventually_large.exists
  let f := fun _ : ℕ => 0
  have s : Frame f 0 y :=
    ⟨h.here,⟨by simp,by simp⟩,by simp⟩
  exact ⟨⟨f,0,y,∅,id,h,s,by simp [Recent],s.start,
    ⟨by simp,by simp,by simp⟩,by
      intro u v c d e a
      have := a.cd
      omega⟩⟩

theorem State.further (s : State) : ∃ z, Follows s z := by
  obtain ⟨x,h⟩ := s.history.choose s.large s.frame
  obtain ⟨B,b⟩ := h.survivor
  have e := s.history.mark s.large h.gap h.upper h.first
  have a := s.history.card (x:=x) s.frame.ready
  let z : State :=
    { f := put s.f s.p s.y B
      p := s.p + size s.y
      y := x
      D := skips s.D s.y x
      t := mark s.t s.y
      large := s.large.mono ((Nat.le_add_right ..).trans h.gap)
      frame := h.extend B
      recent := h.recent B
      safe := h.advance s.safe s.recent b
      history := e.lift (Nat.le_add_right ..) le_rfl fun _ l => (put_old l).symm
      clear := s.safe.commit b }
  exact ⟨z,rfl,h.gap,h.upper,a,fun _ l => put_old l⟩

def run : ℕ → State
  | 0 => initial.some
  | n+1 => (run n).further.choose

theorem step (n : ℕ) : Follows (run n) (run (n+1)) := by
  rw [run]
  exact (run n).further.choose_spec

theorem lengths : StrictMono (fun n => (run n).p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (step n).length.symm ▸ Nat.lt_add_of_pos_right (run n).frame.ready.length_pos

theorem starts : StrictMono (fun n => (run n).y) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (Nat.lt_add_of_pos_right (run n).frame.ready.width_pos).trans_le (step n).gap

def terms (i : ℕ) := (run (i+1)).f i

theorem compatible {n k i : ℕ} (hn : n ≤ k) (hi : i < (run n).p) :
    (run k).f i = (run n).f i := by
  induction k, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact ((step k).agree i (hi.trans_le (lengths.monotone hk))).trans ih

theorem stabilize {n i : ℕ} (hi : i < (run n).p) : terms i = (run n).f i := by
  rcases le_total n (i+1) with h|h
  · exact compatible h hi
  exact (compatible h (lengths.id_le (i+1))).symm

theorem increases : StrictMono terms := by
  intro i j h
  have hj : j < (run (j+1)).p := lengths.id_le _
  rw [stabilize (h.trans hj), stabilize hj]
  exact (run _).frame.rise.inc i j h hj

theorem large_terms (i : ℕ) : 2 ≤ terms i := (run _).frame.rise.large _ (lengths.id_le (i+1))

theorem no_hit {u v c d : ℕ} : ¬ Hit terms u v c d := by
  intro h
  have hd : d ≤ (run d).p := lengths.id_le d
  exact (run d).clear hd (h.congr fun _ hi => stabilize (hi.trans_le hd))

end Blocks
