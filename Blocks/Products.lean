module

public import Blocks.Chain

/-!
# Cancellation of overlaps
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

theorem rise_all (n : ℕ) : Rise terms n :=
  ⟨fun i _ => large_terms i,fun _ _ h _ => increases h⟩

theorem seg_pos (u v : ℕ) : 0 < seg terms u v :=
  (rise_all v).seg_pos le_rfl u

theorem seg_strict {u v w : ℕ} (huv : u ≤ v) (hvw : v < w) :
    seg terms u v < seg terms u w := by
  rw [← seg_mul terms huv hvw.le]
  exact lt_mul_of_one_lt_right (seg_pos u v) ((rise_all w).one_lt hvw le_rfl)

theorem no_shift {u v c d : ℕ} (hu : u < v) (hc : c < d) (a : u < c)
    (e : seg terms u v = seg terms c d) : False := by
  by_cases hv : v ≤ c
  · exact no_hit ⟨hu,hv,hc,e⟩
  have hd : v < d := by
    by_contra! t
    have le : seg terms c d ≤ seg terms c v := by
      rcases t.eq_or_lt with rfl|l
      · exact le_rfl
      exact (seg_strict hc.le l).le
    rw [← seg_mul terms a.le (by omega : c ≤ v)] at e
    have gt := lt_mul_of_one_lt_left (seg_pos c v) ((rise_all c).one_lt a le_rfl)
    exact gt.not_ge (e.le.trans le)
  rw [← seg_mul terms a.le (by omega : c ≤ v),
    ← seg_mul terms (by omega : c ≤ v) hd.le, mul_comm (seg terms u c)] at e
  exact no_hit ⟨a,by omega,hd,Nat.eq_of_mul_eq_mul_left (seg_pos c v) e⟩

theorem unique {u v c d : ℕ} (hu : u < v) (hc : c < d)
    (e : seg terms u v = seg terms c d) : u = c ∧ v = d := by
  rcases lt_trichotomy u c with a|rfl|a
  · exact (no_shift hu hc a e).elim
  · refine ⟨rfl,?_⟩
    exact le_antisymm (le_of_not_gt fun l => (seg_strict hc.le l).ne e.symm)
      (le_of_not_gt fun l => (seg_strict hu.le l).ne e)
  exact (no_shift hc hu a e.symm).elim

theorem distinct : {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Icc u v, terms i := by
  rintro ⟨u,v⟩ (hu : u ≤ v) ⟨c,d⟩ (hc : c ≤ d) e
  have eq : seg terms u (v+1) = seg terms c (d+1) := by
    have h (a b : ℕ) : Ico a (b+1) = Icc a b := by ext; simp
    simpa only [seg,h] using e
  obtain ⟨rfl,w⟩ := unique (by omega : u < v+1) (by omega : c < d+1) eq
  exact Prod.ext rfl (Nat.succ.inj w)

end Blocks
