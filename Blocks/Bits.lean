module

public import Blocks.Append

/-!
# Recovering the choices from a window product
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset


variable {f g : ℕ → ℕ} {p x y i j u v c d : ℕ} {B B' C C' : Finset ℕ}

theorem pick_congr (h : ht y ∣ i → (i/ht y ∈ B ↔ i/ht y ∈ B')) :
    pick y B i = pick y B' i := by
  have e : rank (ht y) B i = rank (ht y) B' i := by
    by_cases a : ht y ∣ i
    · simp [rank,a,h a]
    · simp [rank,a]
  unfold pick
  simp only [e]

theorem put_congr (hy : Ready y) (lo : c ≤ i) (hi : i < d) (he : i < p + size y)
    (hfg : i < p → f i = g i) (ha : ∀ j ∈ active p y c d, j ∈ B ↔ j ∈ B') :
    put f p y B i = put g p y B' i := by
  rcases lt_or_ge i p with h|h
  · rw [put_old h,put_old h,hfg h]
  rw [put_new h,put_new h]
  apply pick_congr
  intro hd
  apply ha
  rw [active_iff hy,Nat.div_mul_cancel hd]
  exact ⟨(Nat.div_lt_iff_lt_mul hy.hp).mpr (show i-p < size y by omega),by omega⟩

theorem product_bits (hy : Ready y) (hc : p ≤ c) (hd : d ≤ p + size y)
    (he : seg (put f p y B) c d = seg (put f p y B') c d)
    (hj : j ∈ active p y c d) : j ∈ B ↔ j ∈ B' := by
  obtain ⟨a,b,e⟩ := (active_iff hy).mp hj
  let i := p+j*ht y
  have hm : i ∈ Ico c d := mem_Ico.mpr ⟨b,e⟩
  have h1 : j*ht y < size y := Nat.mul_lt_mul_of_pos_right a hy.hp
  have h2 : put f p y B i = pick y B (j*ht y) := by
    unfold i
    rw [put_new (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  obtain ⟨q,hq,hq1,hq2⟩ := private_prime (pick_mem hy h1 B)
  have h : q ∣ seg (put f p y B') c d := by
    rw [← he]
    exact (h2.symm ▸ hq1 : q ∣ put f p y B i).trans (dvd_prod_of_mem _ hm)
  obtain ⟨k,hk,hqk⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
  obtain ⟨l,u⟩ := mem_Ico.mp hk
  have hu : k-p < size y := by omega
  rw [put_new (hc.trans l)] at hqk
  have ht := hq2 _ (pick_mem hy hu B') hqk
  have hi := pick_equal hy hu h1 ht
  rw [hi] at ht
  exact pick_bit hy h1 ht.symm

/-- Cancel the portions in the old prefix and the following window.
Each remaining bit is visible by a prime divisor of its chosen candidate. -/
theorem Stage.bits (h : Stage f p y x) (hc : c < p+size y) (hpd : p < d)
    (hd : d ≤ p+size y+size x) (hcd : c < d)
    (he : seg (two f p y x B C) c d = seg (two f p y x B' C') c d)
    (hc' : ∀ j ∈ active (p+size y) x c d, j ∈ C ↔ j ∈ C') :
    ∀ j ∈ active p y c d, j ∈ B ↔ j ∈ B' := by
  let e := p+size y
  let l := max c p
  let r := min d e
  have h3 := h.ready.length_pos
  have hl : c ≤ l := le_max_left _ _
  have hr : r ≤ d := min_le_left _ _
  have hlr : l < r := by unfold l r e;omega
  have h4 : r ≤ p+size y := min_le_right _ _
  have hae : active p y c d = active p y l r := by
    ext j
    rw [active_iff h.ready, active_iff h.ready]
    have h5 (a : j < groups y) : j*ht y < size y :=
      Nat.mul_lt_mul_of_pos_right a h.ready.hp
    unfold l r e
    by_cases a : j < groups y
    · have := h5 a;omega
    omega
  rw [hae]
  have hfirst : seg (two f p y x B C) c l = seg (two f p y x B' C') c l := by
    apply seg_congr
    intro i h1 h2
    have a : i < p := by unfold l at h2;omega
    rw [two_old a,two_old a]
  have hlast : seg (two f p y x B C) r d = seg (two f p y x B' C') r d := by
    apply seg_congr
    intro i h1 h2
    exact put_congr h.next (le_trans (by omega : c ≤ r) h1) h2 (h2.trans_le hd)
      (by unfold r e at h1;omega) hc'
  have ha := (h.both B' C').seg_pos (hlr.le.trans (hr.trans hd)) c
  have hb := (h.both B' C').seg_pos hd r
  rw [←seg_mul _ hl (hlr.le.trans hr),←seg_mul _ hl (hlr.le.trans hr),hfirst] at he
  have he' := Nat.eq_of_mul_eq_mul_left ha he
  rw [←seg_mul _ hlr.le hr,←seg_mul _ hlr.le hr,hlast] at he'
  have he'' := Nat.eq_of_mul_eq_mul_right hb he'
  intro j hj
  refine product_bits (f:=f) h.ready (le_max_right c p) h4 ?_ hj
  exact (seg_congr (fun i _ hi => two_first (hi.trans_le h4))).symm.trans
    (he''.trans (seg_congr (fun i _ hi => two_first (hi.trans_le h4))))

end Blocks
