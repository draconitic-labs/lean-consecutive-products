module

public import Blocks.Charge

/-!
# Counting skipped integers throughout the construction
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

/-- t x records the pending start at which x was rejected. This history
continues to give valid charges as the prefix grows. -/
structure History (f : ℕ → ℕ) (p Y : ℕ) (D : Finset ℕ) (t : ℕ → ℕ) : Prop where
  le : ∀ x ∈ D, x ≤ Y
  mono : ∀ x ∈ D, ∀ z ∈ D, x ≤ z → t x ≤ t z
  data : ∀ x ∈ D, Ready (t x) ∧ Ready x ∧ t x + width (t x) ≤ x ∧
    x ≤ 2*t x ∧ Reject f p (t x) x

variable {f g t : ℕ → ℕ} {p q X Y : ℕ} {D : Finset ℕ}

theorem History.lift (h : History f p Y D t) (hp : p ≤ q) (hy : Y ≤ X)
    (he : ∀ i, i < p → f i = g i) : History g q X D t := by
  refine ⟨fun x a => (h.le x a).trans hy,h.mono,?_⟩
  intro x a
  obtain ⟨r,s,b,c,u,k,i,j,z⟩ := h.data _ a
  exact ⟨r,s,b,c,u,k,i,j,z.lift hp he⟩

theorem History.density (h : History f p X D t) (r : Rise f p) (hX : Ready X) :
    D.card * 2 ^ ht X ≤ 2*X * ht X^30 := by
  classical
  have data (x) (hx : x ∈ D) : ∃ u k i j, Charge f p (t x) x u k i j :=
    (h.data _ hx).2.2.2.2
  choose! u k i j a using data
  let H := ht X
  let F x := (u x,k x,i x,j x,x % H^15)
  let L := (2*X) / (2^H)
  let R := range L ×ˢ range (H^9) ×ˢ range (H^3) ×ˢ range (H^3) ×ˢ range (H^15)
  have hh : 1 < H := hX.bound (by decide)
  have hp : 0 < 2^H := by positivity
  have bound (x z) (hx : x ∈ D) (hz : z ∈ D) (he : F x = F z) (hl : x ≤ z) : x = z := by
    simp only [F,Prod.mk.injEq] at he
    obtain ⟨e1,e2,e3,e4,e5⟩ := he
    have az := a z hz
    rw [←e1,←e2,←e3,←e4] at az
    obtain ⟨b,c,d,e,_⟩ := h.data x hx
    have ne := (a x hx).near az b c (by omega) e hl (h.mono x hx z hz hl)
    exact eq_of_close_mod hl (ne.trans_le (Nat.pow_le_pow_left (ht_mono (h.le z hz)) _)) e5
  have hc : D.card ≤ R.card := by
    apply card_le_card_of_injOn F
    · intro x hx
      obtain ⟨_,b,c,_,_⟩ := h.data x hx
      obtain ⟨l,m,q,z⟩ := (a x hx).bounds r c b hX (h.le x hx)
      change F x ∈ R
      simp only [F,R,mem_product,mem_range]
      refine ⟨?_,m.trans_lt (Nat.pow_lt_pow_right hh (by decide)),q,z,
        Nat.mod_lt _ (by have := hX.hp;unfold H;positivity)⟩
      exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm];exact l)
    intro x hx z hz he
    rcases le_total x z with hl|hl
    · exact bound x z hx hz he hl
    exact (bound z x hz hx he.symm hl).symm
  have hr : R.card = L * H^30 := by simp only [R,card_product,card_range,←pow_add]
  rw [hr] at hc
  exact (Nat.mul_le_mul_right _ hc).trans (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))

theorem History.sparse (h : History f p X D t) (r : Rise f p) (hX : Ready X) :
    8 * D.card < X := by
  have a := h.density r hX
  have b : 16 * ht X^30 < 2^ht X :=
    (absorb hX.hp (hX.bound (by decide)) (by decide)).trans_lt hX.fast
  have c := Nat.mul_lt_mul_of_pos_left b hX.pos
  apply Nat.lt_of_mul_lt_mul_right (a:=2^ht X)
  nlinarith only [a,c]

end Blocks
