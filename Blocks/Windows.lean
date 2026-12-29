module

public import Blocks.Nearby

/-!
# Counting pairs of intervals with a possible collision
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

open scoped Classical

abbrev Ends := ℕ × ℕ × ℕ × ℕ

/-- Tuples of endpoints admitted by a predicate on the right interval.
An actual collision for at least one pair of words is required. -/
def casesAt (f : ℕ → ℕ) (p y x : ℕ) (P : ℕ → ℕ → Prop) : Finset Ends :=
  let r := range (3*y+1)
  (r ×ˢ r ×ˢ r ×ˢ r).filter fun ⟨u,v,c,d⟩ =>
    d ≤ p+size y+size x ∧ 4*ht y^2 ≤ touch p y c d ∧
    8*touch (p+size y) x c d ≤ touch p y c d ∧ P c d ∧
    ∃ B C, Hit (two f p y x B C) u v c d

variable {f : ℕ → ℕ} {p y x u v c d i j m : ℕ} {P : ℕ → ℕ → Prop}

theorem Stage.in_cases (s : Stage f p y x) :
    (u,v,c,d) ∈ casesAt f p y x P ↔
    d ≤ p+size y+size x ∧ 4*ht y^2 ≤ touch p y c d ∧
    8*touch (p+size y) x c d ≤ touch p y c d ∧ P c d ∧
    ∃ B C, Hit (two f p y x B C) u v c d := by
  refine ⟨fun a => (mem_filter.mp a).2,fun a => mem_filter.mpr ⟨?_,a⟩⟩
  obtain ⟨hd,_,_,_,B,C,h⟩ := a
  have := h.uv
  have := h.vc
  have := h.cd
  have := s.count
  simp only [mem_product,mem_range]
  omega

theorem Stage.all_count (s : Stage f p y x) :
    (casesAt f p y x P).card ≤ 2^(72*ht y^4) := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_product,card_product,card_range]
  calc
    _ = (3*y+1)^4 := by ring
    _ ≤ (2^(18*ht y^4))^4 := Nat.pow_le_pow_left s.ready.hi _
    _ = _ := by rw [←pow_mul];congr 1;ring

theorem eq_of_close_mod (h : i ≤ j) (hl : j-i < m) (he : i%m = j%m) : i = j := by
  have h1 := Nat.mod_add_div i m
  have h2 := Nat.mod_add_div j m
  by_cases t : i/m < j/m
  · have a := Nat.mul_le_mul_left m (show i/m+1 ≤ j/m from t)
    rw [Nat.mul_add, Nat.mul_one] at a
    omega
  have := Nat.mul_le_mul_left m (not_lt.mp t)
  omega

def code (p h : ℕ) : Ends → ℕ × ℕ × ℕ × ℕ × ℕ
  | (u,v,c,d) => (v%(h^34),v-p,v-u,c-(p-h^20),d-c)

def shortCases (f : ℕ → ℕ) (p y x : ℕ) :=
  casesAt f p y x (fun c d => d-c ≤ ht y^20)

theorem Stage.short_count (s : Stage f p y x) :
    (shortCases f p y x).card ≤ ht y^113 := by
  let h := ht y
  let R := range (h^34) ×ˢ range (h^11) ×ˢ range (h^26) ×ˢ range (h^21) ×ˢ range (h^21)
  have a : 2 ≤ h := s.ready.bound (by decide)
  have b : 0 < h := s.ready.hp
  have hh : 0 < 4*h^2 := by positivity
  have low {u v c d} (t : (u,v,c,d) ∈ shortCases f p y x) :
      c < p+size y ∧ p-h^20 ≤ c := by
    obtain ⟨hd,ha,_,hl,_⟩ := s.in_cases.mp t
    change d-c ≤ h^20 at hl
    change 4*h^2 ≤ touch p y c d at ha
    unfold touch at ha
    omega
  have hR : R.card = h^113 := by
    simp only [R,card_product,card_range,←pow_add]
  change _ ≤ h^113
  rw [← hR]
  apply card_le_card_of_injOn (code p h)
  · rintro ⟨u,v,c,d⟩ t
    have hc := (low t).1
    obtain ⟨hd,_,_,hl,B,C,k⟩ := s.in_cases.mp t
    have hlk : v-u ≤ h^25 := s.k_bound k hd hl
    have hvc := k.vc
    have hm : size y ≤ h^10 := size_le y
    have hm' : h^10 ≤ h^20 := Nat.pow_le_pow_right b (by decide)
    have hx : 2*h^20 ≤ h^21 := absorb b a (by decide)
    change d-c ≤ h^20 at hl
    change code p h (u,v,c,d) ∈ R
    simp only [code,R,mem_product,mem_range]
    have h1 : h^10 < h^11 := Nat.pow_lt_pow_right a (by decide)
    have h2 : h^25 < h^26 := Nat.pow_lt_pow_right a (by decide)
    have h3 : h^20 < h^21 := Nat.pow_lt_pow_right a (by decide)
    exact ⟨Nat.mod_lt _ (by positivity),by omega⟩
  rintro ⟨u,v,c,d⟩ t ⟨w,z,i,j⟩ t' e
  have c1 := (low t).2
  have c2 := (low t').2
  obtain ⟨hd,_,_,hl,B,C,k⟩ := s.in_cases.mp t
  obtain ⟨_,_,_,_,B',C',k'⟩ := s.in_cases.mp t'
  simp only [code,Prod.mk.injEq] at e
  obtain ⟨er,ep,ek,ec,ed⟩ := e
  have : c = i := by omega
  subst i
  have : d = j := by have := k.cd; have := k'.cd; omega
  subst j
  have ev : v = z := by
    by_cases a : p < v ∨ p < z
    · omega
    rcases le_total v z with q|q
    · exact eq_of_close_mod q (s.nearby k k' hd hl ek q (by omega)) er
    exact (eq_of_close_mod q (s.nearby k' k hd hl ek.symm q (by omega)) er.symm).symm
  have eu : u = w := by have := k.uv; have := k'.uv; omega
  rw [eu,ev]

end Blocks
