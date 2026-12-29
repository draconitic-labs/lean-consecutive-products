module

public import Blocks.Windows

/-!
# Choosing a word that works for every continuation
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

open scoped Classical

/-- Rejected words for at least one tuple in a family of relevant cases. -/
def excluded (f : ℕ → ℕ) (p y x : ℕ) (P : ℕ → ℕ → Prop) :=
  (casesAt f p y x P).biUnion fun ⟨u,v,c,d⟩ => bad f p y x u v c d

variable {f : ℕ → ℕ} {p y x r u v c d : ℕ} {B C : Finset ℕ} {P : ℕ → ℕ → Prop}

theorem Stage.exclude_bound (s : Stage f p y x)
    (ha : 2*(casesAt f p y x P).card < 2^r)
    (hb : ∀ c d, 4*ht y^2 ≤ touch p y c d → P c d → 2*r*ht y ≤ touch p y c d) :
    2*(excluded f p y x P).card < 2^groups y := by
  have a : (excluded f p y x P).card * 2^r ≤
      (casesAt f p y x P).card * 2^groups y := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    rintro ⟨u,v,c,d⟩ t
    obtain ⟨hd,h1,h2,h3,_⟩ := s.in_cases.mp t
    have h4 : 0 < 4 * ht y^2 := by have := s.ready.hp; positivity
    exact s.bad_card hd (h4.trans_le h1) (s.surplus h1 h2 (hb c d h1 h3))
  apply Nat.lt_of_mul_lt_mul_right (a:=2^r)
  rw [Nat.mul_assoc,mul_comm (2^groups y)]
  refine (Nat.mul_le_mul_left 2 a).trans_lt ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right ha (by positivity)

theorem Stage.exclude_short (s : Stage f p y x) :
    2*(excluded f p y x (fun c d => d-c ≤ ht y^20)).card < 2^groups y := by
  refine s.exclude_bound (r:=ht y) ?_ (fun _ _ h _ => medium h)
  exact (Nat.mul_le_mul_left 2 s.short_count).trans_lt
    ((absorb s.ready.hp (s.ready.bound (by decide)) (by decide)).trans_lt s.ready.fast)

theorem Stage.exclude_long (s : Stage f p y x) :
    2*(excluded f p y x (fun c d => ht y^8 ≤ touch p y c d)).card < 2^groups y := by
  refine s.exclude_bound (r:=100*ht y^4) ?_ (fun _ _ _ h => s.ready.huge h)
  refine (Nat.mul_le_mul_left 2 s.all_count).trans_lt ?_
  rw [mul_comm,← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by have : 0 < ht y^4 := Nat.pow_pos s.ready.hp; omega)

/-- Every continuation is permitted. Collisions not meeting these thresholds
are handled at the next step, or by the short-interval test. -/
def Survives (f : ℕ → ℕ) (p y x : ℕ) (B : Finset ℕ) : Prop :=
  ∀ ⦃C u v c d⦄, d ≤ p+size y+size x →
    4*ht y^2 ≤ touch p y c d → 8*touch (p+size y) x c d ≤ touch p y c d →
    (d-c ≤ ht y^20 ∨ ht y^8 ≤ touch p y c d) →
    ¬ Hit (two f p y x B C) u v c d

theorem Stage.survivor (s : Stage f p y x) : ∃ B, Survives f p y x B := by
  let P := fun c d => d-c ≤ ht y^20
  let Q := fun c d => ht y^8 ≤ touch p y c d
  let E := excluded f p y x
  have less : (E P ∪ E Q).card < (range (groups y)).powerset.card := by
    rw [card_powerset,card_range]
    have a : 2*(E P).card < 2^groups y := s.exclude_short
    have b : 2*(E Q).card < 2^groups y := s.exclude_long
    have := card_union_le (E P) (E Q)
    omega
  obtain ⟨B,hB,h⟩ := exists_mem_notMem_of_card_lt_card less
  refine ⟨B,?_⟩
  intro C u v c d hd h1 h2 h3 a
  have aux (R : ℕ → ℕ → Prop) (hr : R c d) : B ∈ E R := by
    refine mem_biUnion.mpr ⟨(u,v,c,d),s.in_cases.mpr ⟨hd,h1,h2,hr,B,C,a⟩,?_⟩
    exact mem_bad.mpr ⟨mem_powerset.mp hB,C,a⟩
  exact h (mem_union.mpr (h3.imp (aux P) (aux Q)))

end Blocks
