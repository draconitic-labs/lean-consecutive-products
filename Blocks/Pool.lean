module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Private prime factors in short intervals
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset

open scoped Classical

/-- The integers we use in a window. A prime larger than the window width can
divide at most one candidate in that window. -/
def pool (y m : ℕ) := (Ico y (y+m)).filter fun x => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ∣ x

theorem mem_pool {y m x : ℕ} :
    x ∈ pool y m ↔ (y ≤ x ∧ x < y+m) ∧ ∃ p : ℕ, p.Prime ∧ m < p ∧ p ∣ x := by
  simp only [pool, mem_filter, mem_Ico]

theorem private_prime {y m x : ℕ} (hx : x ∈ pool y m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ ∀ z ∈ pool y m, p ∣ z → z = x := by
  obtain ⟨⟨h1,h2⟩,p,hp,hpm,hpx⟩ := mem_pool.mp hx
  refine ⟨p,hp,hpx,?_⟩
  intro z hz hpz
  have hz' := (mem_pool.mp hz).1
  rcases lt_trichotomy z x with h|h|h
  · have := Nat.le_of_dvd (show 0 < x-z by omega) (Nat.dvd_sub hpx hpz)
    omega
  · exact h
  · have := Nat.le_of_dvd (show 0 < z-x by omega) (Nat.dvd_sub hpz hpx)
    omega

private lemma fac_sides {s : Finset ℕ} {y m r p : ℕ} (hp : p.Prime)
    (hy : 0 < y) (hr : r ∈ Ico y (y+m)) (hs : s ⊆ Ico y (y+m))
    (hnot : r ∉ s) (hmax : ∀ x ∈ s, x.factorization p ≤ r.factorization p) :
    ∑ x ∈ s, x.factorization p ≤ 2 * ∑ i ∈ Icc 1 m, i.factorization p := by
  have hr' := mem_Ico.mp hr
  have hw (x) (hx : x ∈ s) : y ≤ x ∧ x < y+m ∧ x ≠ r := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp (hs hx)
    exact ⟨ha,hb,fun e => hnot (e ▸ hx)⟩
  have hdiv (x) (hx : x ∈ s) :
      p ^ (x.factorization p) ∣ x ∧ p ^ (x.factorization p) ∣ r := by
    have := hw x hx
    exact ⟨(hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl,
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (hmax x hx)⟩
  rw [← sum_filter_add_sum_filter_not s (fun x => x < r), two_mul]
  apply Nat.add_le_add
  · refine sum_le_sum_of_injOn (fun x => r-x) ?_ ?_ ?_ (by intros; omega)
    · intro x hx z hz e
      have hh := (mem_filter.mp hx).2
      have hi := (mem_filter.mp hz).2
      dsimp at e
      omega
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨hx,hxr⟩ := mem_filter.mp hx
      have := hw x hx
      exact mem_Icc.mpr (by omega)
    · intro x hx
      obtain ⟨hx,hxr⟩ := mem_filter.mp hx
      obtain ⟨a,b⟩ := hdiv x hx
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_sub b a)
  · refine sum_le_sum_of_injOn (fun x => x-r) ?_ ?_ ?_ (by intros; omega)
    · intro x hx z hz e
      have hh := (mem_filter.mp hx).2
      have hi := (mem_filter.mp hz).2
      dsimp at e
      omega
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨hx,hxr⟩ := mem_filter.mp hx
      have := hw x hx
      exact mem_Icc.mpr (by omega)
    · intro x hx
      obtain ⟨hx,hxr⟩ := mem_filter.mp hx
      have := hw x hx
      obtain ⟨a,b⟩ := hdiv x hx
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_sub a b)


theorem pool_le (y m : ℕ) : (pool y m).card ≤ m := by
  unfold pool
  exact (card_filter_le _ _).trans (by simp)

/-- Remove a point of maximum valuation for each small prime. The product of
the remaining smooth numbers divides the square of the factorial, by comparing
to the distances on each side of the removed point. -/
theorem pool_loss {y m : ℕ} (hy : 0 < y) (hm : 0 < m) :
    ∃ N : ℕ, m ≤ (pool y m).card + m.primeCounting + N ∧ y^N ≤ (m^m)^2 := by
  have hn : (Ico y (y+m)).Nonempty := ⟨y, mem_Ico.mpr (by omega)⟩
  choose r hr hmax using fun p : ℕ =>
    exists_max_image (Ico y (y+m)) (fun z => z.factorization p) hn
  let t := pool y m ∪ m.primesLE.image r
  let s := Ico y (y+m) \ t
  have hs : s ⊆ Ico y (y+m) := sdiff_subset
  refine ⟨s.card, ?_, ?_⟩
  · have hsub : Ico y (y+m) ⊆ t ∪ s := by
      intro z hz
      by_cases h : z ∈ t
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,h⟩)
    have h := (card_le_card hsub).trans (card_union_le t s)
    have ht : t.card ≤ (pool y m).card + m.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    simpa using h.trans (Nat.add_le_add_right ht s.card)
  have hs' (i) (hi : i ∈ s) : i ≠ 0 := by
    have := mem_Ico.mp (hs hi)
    omega
  have hu (i) (hi : i ∈ Icc 1 m) : i ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hi).1
  have hv : (∏ i ∈ Icc 1 m, i) ^ 2 ≠ 0 :=
    pow_ne_zero _ (prod_ne_zero_iff.mpr hu)
  have hd : (∏ z ∈ s, z) ∣ (∏ i ∈ Icc 1 m, i) ^ 2 := by
    apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hs') hv).mp
    intro p
    rw [Nat.factorization_prod_apply hs', Nat.factorization_pow, Finsupp.smul_apply,
        smul_eq_mul, Nat.factorization_prod_apply hu]
    by_cases hp : p.Prime ∧ p ≤ m
    · apply fac_sides hp.1 hy (hr p) hs
      · intro h
        exact (mem_sdiff.mp h).2 (mem_union_right _ (mem_image_of_mem r
          (Nat.mem_primesLE.mpr ⟨hp.2,hp.1⟩)))
      · exact fun z hz => hmax p z (hs hz)
    · suffices ∑ z ∈ s, z.factorization p = 0 by rw [this]; exact Nat.zero_le _
      refine sum_eq_zero fun z hz => (Nat.factorization_eq_zero_iff z p).mpr ?_
      by_cases h : p.Prime
      · refine Or.inr (Or.inl fun hd => (mem_sdiff.mp hz).2 (mem_union_left _
          (mem_pool.mpr ⟨mem_Ico.mp (hs hz),p,h,lt_of_not_ge (fun he => hp ⟨h,he⟩),hd⟩)))
      exact Or.inl h
  calc
    y ^ s.card = ∏ _z ∈ s, y := by rw [prod_const]
    _ ≤ ∏ z ∈ s, z := prod_le_prod fun z hz => (mem_Ico.mp (hs hz)).1
    _ ≤ (∏ i ∈ Icc 1 m, i) ^ 2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd
    _ ≤ (∏ _i ∈ Icc 1 m, m) ^ 2 :=
      Nat.pow_le_pow_left (prod_le_prod fun i hi => (mem_Icc.mp hi).2) _
    _ = (m^m)^2 := by simp

end Blocks
