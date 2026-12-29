module

public import Blocks.Chain
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A uniform estimate up to every integer cutoff
-/

@[expose] public section
noncomputable section
namespace Blocks

open Filter

theorem starts_top : Tendsto (fun i => (run i).y) atTop atTop :=
  starts.tendsto_atTop

/-- Complete windows cost at most 1/K times the retained length, plus
a fixed initial error and the gaps before the next starts. -/
theorem budget (K : ℕ) : ∃ C : ℕ, ∀ i,
    K*(run i).y ≤ (K+1)*(run i).p + C + K*(run i).D.card := by
  obtain ⟨n,h⟩ := eventually_atTop.mp (starts_top.eventually (capacity K))
  refine ⟨K*(run n).y,fun i => ?_⟩
  rcases le_total i n with h'|h'
  · have := Nat.mul_le_mul_left K (starts.monotone h')
    omega
  induction i, h' using Nat.le_induction with
  | base => omega
  | succ i hi ih =>
    have hs := step i
    have e : K*(run (i+1)).y =
        K*(run i).y + K*width (run i).y + K*((run (i+1)).y-((run i).y+width (run i).y)) := by
      rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_of_le hs.gap]
    rw [e,hs.length,hs.skipped,Nat.mul_add (K+1),Nat.mul_add K (run i).D.card]
    have := h i hi
    omega

theorem gap_loss (K : ℕ) : ∀ᶠ i in atTop, K*(run (i+1)).D.card ≤ (run i).y := by
  have t : Tendsto (fun i => ht (run (i+1)).y) atTop atTop :=
    ht_tendsto.comp (starts_top.comp (tendsto_add_atTop_nat 1))
  filter_upwards [t.eventually (polynomial_loss (4*K) 30)] with i hi
  let s := run (i+1)
  have h := s.history.density s.frame.rise s.frame.ready
  have b : s.y ≤ 2*(run i).y := (step i).upper
  change 4*K * ht s.y^30 < 2^ht s.y at hi
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ ht s.y)
  calc
    _ = K*(s.D.card * 2^ht s.y) := Nat.mul_assoc ..
    _ ≤ K*(2*s.y * ht s.y^30) := Nat.mul_le_mul_left _ h
    _ ≤ K*(2*(2*(run i).y) * ht s.y^30) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))
    _ = (run i).y * (4*K * ht s.y^30) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hi.le

theorem width_loss (K : ℕ) : ∀ᶠ i in atTop, K*width (run i).y ≤ (run i).y := by
  filter_upwards [(ht_tendsto.comp starts_top).eventually (polynomial_loss K 10)] with i hi
  have a : 0 < (run i).y := by have := (run i).frame.ready.low; omega
  exact hi.le.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)).trans (ht_lower a))

theorem account (K : ℕ) : ∀ᶠ i in atTop,
    K*(run (i+1)).y ≤ K*(run i).p + 4*(run i).y := by
  obtain ⟨C,h⟩ := budget K
  filter_upwards [gap_loss K,width_loss (K+1),starts_top.eventually (eventually_ge_atTop C)]
    with i hg hw hc
  have hl : (run i).p ≤ (run i).y := by
    by_cases t : (run i).p = 0
    · omega
    have a := (run i).frame.rise.index (j:=(run i).p-1) (by omega)
    have b := (run i).frame.lt ((run i).p-1) (by omega)
    omega
  have z := h (i+1)
  rw [(step i).length,Nat.mul_add,Nat.add_mul K 1,one_mul] at z
  have := (Nat.mul_le_mul_left (K+1) (size_le (run i).y)).trans hw
  omega

theorem locate {n j : ℕ} (h : (run j).y ≤ n) :
    ∃ i ≥ j, (run i).y ≤ n ∧ n < (run (i+1)).y := by
  have e : ∃ k, n < (run k).y := ⟨n+1,starts.id_le (n+1)⟩
  let k := Nat.find e
  have hk : n < (run k).y := Nat.find_spec e
  have b : j < k := starts.lt_iff_lt.mp (h.trans_lt hk)
  refine ⟨k-1,by omega,not_lt.mp (Nat.find_min e (by change k-1 < k; omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]

def count (n : ℕ) := (Set.range terms ∩ Set.Iio n).ncard

theorem total_nat (n : ℕ) : (Set.Iio n).ncard = n := by
  rw [← show (↑(Finset.range n) : Set ℕ) = Set.Iio n by ext; simp]
  rw [Set.ncard_coe_finset, Finset.card_range]

theorem count_le (n : ℕ) : count n ≤ n := by
  exact (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio n)).trans (total_nat n).le

theorem count_ge (K : ℕ) : ∀ᶠ n : ℕ in atTop, K*n ≤ K*count n + 4*n := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (account K)
  filter_upwards [eventually_ge_atTop (run j).y] with n hn
  obtain ⟨i,hi,l,r⟩ := locate hn
  have p : (run i).p ≤ count n := by
    rw [← total_nat (run i).p,← Set.ncard_image_of_injective _ increases.injective]
    apply Set.ncard_le_ncard _ ((Set.finite_Iio n).subset Set.inter_subset_right)
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨Set.mem_range_self _,?_⟩
    change terms a < n
    rw [stabilize (n:=i) ha]
    exact ((run i).frame.lt a ha).trans_le l
  exact (Nat.mul_le_mul_left K r.le).trans ((hj i hi).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ p) (Nat.mul_le_mul_left _ l)))

end Blocks
