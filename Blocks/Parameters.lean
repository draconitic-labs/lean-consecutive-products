module

public import Blocks.Pool
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Positivity

/-!
# Parameters and the size of a window
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset Filter Topology


def ht (y : ℕ) := (Nat.log 2 y).sqrt.sqrt
def width (y : ℕ) := ht y ^ 10
def groups (y : ℕ) := (pool y (width y)).card / (ht y + 1)
def size (y : ℕ) := groups y * ht y

theorem ht_iff {y k : ℕ} (hy : 0 < y) : k ≤ ht y ↔ 2 ^ (k^4) ≤ y := by
  rw [ht, Nat.le_sqrt', Nat.le_sqrt', ←pow_mul, Nat.le_log_iff_pow_le (by decide) hy.ne']

theorem ht_mono : Monotone ht := fun _ _ h =>
  Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.log_mono_right h))

theorem width_mono : Monotone width := fun _ _ h => Nat.pow_le_pow_left (ht_mono h) _

theorem ht_tendsto : Tendsto ht atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^(k^4))] with y hy
  exact (ht_iff ((show 0 < 2 ^ (k^4) by positivity).trans_le hy)).mpr hy

theorem width_tendsto : Tendsto width atTop atTop := by
  refine tendsto_atTop_mono (fun y => Nat.le_self_pow (by decide : 10 ≠ 0) (ht y)) ht_tendsto

theorem ht_lower {y : ℕ} (hy : 0 < y) : 2 ^ (ht y ^ 4) ≤ y :=
  (ht_iff hy).mp le_rfl

theorem ht_upper {y : ℕ} (hy : 0 < y) : y < 2 ^ ((ht y + 1) ^ 4) :=
  lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((ht_iff hy).mpr h)

theorem ht_step {x y : ℕ} (hy : 0 < y) (hx : x ≤ 2*y) : ht x ≤ ht y + 1 := by
  have h := ht_upper hy
  by_contra! hi
  have hxy : y < x := lt_of_not_ge fun h => by have := ht_mono h; omega
  have hex : (ht y + 1)^4 + 1 ≤ ht x ^ 4 :=
    Nat.pow_lt_pow_left hi (by decide)
  have hlt : 2*y < 2^(ht x^4) := calc
    2*y < 2 * 2^((ht y + 1)^4) := by omega
    _ = 2^((ht y + 1)^4+1) := by rw [pow_succ 2 ((ht y + 1)^4), mul_comm]
    _ ≤ 2^(ht x^4) := Nat.pow_le_pow_right (by decide) hex
  exact hlt.not_ge ((ht_lower (hy.trans hxy)).trans hx)

theorem groups_le (y : ℕ) :
    groups y * (ht y + 1) ≤ (pool y (width y)).card := Nat.div_mul_le_self _ _

theorem size_le (y : ℕ) : size y ≤ width y :=
  (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans ((groups_le y).trans (pool_le _ _))

private theorem prime_loss (D : ℕ) : ∀ᶠ m : ℕ in atTop, D * m.primeCounting ≤ m := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := Real.tendsto_log_atTop.comp h
  filter_upwards [h.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)),
      ht.eventually (eventually_ge_atTop ((D:ℝ)*(Real.log 4+1))),
      ht.eventually (eventually_gt_atTop 0)] with m h1 h2 hp
  simp only [Nat.floor_natCast, Function.comp_apply] at h1 h2 hp
  have hh : (D:ℝ)*m.primeCounting ≤ (m:ℝ) := calc
    _ ≤ D * ((Real.log 4+1) * m / Real.log m) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ m := by
      rw [← mul_div_assoc, div_le_iff₀ hp]
      rw [←mul_assoc, mul_comm (m:ℝ)]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
  exact_mod_cast hh

private theorem power_loss {h m N y D : ℕ} (hy : 2^(h^4) ≤ y) (hD : 20*D ≤ h)
    (hh : 0 < h) (hm : m = h^10) (hN : y^N ≤ (m^m)^2) : D*N ≤ m := by
  have h1 : m ≤ 2 ^ (h*10) := by
    rw [pow_mul]
    exact hm.le.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=h)).le _)
  have h2 : 2 ^ (h ^ 4 * N) ≤ 2 ^ (h * 10 * m * 2) := by
    rw [pow_mul 2 _ N, pow_mul _ _ 2, pow_mul _ _ m]
    exact (Nat.pow_le_pow_left hy _).trans
      (hN.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 _) _))
  have h3 : h^4 * N ≤ h * 10 * m * 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 : h * (20*D) ≤ h^4 := by
    refine (Nat.mul_le_mul_left h hD).trans ?_
    rw [←pow_two]
    exact Nat.pow_le_pow_right hh (by decide)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h * 20 by omega)
  calc
    h * 20 * (D*N) = h * (20*D) * N := by ring
    _ ≤ h^4*N := Nat.mul_le_mul_right _ h4
    _ ≤ _ := h3
    _ = h * 20 * m := by ring

theorem capacity (D : ℕ) :
    ∀ᶠ y : ℕ in atTop, D * width y ≤ (D+1) * size y := by
  let A := 4*(D+1)
  filter_upwards [eventually_gt_atTop 0, ht_tendsto.eventually (eventually_ge_atTop (20*A)),
      width_tendsto.eventually (prime_loss A)] with y hy hh hp
  have ha : 0 < A := by unfold A; omega
  have h0 : 0 < ht y := by omega
  have hw : 0 < width y := by unfold width; positivity
  obtain ⟨N,h1,h2⟩ := pool_loss hy hw
  have hn := power_loss (ht_lower hy) hh h0 (show width y = ht y^10 from rfl) h2
  have hd : (pool y (width y)).card ≤ size y + groups y + ht y := by
    have := Nat.mod_add_div (pool y (width y)).card (ht y+1)
    have hu := Nat.mod_lt (pool y (width y)).card (show 0 < ht y + 1 by omega)
    rw [mul_comm (ht y+1), Nat.mul_add, Nat.mul_one] at this
    unfold size groups
    omega
  have hg : A * groups y ≤ width y := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left (groups y) (by omega : A ≤ ht y + 1)).trans
      ((groups_le y).trans (pool_le _ _))
  have hm : A * ht y ≤ width y := by
    refine (Nat.mul_le_mul_right (ht y) (by omega : A ≤ ht y)).trans ?_
    rw [←pow_two]
    exact Nat.pow_le_pow_right h0 (by decide)
  have hc := Nat.mul_le_mul_left A (h1.trans (Nat.add_le_add_right
    (Nat.add_le_add_right hd _) _))
  simp only [mul_add] at hc
  have h3 : A * width y ≤ A * size y + 4 * width y := by omega
  unfold A at h3
  nlinarith only [h3, show 0 ≤ width y by omega]

theorem polynomial_loss (D k : ℕ) : ∀ᶠ h : ℕ in atTop, D * h^k < 2^h := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  have h2 : Tendsto (fun n : ℕ => (D:ℝ) * ((n:ℝ)^k / 2^n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(D:ℝ))).mul h1
  filter_upwards [h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  change (D:ℝ) * ((n:ℝ)^k / 2^n) < 1 at hn
  rw [←mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn
  exact_mod_cast hn

structure Ready (y : ℕ) : Prop where
  pos : 0 < y
  big : 2^22 ≤ ht y
  fast : ht y ^ 400 < 2 ^ ht y
  mass : width y ≤ 2 * size y

def Large (y : ℕ) := ∀ z, y ≤ z → Ready z

theorem eventually_large : ∀ᶠ y : ℕ in atTop, Large y := by
  have hf := ht_tendsto.eventually (polynomial_loss 1 400)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (show ∀ᶠ y : ℕ in atTop, Ready y by
    filter_upwards [eventually_gt_atTop 0, ht_tendsto.eventually (eventually_ge_atTop (2^22)),
        hf, capacity 1] with y hy h1 h2 h3
    exact ⟨hy,h1,by simpa using h2,by simpa using h3⟩)
  exact eventually_atTop.2 ⟨n,fun _ h _ he => hn _ (h.trans he)⟩

theorem Large.mono {x y : ℕ} (h : Large y) (hx : y ≤ x) : Large x :=
  fun z hz => h z (hx.trans hz)

theorem Large.here {y : ℕ} (h : Large y) : Ready y := h y le_rfl

end Blocks
