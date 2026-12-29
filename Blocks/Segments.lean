module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Products over half-open intervals
-/

@[expose] public section
noncomputable section
namespace Blocks

open Finset


/-- Products use the interval [u,v). -/
def seg (f : ℕ → ℕ) (u v : ℕ) := ∏ i ∈ Ico u v, f i

theorem seg_congr {f g : ℕ → ℕ} {u v : ℕ} (h : ∀ i, u ≤ i → i < v → f i = g i) :
    seg f u v = seg g u v := by
  exact prod_congr rfl fun i hi => h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2

theorem seg_le {f g : ℕ → ℕ} {u v : ℕ} (h : ∀ i, u ≤ i → i < v → f i ≤ g i) :
    seg f u v ≤ seg g u v :=
  prod_le_prod fun i hi => h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2

theorem seg_mul (f : ℕ → ℕ) {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    seg f u v * seg f v w = seg f u w := prod_Ico_consecutive f huv hvw

theorem seg_front (f : ℕ → ℕ) {u v : ℕ} (hu : u < v) :
    seg f u v = f u * seg f (u+1) v := prod_eq_prod_Ico_succ_bot hu f

@[simp] theorem seg_empty (f : ℕ → ℕ) {u v : ℕ} (h : v ≤ u) : seg f u v = 1 := by
  simp [seg,Ico_eq_empty_of_le h]

theorem seg_lower {f : ℕ → ℕ} {u v t : ℕ} (h : ∀ i, u ≤ i → i < v → t ≤ f i) :
    t^(v-u) ≤ seg f u v := by
  simpa only [seg, prod_const, Nat.card_Ico] using seg_le (f:=fun _ => t) h

theorem seg_upper {f : ℕ → ℕ} {u v t : ℕ} (h : ∀ i, u ≤ i → i < v → f i ≤ t) :
    seg f u v ≤ t^(v-u) := by
  simpa only [seg, prod_const, Nat.card_Ico] using seg_le (g:=fun _ => t) h

/-- A strictly increasing prefix with all factors at least two. -/
structure Rise (f : ℕ → ℕ) (n : ℕ) : Prop where
  large : ∀ i, i < n → 2 ≤ f i
  inc : ∀ i j, i < j → j < n → f i < f j

/-- Only collisions of disjoint nonempty intervals have to be excluded. -/
structure Hit (f : ℕ → ℕ) (u v c d : ℕ) : Prop where
  uv : u < v
  vc : v ≤ c
  cd : c < d
  eq : seg f u v = seg f c d

variable {f g : ℕ → ℕ} {u v c d n m i j : ℕ}

theorem Rise.cut (r : Rise f n) (h : m ≤ n) : Rise f m :=
  ⟨fun _ b => r.large _ (b.trans_le h), fun _ _ e w => r.inc _ _ e (w.trans_le h)⟩

theorem Rise.pos (r : Rise f n) (hi : i < n) : 0 < f i := by
  have := r.large i hi
  omega

theorem Rise.mono (r : Rise f n) (hij : i ≤ j) (hj : j < n) : f i ≤ f j := by
  rcases hij.eq_or_lt with h|h
  · rw [h]
  · exact (r.inc i j h hj).le

theorem Rise.slope (r : Rise f n) (hij : i ≤ j) (hj : j < n) :
    f i + (j-i) ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have h1 := ih (by omega)
    have h2 := r.inc j (j+1) (by omega) hj
    omega

theorem Rise.index (r : Rise f n) (hj : j < n) : j+2 ≤ f j := by
  have := r.slope (Nat.zero_le j) hj
  have := r.large 0 (by omega)
  omega

theorem Rise.lower (r : Rise f n) (hv : v ≤ n) (u : ℕ) :
    2^(v-u) ≤ seg f u v :=
  seg_lower fun i _ hi => r.large i (hi.trans_le hv)

theorem Rise.seg_pos (r : Rise f n) (hv : v ≤ n) (u : ℕ) :
    0 < seg f u v := lt_of_lt_of_le (by positivity) (r.lower hv u)

theorem Rise.one_lt (r : Rise f n) (hu : u < v) (hv : v ≤ n) :
    1 < seg f u v := by
  exact lt_of_lt_of_le (Nat.one_lt_pow (by omega : v-u ≠ 0) (by decide : 1 < 2))
    (r.lower hv u)

theorem Hit.congr (h : Hit f u v c d) (he : ∀ i, i < d → f i = g i) : Hit g u v c d := by
  have := h.vc
  have := h.cd
  refine ⟨h.uv,h.vc,h.cd,?_⟩
  rw [←seg_congr (f:=f) (fun i _ hi => he i (by omega)), h.eq,
      seg_congr (g:=g) (fun i _ hi => he i hi)]

theorem Hit.longer (h : Hit f u v c d) (r : Rise f n) (hd : d ≤ n) :
    d-c < v-u := by
  obtain ⟨hu,hv,hc,he⟩ := h
  have hvc : f (v-1) < f c := r.inc _ _ (by omega) (by omega)
  have h0 := r.pos (i:=v-1) (by omega)
  by_contra! hk
  have hbad : seg f u v < seg f c d := calc
    _ ≤ f (v-1)^(v-u) := seg_upper fun i _ hi => r.mono (by omega) (by omega)
    _ < f c ^ (v-u) := Nat.pow_lt_pow_left hvc (by omega)
    _ ≤ f c ^ (d-c) := Nat.pow_le_pow_right (by omega) hk
    _ ≤ _ := seg_lower fun i h1 h2 => r.mono h1 (by omega)
  exact hbad.ne he

theorem Hit.first (h : Hit f u v c d) (r : Rise f n) (hd : d ≤ n) :
    f u ^ (d-c+1) ≤ seg f c d := by
  have hl := h.longer r hd
  obtain ⟨hu,hv,hc,he⟩ := h
  rw [← he]
  exact (Nat.pow_le_pow_right (r.pos (by omega)) hl).trans
    (seg_lower fun i h1 h2 => r.mono h1 (by omega))

/-- With equal lengths, advancing the starting index by t multiplies a block
product by at least (Y+t)/Y if the initial factor was at most Y. -/
theorem Rise.shift (r : Rise f n) {w z Y : ℕ} (hu : u < v) (huw : u ≤ w)
    (hz : z ≤ n) (he : v-u = z-w) (hb : f u ≤ Y) :
    (Y + (w-u)) * seg f u v ≤ Y * seg f w z := by
  have hw : w < z := by omega
  have h1 := r.slope huw (hw.trans_le hz)
  have h2 : (Y + (w-u)) * f u ≤ Y * f w := by
    nlinarith only [Nat.mul_le_mul_left Y h1, Nat.mul_le_mul_left (w-u) hb]
  have h3 : seg f (u+1) v ≤ seg f (w+1) z := by
    unfold seg
    rw [prod_Ico_eq_prod_range, prod_Ico_eq_prod_range,
        show v-(u+1) = z-(w+1) by omega]
    refine prod_le_prod fun i hi => ?_
    have := mem_range.mp hi
    exact r.mono (by omega) (by omega)
  rw [seg_front f hu, seg_front f hw, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul h2 h3

/-- A convenient integer version of a first-order estimate for (1+D/x)^k. -/
theorem pow_close {x D k : ℕ} (h : 2*k*D ≤ x) :
    x*(x+D)^k ≤ (x+2*k*D)*x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : 2*k*D ≤ x := (Nat.mul_le_mul_right D
      (Nat.mul_le_mul_left 2 (Nat.le_succ k))).trans h
    have ht : (x + 2*k*D)*(x+D) ≤ (x+2*(k+1)*D)*x := by
      nlinarith only [Nat.mul_le_mul_right D hs]
    calc
      x*(x+D)^(k+1) = (x*(x+D)^k)*(x+D) := by rw [pow_succ,mul_assoc]
      _ ≤ ((x+2*k*D)*x^k)*(x+D) := Nat.mul_le_mul_right _ (ih hs)
      _ = (x+2*k*D)*(x+D)*x^k := by ring
      _ ≤ (x+2*(k+1)*D)*x*x^k := Nat.mul_le_mul_right _ ht
      _ = _ := by rw [pow_succ]; ring

theorem seg_close {x D : ℕ} (hx : 0 < x) (h : 2*(v-u)*D ≤ x)
    (hfg : ∀ i, u ≤ i → i < v → x * f i ≤ (x+D) * g i) :
    x * seg f u v ≤ (x + 2*(v-u)*D) * seg g u v := by
  have ha := seg_le (f:=fun i => x*f i) (g:=fun i => (x+D)*g i) hfg
  simp only [seg, prod_mul_distrib, prod_const, Nat.card_Ico] at ha
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=v-u) hx)
  unfold seg
  calc
    _ = x * (x^(v-u) * ∏ i ∈ Ico u v, f i) := by ring
    _ ≤ x * ((x+D)^(v-u) * ∏ i ∈ Ico u v, g i) := Nat.mul_le_mul_left _ ha
    _ = (x * (x+D)^(v-u)) * ∏ i ∈ Ico u v, g i := by rw [mul_assoc]
    _ ≤ ((x + 2*(v-u)*D)*x^(v-u)) * ∏ i ∈ Ico u v, g i :=
      Nat.mul_le_mul_right _ (pow_close h)
    _ = _ := by ring

end Blocks
