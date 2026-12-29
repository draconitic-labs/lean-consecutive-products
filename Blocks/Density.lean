/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Blocks.Loss

/-!
# Natural density of the sequence

The two definitions in namespace Set are from Formal Conjectures,
FormalConjecturesForMathlib/Data/Set/Density.lean, under Apache 2.0.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Blocks

theorem density : Set.HasDensity (Set.range terms) 1 := by
  apply Metric.tendsto_nhds.2
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (4/ε)
  have kh : (0 : ℝ) < K := (div_pos (by norm_num) he).trans hK
  have h : (4 : ℝ)/(K:ℝ) < ε := by
    rw [div_lt_iff₀ kh, mul_comm]
    exact (div_lt_iff₀ he).mp hK
  filter_upwards [count_ge K,eventually_gt_atTop 0] with n hn hn'
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  have hl : (count n : ℝ) ≤ n := by exact_mod_cast count_le n
  have hb : (K : ℝ)*n ≤ K*(count n:ℝ) + 4*n := by exact_mod_cast hn
  have eq : (Set.range terms).partialDensity Set.univ n = (count n:ℝ) / n := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, count, total_nat]
  rw [eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_one hp).mpr hl)), neg_sub]
  apply lt_of_le_of_lt _ h
  rw [← div_self hp.ne' , ← sub_div, div_le_div_iff₀ hp kh]
  linarith only [hb]

end Blocks
