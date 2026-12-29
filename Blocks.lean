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

public import Blocks.Density
public import Blocks.Products

/-!
# Erdős problem 421

The statement follows Formal Conjectures. The proof constructs an
increasing sequence by choosing dense windows with sparse binary choices.
-/

@[expose] public section

open Set

namespace Erdos421

/-- A density-one sequence with pairwise distinct products over nonempty
finite intervals, including overlapping intervals. -/
theorem erdos_421 :
    ∃ (d : ℕ → ℕ), StrictMono d ∧ 1 ≤ d 0 ∧ HasDensity (Set.range d) 1 ∧
    {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, d i := by
  exact ⟨Blocks.terms, Blocks.increases, le_trans (by decide : 1 ≤ 2) (Blocks.large_terms 0),
    Blocks.density, Blocks.distinct⟩

end Erdos421
