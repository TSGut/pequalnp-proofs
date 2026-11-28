import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58365 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (549687229 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [17, 16]⟩], 18⟩
  refine ⟨C, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp [C] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
