import State

namespace Monsky.Assembly
open Ternary

variable {p : ℕ} (x : V (3*p)) {i : ℕ}

theorem atC_block (r : Fin 3) (hi : i < p) :
    atC x (r.val*p+i) = atC (vectorBlock x r) i := by
  have he := blockIndex_val r ⟨i,hi⟩
  have hr : r.val*p+i < 3*p := he ▸ (blockIndex r ⟨i,hi⟩).isLt
  simp only [atC, dif_pos hi, dif_pos hr, vectorBlock]
  exact congrArg x (Fin.ext he.symm)

theorem atC0 (hi : i < p) : atC x i = atC (vectorBlock x 0) i := by
  simpa using atC_block x 0 hi

theorem cut0 (hi : i < p) : cut x i ↔
    cut (vectorBlock x 0) i ∧ vectorBlock x 1 = 0 ∧ vectorBlock x 2 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact h (blockIndex 0 j) (by rw [blockIndex_val]; simp; omega)
    · funext j
      exact h (blockIndex 1 j) (by rw [blockIndex_val]; simp; omega)
    · funext j
      exact h (blockIndex 2 j) (by rw [blockIndex_val]; simp; omega)
  · rintro ⟨h₀,h₁,h₂⟩ t ht
    obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective t
    change i < (blockIndex k j).val at ht
    change vectorBlock x k j = 0
    rw [blockIndex_val] at ht
    fin_cases k
    · exact h₀ j (by simpa using ht)
    · exact congrFun h₁ j
    · exact congrFun h₂ j

theorem monic0 (hi : i < p) : monic x i ↔
    monic (vectorBlock x 0) i ∧ vectorBlock x 1 = 0 ∧ vectorBlock x 2 = 0 := by
  simp only [monic, cut0 x hi, atC0 x hi]
  tauto

theorem atC1 (hi : i < p) : atC x (p+i) = atC (vectorBlock x 1) i := by
  simpa using atC_block x 1 hi

theorem cut1 (hi : i < p) : cut x (p+i) ↔
    cut (vectorBlock x 1) i ∧ vectorBlock x 2 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      exact h (blockIndex 1 j) (by rw [blockIndex_val]; simp; omega)
    · funext j
      exact h (blockIndex 2 j) (by rw [blockIndex_val]; simp; omega)
  · rintro ⟨h₁,h₂⟩ t ht
    obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective t
    change (p+i) < (blockIndex k j).val at ht
    change vectorBlock x k j = 0
    rw [blockIndex_val] at ht
    fin_cases k
    · simp at ht; omega
    · exact h₁ j (by simpa using ht)
    · exact congrFun h₂ j

theorem monic1 (hi : i < p) : monic x (p+i) ↔
    monic (vectorBlock x 1) i ∧ vectorBlock x 2 = 0 := by
  simp only [monic, cut1 x hi, atC1 x hi]
  tauto

theorem atC2 (hi : i < p) : atC x (2*p+i) = atC (vectorBlock x 2) i := by
  simpa using atC_block x 2 hi

theorem cut2 (_hi : i < p) : cut x (2*p+i) ↔
    cut (vectorBlock x 2) i := by
  constructor
  · intro h j hj
    exact h (blockIndex 2 j) (by rw [blockIndex_val]; simp; omega)
  · rintro h₂ t ht
    obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective t
    change (2*p+i) < (blockIndex k j).val at ht
    change vectorBlock x k j = 0
    rw [blockIndex_val] at ht
    fin_cases k
    · simp at ht; omega
    · simp at ht; omega
    · exact h₂ j (by simpa using ht)

theorem monic2 (hi : i < p) : monic x (2*p+i) ↔
    monic (vectorBlock x 2) i := by
  simp only [monic, cut2 x hi, atC2 x hi]

end Monsky.Assembly
