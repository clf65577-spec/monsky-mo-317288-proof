import OMAStatements.S_mo_317288

open Polynomial OMA.S_mo_317288

namespace IndependentMonskyStatement

abbrev F := ZMod 3

theorem onMonomial (j : ℕ) (c : F) : A (monomial j c) = c • Abasis (j / 3) := by
  unfold A
  apply Polynomial.sum_monomial_index
  simp

theorem onAdd (f g : F[X]) : A (f + g) = A f + A g := by
  unfold A
  apply Polynomial.sum_add_index <;> simp [add_smul]

theorem recursionOnEveryPolynomial (f : F[X]) :
    A (X ^ 9 * f) = 2 * X ^ 9 * A f + X ^ 3 * A (X ^ 3 * f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [mul_add, onAdd, hf, hg]
    abel
  | monomial n c =>
    simp only [X_pow_mul_monomial, onMonomial]
    rw [show (n+9)/3 = n/3+3 by omega, show (n+3)/3 = n/3+1 by omega, Abasis]
    simp [smul_add]

theorem exactInputExists (k : ℕ) (hk : k % 3 = 1) :
    ∃ f : F[X], InDomain f ∧ f.degree = (k : WithBot ℕ) := by
  refine ⟨X^k, ?_, degree_X_pow k⟩
  intro i hi
  have hik : i = k := by simpa only [support_X_pow, Finset.mem_singleton] using hi
  simpa only [hik] using hk

theorem degreeSetHasLeast (k : ℕ) (hk : k % 3 = 1) :
    ∃ d, IsLeast (degSet k) d := by
  classical
  by_cases hb : (⊥ : WithBot ℤ) ∈ degSet k
  · exact ⟨⊥, hb, fun _ _ => bot_le⟩
  have finiteDegree (e : WithBot ℤ) (he : e ∈ degSet k) :
      ∃ j : ℕ, e = (↑(j : ℤ) : WithBot ℤ) := by
    obtain ⟨f, _, _, rfl⟩ := he
    cases h : (A f).degree using WithBot.recBotCoe with
    | bot =>
      exfalso
      apply hb
      exact ⟨f, ‹InDomain f›, ‹f.degree = (↑k : WithBot ℕ)›, by simp [h]⟩
    | coe i => exact ⟨i, rfl⟩
  obtain ⟨f, hf, hdegree⟩ := exactInputExists k hk
  have he : (A f).degree.map (fun i : ℕ => (i : ℤ)) ∈ degSet k :=
    ⟨f, hf, hdegree, rfl⟩
  obtain ⟨i, hi⟩ := finiteDegree _ he
  have existsNatural : ∃ j : ℕ, (↑(j : ℤ) : WithBot ℤ) ∈ degSet k :=
    ⟨i, hi ▸ he⟩
  refine ⟨↑(Nat.find existsNatural : ℤ), Nat.find_spec existsNatural, ?_⟩
  intro e hm
  obtain ⟨j, rfl⟩ := finiteDegree e hm
  exact WithBot.coe_le_coe.mpr (Int.ofNat_le.mpr (Nat.find_min' existsNatural hm))

example : (⊥ : WithBot ℤ).map (fun d => 9*d-11) = ⊥ := rfl
example : (⊥ : WithBot ℤ).map (fun d => 9*d+7) = ⊥ := rfl
example : (⊥ : WithBot ℤ).map (fun d => 9*d+16) = ⊥ := rfl

end IndependentMonskyStatement

#print axioms IndependentMonskyStatement.recursionOnEveryPolynomial
#print axioms IndependentMonskyStatement.degreeSetHasLeast
