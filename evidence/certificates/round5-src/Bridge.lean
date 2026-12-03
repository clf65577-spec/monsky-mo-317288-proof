import CloseSeeds
import Targets
import NineBlocksConcrete

namespace Monsky.Bridge

open MonskyCloseSeeds Monsky.DigitOrder Monsky.Ternary Monsky.Assembly

private theorem value_snoc (w : List ℕ) (s : ℕ) :
    value (w ++ [s]) = s * scale w + value w := by
  induction w with
  | nil => simp [value, scale]
  | cons a w ih =>
    change 9 * value (w ++ [s]) + a = s * 9 ^ (w.length + 1) + (9 * value w + a)
    rw [ih, pow_succ]
    unfold scale
    ring

private theorem digit_offset (s : ℕ) (hs : s = 0 ∨ s = 1 ∨ s = 3) :
    ∃ t : Fin 3, offset t = 3 * s ∧ offset t.rev = 3 * digitBar s := by
  rcases hs with rfl | rfl | rfl
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩

/-- The list stores least significant digits first. Appending at its right
end therefore matches adjoining the most significant ternary digit. -/
theorem word_index (w : List ℕ) (hw : Valid w) :
    ∃ i : Fin (3 ^ w.length), degree w.length i = 3 * value w ∧
      degree w.length i.rev = 3 * value (bar w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, rfl, rfl⟩
  | append_singleton w s ih =>
    obtain ⟨i, hi, hr⟩ := ih (fun a ha => hw a (by simp [ha]))
    obtain ⟨t, ht, ht'⟩ := digit_offset s (hw s (by simp))
    rw [show (w ++ [s]).length = w.length + 1 by simp]
    refine ⟨append w.length t i, ?_, ?_⟩
    · rw [degree_append, ht, hi, value_snoc]
      unfold scale
      ring
    · rw [rev_append, degree_append, ht', hr,
        show bar (w ++ [s]) = bar w ++ [digitBar s] by simp [bar], value_snoc,
        show scale (bar w) = 9 ^ w.length by simp [scale, bar]]
      ring

variable {q I J : ℕ}

/-- Triangularity ensures zero extension agrees with the full coefficient
operator even on rows outside the finite window. -/
private theorem finite_sum (x : V q) (hj : J < q) (hx : cut x J) (r : ℕ) :
    atC (b coeff q x) r =
      ∑ k ∈ Finset.range (J + 1), atC x k * entry r k := by
  by_cases hr : r < q
  · rw [atC, dif_pos hr]
    change (∑ k : Fin q, entry r k.val * x k) = _
    calc
      _ = ∑ k : Fin q, atC x k.val * entry r k.val := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [atC, dif_pos k.isLt, mul_comm]
      _ = ∑ k ∈ Finset.range q, atC x k * entry r k :=
        Fin.sum_univ_eq_sum_range (fun k => atC x k * entry r k) q
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k hk hk'
        simp only [Finset.mem_range] at hk hk'
        rw [atC, dif_pos hk, hx ⟨k,hk⟩ (show J < k by omega), zero_mul]
  · rw [atC, dif_neg hr]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    rw [show entry r k = 0 from coeff_zero_of_le r k (by omega), mul_zero]

theorem seed_sharp (h : AllSharp coeff) (w : List ℕ) (r : ℕ)
    (hw : Valid w) (hr : Terminal r) :
    ∃ q, Sharp coeff q (seedI w r) (seedJ w r) := by
  obtain ⟨i, hi, hi'⟩ := word_index w hw
  obtain ⟨h₂, h₆, h₄, h₇⟩ := h w.length i
  simp only [deg, hi, hi'] at h₂ h₆ h₄ h₇
  rcases hr with rfl | rfl | rfl | rfl
  · refine ⟨3 * (3 * 9 ^ w.length), ?_⟩
    convert h₂ using 1 <;> norm_num [seedI, seedJ, scale, gapBase]
    omega
  · refine ⟨3 * (3 * (3 * 9 ^ w.length)), ?_⟩
    convert h₄ using 1 <;> norm_num [seedI, seedJ, scale, gapBase] <;> omega
  · refine ⟨3 * (3 * (3 * 9 ^ w.length)), ?_⟩
    convert h₆ using 1 <;> norm_num [seedI, seedJ, scale, gapBase] <;> omega
  · refine ⟨3 * (3 * (3 * 9 ^ w.length)), ?_⟩
    convert h₇ using 1 <;> norm_num [seedI, seedJ, scale, gapBase] <;> omega

/-- The upper witness uses zero extension. For the lower bound any
normalized infinite input is truncated at its prescribed last column. -/
theorem sharp_transport (h : Sharp coeff q I J) : Primal I J ∧ Unavoidable I J := by
  obtain ⟨x, hx, hc, hn⟩ := h.2
  have hj : J < q := by
    by_contra hj
    have := hx.2
    simp [atC, hj] at this
  constructor
  · refine ⟨atC x, hx.2, ?_, ?_⟩
    · rwa [← finite_sum x hj hx.1]
    · intro r hr
      rw [← finite_sum x hj hx.1, atC]
      split
      · exact hc _ hr
      · rfl
  · intro c hc
    let y : V q := fun k => if k.val ≤ J then c k.val else 0
    have hy : monic y J := by
      constructor
      · intro k hk
        simp [y, Nat.not_le.mpr hk]
      · simp [atC, hj, y, hc]
    obtain ⟨r, hr, hn⟩ := h.1 y hy
    refine ⟨r.val, hr, ?_⟩
    have he : (∑ k ∈ Finset.range (J + 1), c k * entry r.val k) =
        ∑ k ∈ Finset.range (J + 1), atC y k * entry r.val k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [atC, dif_pos (show k < q by omega), y, if_pos (show k ≤ J by omega)]
    rw [he, ← finite_sum y hj hy.1, atC, dif_pos r.isLt]
    exact hn

theorem seeds (h : AllSharp coeff) (w : List ℕ) (r : ℕ)
    (hw : Valid w) (hr : Terminal r) :
    Primal (seedI w r) (seedJ w r) ∧ Unavoidable (seedI w r) (seedJ w r) := by
  obtain ⟨q, hq⟩ := seed_sharp h w r hw hr
  exact sharp_transport hq

theorem h1 (h : AllSharp coeff) : OMA.R_mo_317288_R1.H1 :=
  h1_of_primal fun w r hw hr => (seeds h w r hw hr).1

theorem h2 (h : AllSharp coeff) : OMA.R_mo_317288_R1.H2 :=
  h2_of_unavoidable fun w r hw hr => (seeds h w r hw hr).2

theorem close (h : AllSharp coeff) : type_of% @OMA.S_mo_317288.main :=
  OMA.R_mo_317288_R1.main (h1 h) (h2 h)

#print axioms word_index
#print axioms sharp_transport
#print axioms h1
#print axioms h2
#print axioms close

end Monsky.Bridge
