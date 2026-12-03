import State

namespace Monsky.Assembly

/-- The two radical pivots followed by the two active pivots. -/
def AllSharp (F : Arr) : Prop :=
  ∀ (l : ℕ) (t : Idx l),
    let p := 3 * 9 ^ l
    let q := 3 * p
    let i := deg l t
    let j := deg l t.rev
    Sharp F (3 * p) (p - 1 - j) (2 * p + i) ∧
    Sharp F (3 * q) (q - 1 - j) (2 * q + i) ∧
    Sharp F (3 * q) (q - 1 - (p + j)) (q + (p + i)) ∧
    Sharp F (3 * q) (2 * q - 1 - (p + j)) (2 * q + (p + i))

end Monsky.Assembly
