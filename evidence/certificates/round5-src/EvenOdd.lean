import PairNext
import DegreeNext
namespace Monsky.Assembly
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}
theorem evenOdd (he : Even C C' l) (C'' : Common F (3*(3*p))) : Odd C'' (l+1) where
  size := by rw [he.prev.size,pow_succ]; omega
  rad := he.radNext
  hit := hitNext he
  cover := coverNext he
  pair := pairNext he C''
end Monsky.Assembly
#print axioms Monsky.Assembly.evenOdd
