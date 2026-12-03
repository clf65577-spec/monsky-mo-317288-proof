import Bridge
import GoodPivots
import AllStates

namespace Monsky.Assembly
open Ternary
theorem officialSharp : AllSharp Ternary.coeff := by
  apply allSharp
  apply allStates coeff_zero_of_le coeff_recurrenceAt coeff_phase
  simp [Ternary.coeff, OMA.S_mo_317288.Abasis, Polynomial.coeff_X_pow]

theorem h2 : OMA.R_mo_317288_R1.H2 := Monsky.Bridge.h2 officialSharp
theorem h1 : OMA.R_mo_317288_R1.H1 := Monsky.Bridge.h1 officialSharp
end Monsky.Assembly
theorem OMA.solution : type_of% @OMA.S_mo_317288.main := by
  exact OMA.R_mo_317288_R1.main Monsky.Assembly.h1 Monsky.Assembly.h2

#print axioms Monsky.Assembly.officialSharp
#print axioms Monsky.Assembly.h2
#print axioms Monsky.Assembly.h1
#print axioms OMA.solution
