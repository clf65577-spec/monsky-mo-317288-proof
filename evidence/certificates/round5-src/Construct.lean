import Core
import BaseThree

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p : ℕ}

private def basal (z : V 3) : Endo 3 where
  toFun x := x 0 • z
  map_add' x y := add_smul (x 0) (y 0) z
  map_smul' r x := (smul_smul r (x 0) z).symm

private theorem basal_unit (z : V 3) : basal z Ternary.e0 = z := one_smul K z

theorem baseOdd (tri : ∀ i j, j ≤ i → F i j = 0)
    (rec1 : recurrenceAt F 1) (ph1 : Phase F 1)
    (rec3 : recurrenceAt F 3) (ph3 : Phase F 3) (hU : F 0 1 = 1) :
    ∃ C : Common F 3, Odd C 0 := by
  obtain ⟨hk,he,hd,hq,hpre,heval,hbd,hed⟩ := baseThree F tri rec1 ph1 hU
  change e F 3 = b F 3 at he
  change d F 3 = -b F 3 at hd
  have ker (x : V 3) : x ∈ N F 3 ↔ ∃ a : K, x = a • Ternary.e0 := hk x
  have h0 : Ternary.e0 ∈ N F 3 := (ker _).mpr ⟨1,(one_smul _ _).symm⟩
  have rad (x : V 3) (hx : x ∈ N F 3) : x ∈ A F 3 :=
    ⟨hx,fun y hy => hq x y hx hy⟩
  have extend (g h : Endo 3) (z : V 3) (hz : g z = h Ternary.e0)
      (x : V 3) (hx : x ∈ N F 3) : g (basal z x) = h x := by
    obtain ⟨a,rfl⟩ := (ker x).mp hx
    rw [map_smul,basal_unit,map_smul,hz,map_smul]
  obtain ⟨hX,hZ,hT,hY⟩ := hpre Ternary.e0 h0
  let C : Common F 3 := {
    pos := by decide
    tri := tri
    recu := rec3
    phase := ph3
    kd := by rw [hd,LinearMap.ker_neg]
    ke := by rw [he]
    sym := fun x hx y hy => (hq x y hx hy).trans (hq y x hy hx).symm
    X := basal (baseX Ternary.e0)
    Z := basal (baseZ Ternary.e0)
    T := basal (baseT Ternary.e0)
    Y := basal (baseY Ternary.e0)
    J := basal (baseY Ternary.e0) - basal (baseT Ternary.e0)
    hx := fun x hx => extend _ _ _ hX x hx.1
    hz := fun x hx => extend _ _ _ hZ x hx.1
    ht := fun x hx => extend _ _ _ hT x hx.1
    hy := fun x hx => extend _ _ _ hY x hx.1
    hj := fun x hx => by
      simp only [LinearMap.sub_apply,map_sub,diff]
      exact congrArg₂ (· - ·) (extend _ _ _ hY x hx) (extend _ _ _ hT x hx) }
  have zeroL (x : V 3) : ell F 3 x = 0 := by
    rw [ell,he,hd]
    funext i
    change -b F 3 x i - b F 3 x i - b F 3 x i = 0
    have h3 : (3 : K) = 0 := by decide
    linear_combination -(b F 3 x i) * h3
  have supp (x y : V 3) : Supp F 3 x y := by
    intro a z _ _
    rw [he,hd,LinearMap.neg_apply,add_neg_cancel,map_zero]
    exact ⟨rfl,rfl⟩
  have ca (a : K) : cut (a • Ternary.e0) 0 := by
    intro t ht
    fin_cases t <;> simp [Ternary.e0] at ht ⊢
  have va (a : K) : atC (a • Ternary.e0) 0 = a := by simp [atC,Ternary.e0]
  refine ⟨C,rfl,rad,?_,?_,?_⟩
  · intro i
    exact ⟨1 • Ternary.e0,(ker _).mpr ⟨1,rfl⟩,ca 1,va 1⟩
  · intro x hx hn
    obtain ⟨a,rfl⟩ := (ker x).mp hx
    refine ⟨0,ca a,?_⟩
    change atC (a • Ternary.e0) 0 ≠ 0
    rw [va]
    exact fun h => hn (by rw [h,zero_smul])
  · intro i x y hx hy
    obtain ⟨a,rfl⟩ := (ker x).mp hx.1
    obtain ⟨z,rfl⟩ := (ker y).mp hy.1
    change OddPair C _ _ (atC (a • Ternary.e0) 0 * atC (z • Ternary.e0) 0)
    rw [va,va]
    refine ⟨?_,?_,?_,supp _ _,.inl (zeroL _)⟩
    all_goals simp only [beta,alpha,delta,C,map_smul,LinearMap.smul_apply,basal_unit,smul_eq_mul]
    · rw [heval.1]; ring
    · rw [heval.2.1]; ring
    · rw [heval.2.2]; ring

#print axioms baseOdd

private theorem extendPre (S : Submodule K (V p)) (g h : Endo p)
    (f : S →ₗ[K] V p) (hf : ∀ x : S, g (f x) = h x.1) :
    ∃ f' : Endo p, ∀ x ∈ S, g (f' x) = h x := by
  obtain ⟨f',he⟩ := f.exists_extend
  refine ⟨f',fun x hx => ?_⟩
  have ht : f' x = f ⟨x,hx⟩ := LinearMap.congr_fun he ⟨x,hx⟩
  rw [ht]
  exact hf ⟨x,hx⟩

private theorem makeCommon (hp : 0 < p) (tri : ∀ i j, j ≤ i → F i j = 0)
    (rec' : recurrenceAt F p) (phase' : Phase F p)
    (hd : (d F p).ker = N F p) (he : (e F p).ker = N F p)
    (hs : ∀ x ∈ N F p, ∀ y ∈ N F p, Q F p x y = Q F p y x) :
    Nonempty (Common F p) := by
  obtain ⟨X,Z,T,Y,J,hx,hz,ht,hy,hj⟩ := coefficient_preimages F phase' hd he hs
  obtain ⟨X',hx'⟩ := extendPre _ _ _ X hx
  obtain ⟨Z',hz'⟩ := extendPre _ _ _ Z hz
  obtain ⟨T',ht'⟩ := extendPre _ _ _ T ht
  obtain ⟨Y',hy'⟩ := extendPre _ _ _ Y hy
  obtain ⟨J',hj'⟩ := extendPre _ _ _ J hj
  exact ⟨⟨hp,tri,rec',phase',hd,he,hs,X',Z',T',Y',J',
    fun x h => hx' x (mem_coefficientRadicalSubmodule.mpr h),
    fun x h => hz' x (mem_coefficientRadicalSubmodule.mpr h),
    fun x h => ht' x (mem_coefficientRadicalSubmodule.mpr h),
    fun x h => hy' x (mem_coefficientRadicalSubmodule.mpr h),hj'⟩⟩

variable (C : Common F p)

/-- On the new kernel only two blocks contribute. Their cross terms are adjoint. -/
private theorem nextSym (nd : ND C) (x : V (3*p)) (hx : x ∈ N F (3*p))
    (y : V (3*p)) (hy : y ∈ N F (3*p)) : Q F (3*p) x y = Q F (3*p) y x := by
  obtain ⟨xz,xm,_⟩ := (step C nd x).mp hx
  obtain ⟨yz,ym,_⟩ := (step C nd y).mp hy
  unfold Q
  simp only [pb,u0 C,u1 C,u2 C,xz,yz,kb xm.1,kb ym.1,map_zero,zero_add,add_zero,
    map_add,LinearMap.add_apply]
  rw [adjU,adjU,adjD C,ps (vectorBlock x 0) (d F p (vectorBlock y 0)),
    ps (vectorBlock x 0) (w F p (vectorBlock y 1)),
    ps (vectorBlock y 0) (w F p (vectorBlock x 1))]
  abel

theorem nextCommon (nd : ND C) (rec' : recurrenceAt F (3*p)) (phase' : Phase F (3*p)) :
    Nonempty (Common F (3*p)) := by
  have h := coefficient_kernel_step F C.tri C.pos C.recu C.phase C.kd C.ke C.sym
    C.X C.Y C.hx C.hy nd
  refine makeCommon (Nat.mul_pos (by decide) C.pos) C.tri rec' phase' ?_ ?_ (nextSym C nd)
  · ext x
    exact (h x).2.1.trans (h x).1.symm
  · ext x
    exact (h x).2.2.trans (h x).1.symm

#print axioms nextCommon
end Monsky.Assembly
