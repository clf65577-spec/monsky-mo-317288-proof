import KernelImages
import DigitOrder

namespace Monsky.Assembly
open Ternary
abbrev Arr := ℕ → ℕ → K
abbrev V (p : ℕ) := Fin p → K
abbrev Endo (p : ℕ) := V p →ₗ[K] V p
abbrev b (F : Arr) (p : ℕ) := coefficientOperator (B F p) p
abbrev d (F : Arr) (p : ℕ) := coefficientOperator (D F p) p
abbrev e (F : Arr) (p : ℕ) := coefficientOperator (E F p) p
abbrev u (F : Arr) (p : ℕ) := coefficientOperator (U F p) p
abbrev w (F : Arr) (p : ℕ) := coefficientOperator (W F p) p
abbrev P := reversePairing
abbrev N := coefficientKernel
abbrev A := coefficientRadical
abbrev Q (F : Arr) (p : ℕ) (x y : V p) := P p (u F p x) y
def diff (F : Arr) (p : ℕ) : Endo p := w F p - u F p
def ell (F : Arr) (p : ℕ) : Endo p := d F p - b F p - e F p
structure Common (F : Arr) (p : ℕ) where
  pos : 0 < p
  tri : ∀ i j, j ≤ i → F i j = 0
  recu : recurrenceAt F p
  phase : Phase F p
  kd : (d F p).ker = N F p
  ke : (e F p).ker = N F p
  sym : ∀ x ∈ N F p, ∀ y ∈ N F p, Q F p x y = Q F p y x
  X : Endo p
  Z : Endo p
  T : Endo p
  Y : Endo p
  J : Endo p
  hx : ∀ x ∈ A F p, b F p (X x) = u F p x
  hz : ∀ x ∈ A F p, b F p (Z x) = w F p x
  ht : ∀ x ∈ A F p, d F p (T x) = u F p x
  hy : ∀ x ∈ A F p, d F p (Y x) = w F p x
  hj : ∀ x ∈ N F p, d F p (J x) = diff F p x
variable {F : Arr} {p : ℕ}
def cut (x : V p) (i : ℕ) := ∀ j : Fin p, i < j.val → x j = 0
def atC (x : V p) (i : ℕ) : K := if h : i < p then x ⟨i,h⟩ else 0
def monic (x : V p) (i : ℕ) := cut x i ∧ atC x i = 1
def Sharp (F : Arr) (q I J : ℕ) :=
  (∀ x : V q, monic x J → ∃ t : Fin q, I ≤ t.val ∧ b F q x t ≠ 0) ∧
  (∃ x : V q, monic x J ∧ cut (b F q x) I ∧ atC (b F q x) I ≠ 0)
def Good (S : Set (V p)) (H : V p → V p → K) (i j : ℕ) :=
  (∃ x ∈ S, monic x i) ∧ (∃ y ∈ S, monic y j) ∧
  ∀ x ∈ S, ∀ y ∈ S, cut x i → cut y j → H x y = atC x i * atC y j

variable (C : Common F p)
def beta (x y : V p) := P p (C.Y x) (w F p y)
def alpha (x y : V p) := P p (C.T x) (w F p y)
def delta (x y : V p) := P p (C.T x) (u F p y)
def gamma (x y : V p) := P p (C.X x) (d F p (C.X y)) -
    P p (C.X x) (w F p y) - P p (w F p x) (C.X y)
def bigG (x y : V p) := P p (C.J x) (w F p y)
def bigH (x y : V p) := P p (C.J x) (diff F p y)
def Pre (F : Arr) (p : ℕ) (x a : V p) :=
   b F p a = u F p x ∨ b F p a = w F p x ∨ d F p a = u F p x ∨ d F p a = w F p x
def Supp (F : Arr) (p : ℕ) (x y : V p) :=
   ∀ a c, Pre F p x a → Pre F p y c →
     P p a (b F p c + d F p c) = 0 ∧ P p a (e F p c + d F p c) = 0
def OddPair (x y : V p) (v : K) :=
   beta C x y = v ∧ alpha C x y = -v ∧ delta C x y = 0 ∧ Supp F p x y ∧
   (ell F p (C.X x) = 0 ∨ ell F p (C.X y) = 0)
def pack (x y z : V p) : V (3*p) := fun j =>
  ![x,y,z] (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
def old (x : V p) := pack x 0 0
def lift (x : V p) := pack (-C.X x) x 0
def ND := ∀ x ∈ A F p, (∀ y ∈ A F p, beta C x y = 0) → x = 0
abbrev Idx (l : ℕ) := Fin (3^l)
abbrev deg := DigitOrder.degree
def Flag (F : Arr) (p l : ℕ) (i : Idx l) (x : V p) := x ∈ N F p ∧ cut x (deg l i)
structure Odd (C : Common F p) (l : ℕ) : Prop where
  size : p = 3*9^l
  rad : ∀ x ∈ N F p, x ∈ A F p
  hit : ∀ i : Idx l, ∃ x ∈ N F p, monic x (deg l i)
  cover : ∀ x ∈ N F p, x ≠ 0 → ∃ i : Idx l, cut x (deg l i) ∧ atC x (deg l i) ≠ 0
  pair : ∀ (i : Idx l) x y, Flag F p l i x → Flag F p l i.rev y →
     OddPair C x y (atC x (deg l i) * atC y (deg l i.rev))
end Monsky.Assembly
