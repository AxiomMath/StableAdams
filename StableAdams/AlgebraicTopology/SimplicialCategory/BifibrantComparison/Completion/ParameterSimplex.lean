module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Degreewise
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ParameterSquare
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Parameter simplices and tensor maps

In a simplicial
category, composing a `q`-simplex of a mapping complex with the constant `q`-simplex of an
ordinary map is the mapping-complex action of that map (`degF_comp`, `comp_degF`). For the
stipulated simplicial model data `D`, a `q`-simplex `f ∈ Map(U, V)_q` is a tensor map
`U ⊗ Δ[q] → V` (`toT`, `ofT`), and these compositions are pre- and postcomposition of tensor maps
(`ofT_tensMap_comp`, `ofT_comp`).
-/

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

section Simplicial

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

lemma eHomEquiv_app (q : ℕ) {X Y : C} (a : X ⟶ Y) :
    (eHomEquiv SSet.{v} a).app (op ⦋q⦌) PUnit.unit =
      (sHom X Y).map (toZeroD q).op (homEquiv' X Y a) := by
  have h := ConcreteCategory.congr_hom ((eHomEquiv SSet.{v} a).naturality (toZeroD q).op)
    PUnit.unit
  exact h

/-- Precomposition with a constant simplex is the mapping-complex action. -/
lemma degF_comp (q : ℕ) {X X' Y : C} (a : X ⟶ X') (s : (sHom X' Y).obj (op ⦋q⦌)) :
    ((degF (C := C) q).map a ≫ (s : (degF (C := C) q).obj X' ⟶ (degF (C := C) q).obj Y)) =
      (((sHomFunctor C).map a.op).app Y).app (op ⦋q⦌) s := by
  change (eComp SSet.{v} X X' Y).app (op ⦋q⦌) ((sHom X X').map (toZeroD q).op
    (homEquiv' X X' a), s) = (eComp SSet.{v} X X' Y).app (op ⦋q⦌)
      ((eHomEquiv SSet.{v} a).app (op ⦋q⦌) PUnit.unit, s)
  rw [eHomEquiv_app]

/-- Postcomposition with a constant simplex is the mapping-complex action. -/
lemma comp_degF (q : ℕ) {X Y Y' : C} (b : Y ⟶ Y') (s : (sHom X Y).obj (op ⦋q⦌)) :
    ((s : (degF (C := C) q).obj X ⟶ (degF (C := C) q).obj Y) ≫ (degF (C := C) q).map b) =
      (((sHomFunctor C).obj (op X)).map b).app (op ⦋q⦌) s := by
  change (eComp SSet.{v} X Y Y').app (op ⦋q⦌) (s, (sHom Y Y').map (toZeroD q).op
    (homEquiv' Y Y' b)) = (eComp SSet.{v} X Y Y').app (op ⦋q⦌)
      (s, (eHomEquiv SSet.{v} b).app (op ⦋q⦌) PUnit.unit)
  rw [eHomEquiv_app]

/-- The constant-simplex functor is faithful. -/
lemma degF_injective (q : ℕ) {X Y : C} {a b : X ⟶ Y}
    (h : (degF (C := C) q).map a = (degF (C := C) q).map b) : a = b := by
  have hs : ∀ c : X ⟶ Y, (sHom X Y).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op
      ((degF (C := C) q).map c) = homEquiv' X Y c := fun c => by
    change (sHom X Y).map _ ((sHom X Y).map (toZeroD q).op (homEquiv' X Y c)) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    rw [show SimplexCategory.const ⦋0⦌ ⦋q⦌ 0 ≫ toZeroD q = 𝟙 _ from by
      ext : 3; exact Subsingleton.elim (α := Fin 1) _ _]
    simp
  apply (homEquiv' X Y).injective
  rw [← hs a, ← hs b, h]

end Simplicial

section Model

open HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) (q : ℕ)

/-- A tensor map `U ⊗ Δ[q] → V` as a `q`-simplex of `Map(U, V)`. -/
def ofT {U V : M} (g : tens D U Δ[q] ⟶ V) : (sHom U V).obj (op ⦋q⦌) :=
  SSet.yonedaEquiv (D.tensorEquiv U V Δ[q] g)

/-- A `q`-simplex of `Map(U, V)` as a tensor map. -/
def toT {U V : M} (s : (sHom U V).obj (op ⦋q⦌)) : tens D U Δ[q] ⟶ V :=
  (D.tensorEquiv U V Δ[q]).symm (SSet.yonedaEquiv.symm s)

@[simp] lemma ofT_toT {U V : M} (s : (sHom U V).obj (op ⦋q⦌)) : ofT D q (toT D q s) = s := by
  simp [ofT, toT]

@[simp] lemma toT_ofT {U V : M} (g : tens D U Δ[q] ⟶ V) : toT D q (ofT D q g) = g := by
  simp [ofT, toT]

lemma ofT_tensMap_comp {U U' V : M} (a : U ⟶ U') (g : tens D U' Δ[q] ⟶ V) :
    ofT D q (tensMap D a Δ[q] ≫ g) = ((degF (C := M) q).map a ≫
      (ofT D q g : (degF (C := M) q).obj U' ⟶ (degF (C := M) q).obj V)) := by
  refine Eq.trans ?_ (degF_comp q a (ofT D q g)).symm
  rw [ofT, ofT, tensMap, D.tensorEquiv_naturality_A]
  rfl

lemma ofT_comp {U V V' : M} (g : tens D U Δ[q] ⟶ V) (b : V ⟶ V') :
    ofT D q (g ≫ b) = ((ofT D q g : (degF (C := M) q).obj U ⟶ (degF (C := M) q).obj V) ≫
      (degF (C := M) q).map b) := by
  refine Eq.trans ?_ (comp_degF q b (ofT D q g)).symm
  rw [ofT, ofT, D.tensorEquiv_naturality_B]
  rfl

end Model

end StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT
