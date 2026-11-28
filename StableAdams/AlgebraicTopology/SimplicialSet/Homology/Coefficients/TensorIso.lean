module



public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Simplicial homology with vector-space coefficients over a field

For a functor `F` which is additive, preserves coproducts and preserves homology,
`H_n(Y; F R) ≅ F (H_n(Y; R))` (`homologyCoeffIso`).  Over a field `K` every vector space `M` is
flat, so `M ⊗ -` is such a functor, and `H_n(S; M) ≅ M ⊗_K H_n(S; K)` (`homologyCoeffTensorIso`).
Consequently, if `H_n(S; K) = 0` then `H_n(S; M) = 0` for every `K`-vector space `M`, with no
finite-dimensionality assumption on `M` (`isZero_homology_of_isZero_homology_unit`).
-/

@[expose] public section

namespace StableAdams.EtaleHomotopyType.OddSphere.LoopHomology

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicTopology

universe w v v' u u'

section Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C)

/-- For a functor `F` which is additive, preserves coproducts and preserves homology, simplicial
homology with coefficients in `F R` is `F` applied to simplicial homology with coefficients in
`R`: `H_n(Y; F R) ≅ F (H_n(Y; R))`. -/
noncomputable def homologyCoeffIso (Y : SSet.{w}) (n : ℕ) :
    Y.homology (F.obj R) n ≅ F.obj (Y.homology R n) :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).mapIso
    ((SSet.chainComplexFunctorObjCompMapIso F R).app Y).symm ≪≫
    ((Y.chainComplex R).sc n).mapHomologyIso F

end Functor

variable {K : Type u} [Field K]

/-- Over a field every module is flat, so tensoring with a `K`-vector space preserves exactness,
hence homology. -/
instance preservesHomology_tensorLeft (M : ModuleCat.{u} K) : (tensorLeft M).PreservesHomology :=
  have : Module.Flat K M := Module.Flat.of_free
  Functor.preservesHomology_of_map_exact _ fun S hS => Module.Flat.lTensor_shortComplex_exact M S hS

/-- **Universal coefficients over a field.**  For a `K`-vector space `M` and a simplicial set `S`,
`H_n(S; M) ≅ M ⊗_K H_n(S; K)`. -/
noncomputable def homologyCoeffTensorIso (M : ModuleCat.{u} K) (S : SSet.{u}) (n : ℕ) :
    S.homology M n ≅ M ⊗ S.homology (ModuleCat.of K K) n :=
  (HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).mapIso
      (((SSet.chainComplexFunctor (ModuleCat.{u} K)).mapIso (ρ_ M).symm).app S) ≪≫
    homologyCoeffIso (tensorLeft M) (ModuleCat.of K K) S n

/-- **The coefficient lemma over a field.**  If `H_n(S; K) = 0` then `H_n(S; M) = 0` for every
`K`-vector space `M` (not necessarily finite dimensional). -/
theorem isZero_homology_of_isZero_homology_unit (M : ModuleCat.{u} K) (S : SSet.{u}) (n : ℕ)
    (h : IsZero (S.homology (ModuleCat.of K K) n)) : IsZero (S.homology M n) :=
  ((tensorLeft M).map_isZero h).of_iso (homologyCoeffTensorIso M S n)

end StableAdams.EtaleHomotopyType.OddSphere.LoopHomology
