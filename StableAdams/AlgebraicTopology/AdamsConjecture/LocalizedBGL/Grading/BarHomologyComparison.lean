module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Basic
public import StableAdams.Algebra.Homology.EilenbergZilber.AlexanderWhitneyShuffle
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.Algebra.Homology.TotalComplex.DiagonalComparisonInRange
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.LevelHomologyComparison
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite homology comparison for successive literal Γ-bars

The outer zero column is a point. Consequently column isomorphisms through
one degree and epimorphisms through the next gain one degree on the diagonal.
All identifications intertwine the actual Segal level maps.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.ConnectiveComplexKTheory.GammaConnectivity
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.EilenbergZilber
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

private abbrev moduleSimplices (R : Type u) [Ring R] :
    SSet.{u} ⥤ SimplicialObject (ModuleCat.{u} R) :=
  (sigmaConst ⋙ SimplicialObject.whiskering (Type u) (ModuleCat.{u} R)).obj
    (ModuleCat.of R R)

/-- Chains on both directions of the literal sphere-degree `n` Γ-bar. -/
abbrev nablaChainsBis (B : GammaSpace.{u}) (n : ℕ) (R : Type u) [Ring R] :
    BisimplicialObject (ModuleCat.{u} R) :=
  nablaBis B n ⋙ PtSSet.toSSet ⋙ moduleSimplices R

/-- A Γ-map induces the literal map of bisimplicial chains. -/
abbrev nablaChainsBisMap {B C : GammaSpace.{u}} (f : B ⟶ C) (n : ℕ)
    (R : Type u) [Ring R] : nablaChainsBis B n R ⟶ nablaChainsBis C n R :=
  Functor.whiskerRight (nablaBisMap f n) (PtSSet.toSSet ⋙ moduleSimplices R)

private def diagonalSimplicesIso (B : GammaSpace.{u}) (n : ℕ) (R : Type u) [Ring R] :
    diag.obj (nablaChainsBis B n R) ≅
      (moduleSimplices R).obj (PtSSet.toSSet.obj (B.nablaLevel (n + 1))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {K L} θ => by
    change (sigmaConst.obj (ModuleCat.of R R)).map
        (PtSSet.forgetPt.map (((nablaBis B n).map θ).app K)) ≫
        (sigmaConst.obj (ModuleCat.of R R)).map
          (PtSSet.forgetPt.map (((nablaBis B n).obj L).map θ)) ≫ 𝟙 _ =
      𝟙 _ ≫ (sigmaConst.obj (ModuleCat.of R R)).map
        (PtSSet.forgetPt.map ((B.nablaLevel (n + 1)).map θ))
    rw [Category.comp_id, Category.id_comp, ← Functor.map_comp, ← Functor.map_comp,
      nablaBis_diag_map]
    rfl)

/-- Diagonal chains identify with chains of the actual next spectrum level. -/
def nablaChainsDiagonalIso (B : GammaSpace.{u}) (n : ℕ) (R : Type u) [Ring R] :
    F₂.obj (nablaChainsBis B n R) ≅
      (PtSSet.toSSet.obj (B.nablaLevel (n + 1))).chainComplex (ModuleCat.of R R) :=
  (alternatingFaceMapComplex (ModuleCat.{u} R)).mapIso (diagonalSimplicesIso B n R)

/-- The diagonal identification intertwines the actual next-level map. -/
theorem nablaChainsDiagonalIso_naturality {B C : GammaSpace.{u}} (f : B ⟶ C)
    (n : ℕ) (R : Type u) [Ring R] :
    F₂.map (nablaChainsBisMap f n R) ≫ (nablaChainsDiagonalIso C n R).hom =
      (nablaChainsDiagonalIso B n R).hom ≫
        SSet.chainComplexMap (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f (n + 1)))
          (ModuleCat.of R R) := by
  have h : diag.map (nablaChainsBisMap f n R) ≫ (diagonalSimplicesIso C n R).hom =
      (diagonalSimplicesIso B n R).hom ≫
        (moduleSimplices R).map (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f (n + 1))) := by
    apply NatTrans.ext
    funext K
    change (sigmaConst.obj (ModuleCat.of R R)).map
        (PtSSet.forgetPt.map ((f.hom.app ((sphere (n + 1)).obj K)).app K)) ≫ 𝟙 _ =
      𝟙 _ ≫ (sigmaConst.obj (ModuleCat.of R R)).map
        (PtSSet.forgetPt.map ((f.hom.app ((sphere (n + 1)).obj K)).app K))
    simp
  have hh := congrArg ((alternatingFaceMapComplex (ModuleCat.{u} R)).map) h
  simp only [Functor.map_comp] at hh
  change (alternatingFaceMapComplex (ModuleCat.{u} R)).map
      (diag.map (nablaChainsBisMap f n R)) ≫
      (alternatingFaceMapComplex (ModuleCat.{u} R)).map (diagonalSimplicesIso C n R).hom =
    (alternatingFaceMapComplex (ModuleCat.{u} R)).map (diagonalSimplicesIso B n R).hom ≫
      (alternatingFaceMapComplex (ModuleCat.{u} R)).map
        ((moduleSimplices R).map (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f (n + 1))))
  exact hh

/-- The outer zero column is the constant point at every sphere degree. -/
def nablaZeroColumnPointIso (B : GammaSpace.{u}) (n : ℕ) :
    PtSSet.toSSet.obj ((nablaBis B n).obj (op ⦋0⦌)) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{u + 1} :=
  NatIso.ofComponents (fun K =>
    { hom := TypeCat.ofHom (fun _ => PUnit.unit)
      inv := TypeCat.ofHom (fun _ => ((nablaBis B n).obj (op ⦋0⦌)).obj K |>.point)
      hom_inv_id := by ext x; exact (nablaBis_zero_subsingleton B n K).elim _ _
      inv_hom_id := by ext x; rfl }) (fun {_ _} _ => by ext x; rfl)

private theorem zeroColumn_homology_isZero (B : GammaSpace.{u}) (n : ℕ)
    (R : Type u) [Ring R] (i : ℕ) (hi : i ≠ 0) :
    IsZero (SSet.homology (PtSSet.toSSet.obj ((nablaBis B n).obj (op ⦋0⦌)))
      (ModuleCat.of R R) i) := by
  let H : SSet.{u} ⥤ ModuleCat.{u} R :=
    (SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⋙
      homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) i
  exact (constant_simplicial_homology_isZero PUnit.{u + 1} R i hi).of_iso
    (H.mapIso (nablaZeroColumnPointIso B n))

/-- The actual map of outer-zero columns is invertible on positive homology. -/
theorem nablaZeroColumn_homology_isIso {B C : GammaSpace.{u}} (f : B ⟶ C)
    (n : ℕ) (R : Type u) [Ring R] (i : ℕ) (hi : i ≠ 0) :
    IsIso (SSet.homologyMap (PtSSet.toSSet.map ((nablaBisMap f n).app (op ⦋0⦌)))
      (ModuleCat.of R R) i) :=
  IsZero.isIso (zeroColumn_homology_isZero B n R i hi)
    (zeroColumn_homology_isZero C n R i hi) _

/-- A point in outer degree zero improves a finite column isomorphism range by one. -/
theorem nabla_homology_isIso_step {B C : GammaSpace.{u}} (f : B ⟶ C)
    (n N : ℕ) (R : Type u) [Ring R]
    (hIso : ∀ a i, i ≤ N → IsIso (SSet.homologyMap
      (PtSSet.toSSet.map ((nablaBisMap f n).app a)) (ModuleCat.of R R) i))
    (hEpi : ∀ a i, i ≤ N + 1 → Epi (SSet.homologyMap
      (PtSSet.toSSet.map ((nablaBisMap f n).app a)) (ModuleCat.of R R) i))
    (k : ℕ) (hk : k ≤ N + 1) :
    IsIso (SSet.homologyMap (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f (n + 1)))
      (ModuleCat.of R R) k) := by
  have hI : ∀ i q, i + q ≤ N + 1 → IsIso (homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map
        ((nablaChainsBisMap f n R).app (op ⦋q⦌))) i) := by
    intro i q hiq
    change IsIso (SSet.homologyMap (PtSSet.toSSet.map ((nablaBisMap f n).app (op ⦋q⦌)))
      (ModuleCat.of R R) i)
    by_cases hi : i ≤ N
    · exact hIso _ _ hi
    · have hq : q = 0 := by omega
      subst q
      exact nablaZeroColumn_homology_isIso f n R i (by omega)
  have hE : ∀ i q, i + q ≤ N + 2 → Epi (homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map
        ((nablaChainsBisMap f n R).app (op ⦋q⦌))) i) := by
    intro i q hiq
    change Epi (SSet.homologyMap (PtSSet.toSSet.map ((nablaBisMap f n).app (op ⦋q⦌)))
      (ModuleCat.of R R) i)
    by_cases hi : i ≤ N + 1
    · exact hEpi _ _ hi
    · have hq : q = 0 := by omega
      subst q
      have := nablaZeroColumn_homology_isIso f n R i (by omega)
      infer_instance
  have := isIso_diagonal_homologyMap_of_columns (nablaChainsBisMap f n R) (N + 1) hI hE k hk
  have h := congrArg (fun g => homologyMap g k) (nablaChainsDiagonalIso_naturality f n R)
  simp only [homologyMap_comp] at h
  rw [← isIso_comp_left_iff (homologyMap (nablaChainsDiagonalIso B n R).hom k), ← h]
  infer_instance

/-- The same column hypotheses give an epimorphism one degree beyond the isomorphism range. -/
theorem nabla_homology_epi_step {B C : GammaSpace.{u}} (f : B ⟶ C)
    (n N : ℕ) (R : Type u) [Ring R]
    (hIso : ∀ a i, i ≤ N → IsIso (SSet.homologyMap
      (PtSSet.toSSet.map ((nablaBisMap f n).app a)) (ModuleCat.of R R) i))
    (hEpi : ∀ a i, i ≤ N + 1 → Epi (SSet.homologyMap
      (PtSSet.toSSet.map ((nablaBisMap f n).app a)) (ModuleCat.of R R) i)) :
    Epi (SSet.homologyMap (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f (n + 1)))
      (ModuleCat.of R R) (N + 2)) := by
  have hI : ∀ i q, i + q < N + 2 → IsIso (homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map
        ((nablaChainsBisMap f n R).app (op ⦋q⦌))) i) := by
    intro i q hiq
    change IsIso (SSet.homologyMap (PtSSet.toSSet.map ((nablaBisMap f n).app (op ⦋q⦌)))
      (ModuleCat.of R R) i)
    by_cases hi : i ≤ N
    · exact hIso _ _ hi
    · have hq : q = 0 := by omega
      subst q
      exact nablaZeroColumn_homology_isIso f n R i (by omega)
  have hE : ∀ i q, i + q ≤ N + 2 → Epi (homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map
        ((nablaChainsBisMap f n R).app (op ⦋q⦌))) i) := by
    intro i q hiq
    change Epi (SSet.homologyMap (PtSSet.toSSet.map ((nablaBisMap f n).app (op ⦋q⦌)))
      (ModuleCat.of R R) i)
    by_cases hi : i ≤ N + 1
    · exact hEpi _ _ hi
    · have hq : q = 0 := by omega
      subst q
      have := nablaZeroColumn_homology_isIso f n R i (by omega)
      infer_instance
  have := epi_diagonal_homologyMap_of_columns (nablaChainsBisMap f n R) (N + 2) hI hE
  have h := congrArg (fun g => homologyMap g (N + 2)) (nablaChainsDiagonalIso_naturality f n R)
  simp only [homologyMap_comp] at h
  have he : Epi (homologyMap (nablaChainsDiagonalIso B n R).hom (N + 2) ≫
      homologyMap (SSet.chainComplexMap
        (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f (n + 1))) (ModuleCat.of R R)) (N + 2)) := by
    rw [← h]
    infer_instance
  exact epi_of_epi (homologyMap (nablaChainsDiagonalIso B n R).hom (N + 2)) _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
