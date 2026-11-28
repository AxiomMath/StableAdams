module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.TopologicalGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationRationalFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.TopologicalPLocalization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationFiberComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare.Totalization
open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
namespace StableAdams.RankOneFiberDegree

/-- Detection on the localized GL section implies detection on the topological
AFS section through the actual normalizer-to-GL comparison. -/
theorem actualPLocTop_afsSectionPi_injective (p : ℕ) [Fact p.Prime]
    (eT eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (completionFunctor₀ p)))
    (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
    (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (completionFunctor₀ p)) eR₁ eR))
    (k n : ℕ) (J : Vec n) (S : RS n)
    (x : SSet.toTop.obj (((afsObj (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃ ≫
      tGL (unitTop p) eT₃ eR₃)).X.sec n J).obj S))
    (h : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k)
      (realizedPLRationalProjection p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃) n J S).hom
      (x := (realizedSectionMap (pLocHomTop p eT₁ eT₃ eR₃) n J S).hom x) rfl)) :
    Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k)
      (realizedAFSRationalProjection (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃ ≫
        tGL (unitTop p) eT₃ eR₃) n J S).hom (x := x) rfl) := by
  let f := rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃
  let η := tGL (unitTop p) eT₃ eR₃
  let cmp := (realizedSectionMap (pLocHomTop p eT₁ eT₃ eR₃) n J S).hom
  let pl := (realizedPLRationalProjection p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃) n J S).hom
  let afs := (realizedAFSRationalProjection (f ≫ η) n J S).hom
  let rat := (rationalKanSectionMap f n J S).hom
  have sq : pl.comp cmp = rat.comp afs := congrArg TopCat.Hom.hom
    (realizedPLRationalProjection_cmpHom p f η _ (betaGLtop_unit p eT₃ eR₃) n J S)
  have hp : rat (afs x) = pl (cmp x) := (DFunLike.congr_fun sq x).symm
  have comm (v : HomotopyGroup (Fin k) _ x) :
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map pl rfl (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map cmp rfl v) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map rat hp (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map afs rfl v) := by
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
    apply StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr sq
  have hc := (adams_pLocalizationTop_final p eT eT₁ eT₃ eR₁ eR eR₃
    hzT hzR (topENVtx eT₁)).2.2 n J S
  intro v w hv
  apply ((StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ hc).2.2 k x).injective
  exact h ((comm v).trans ((congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map rat hp) hv).trans (comm w).symm))

end StableAdams.RankOneFiberDegree
