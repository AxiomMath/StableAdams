module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.Grade
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionSplitting
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.SphereCoordinateProjection
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.FunctorialDiagram
import Mathlib.Analysis.Complex.Convex
import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.ComplexPoints
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic normalizer piece at the empty support

For a grading `J : Fin n → ℕ`, the rigid analytic piece at the empty support,
`E0an(D_J^∅) = diag Sing P((D_J^∅)_ℂ)`, is identified by actual maps with the classifying model of
the analytic complementary group `G_J = ∏_t N_{J t}(ℂ)`:

* **`anEmptyIso`**: `E0an(D_J^∅) ≅ (∏_{Fin 0} ⋯ × diag Sing B(G_J)) × diag Sing E(K_J)`
  (`E0anRigIso`, `anRigTopIso`, `tgtSplit`);
* **`anEmptyToBG`**, **`weq_anEmptyToBG`**: the actual composite of the two product projections
  `E0an(D_J^∅) ⟶ diag Sing B(G_J)` is a weak equivalence (`E(K_J)` weakly contractible,
  `wContr_diagSing_reg`; the empty sphere product is a point);
* **`pc_normalizer_one`**: `N_1(ℂ) ≅ (ℂˣ)^1 ⋊ Σ_1` (`normCEquiv`) is path connected; hence so is
  the complementary group at the frame grade `rankOneGrade` (`vecI_rankOneGrade`:
  `vecI rankOneGrade = (1)`) and empty support (`pc_compGroup_rankOne`); `nz_zeroRS`: the base
  support `zeroRS n` has `nz = ∅`;
* `homCoord`, **`bIso`**: a continuous homomorphism induces a coordinate functor of bar nerve
  spaces, and an isomorphism of topological groups induces an isomorphism of them;
* `EtFp`: the coefficient functor `A ↦ Ét_p(A) = Map(ét_p(Spec ℂ), ét_p(A))` of the étale rows.
-/

open CategoryTheory CategoryTheory.Limits Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.RankOneFiberDegree

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneNorm

/-- The swap of a levelwise product. -/
def prodSwap (K Z : SSet.{u}) : StableAdams.ArithmeticFractureSquare.Bar.prodSSet K Z ≅ StableAdams.ArithmeticFractureSquare.Bar.prodSSet Z K :=
  NatIso.ofComponents (fun _ => Equiv.toIso (Equiv.prodComm _ _)) (fun _ => rfl)

/-- A simplicial set with nonempty subsingleton levels is weakly contractible. -/
theorem wContr_of_subsingleton (Z : SSet.{0}) (hs : ∀ k, Subsingleton (Z.obj k)) (z : ∀ k, Z.obj k) : WContr Z :=
  wContr_of_weak_to_terminal (isTerminalOfSubsingleton Z hs z) (𝟙 Z) (SSetW.isWeakEquivalence_of_isIso _)

section Empty

variable {n : ℕ} (J : Fin n → ℕ)

set_option maxHeartbeats 2000000 in
/-- **The rigid analytic piece at the empty support, split.** -/
def anEmptyIso : E0an.obj (rigC PZ CT hRT J ∅) ≅
    StableAdams.ArithmeticFractureSquare.Bar.prodSSet (StableAdams.ArithmeticFractureSquare.Bar.prodSSet
      (StableAdams.ArithmeticFractureSquare.Bar.piSSet fun k : Fin (∅ : Finset (Fin n)).card =>
        diagSing (topDiag (anXiAct fixedSN (J (sEnum ∅ k)))))
      (diagSing (topDiag (trivTopAct (anCompGroup fixedSN J ∅))))) (diagSing (topDiag (anRegAct J))) :=
  E0anRigIso J ∅ ≪≫ bisimplicialDiag.mapIso (Functor.isoWhiskerRight (anRigTopIso J ∅) TopCat.toSSet) ≪≫
    tgtSplit J ∅

theorem wContr_emptyPi :
    WContr (StableAdams.ArithmeticFractureSquare.Bar.piSSet fun k : Fin (∅ : Finset (Fin n)).card =>
      diagSing (topDiag (anXiAct fixedSN (J (sEnum ∅ k))))) :=
  wContr_of_subsingleton _ (fun _ => ⟨fun _ _ => funext fun k => Fin.elim0 k⟩) (fun _ k => Fin.elim0 k)

/-- **The actual map of the empty-support piece to the classifying model of `G_J`.** -/
def anEmptyToBG : E0an.obj (rigC PZ CT hRT J ∅) ⟶ diagSing (topDiag (trivTopAct (anCompGroup fixedSN J ∅))) :=
  (anEmptyIso J).hom ≫ prodFstS _ _ ≫ (prodSwap _ _).hom ≫ prodFstS _ _

set_option maxHeartbeats 2000000 in
theorem weq_anEmptyToBG : SSetW.IsWeakEquivalence (anEmptyToBG J) :=
  (SSetW.isWeakEquivalence_of_isIso _).comp ((weq_prodFstS_of_wContr _ _ (wContr_diagSing_reg (KHsn J))).comp
    ((SSetW.isWeakEquivalence_of_isIso _).comp (weq_prodFstS_of_wContr _ _ (wContr_emptyPi J))))

end Empty

/-! ### The rank-one grade -/

/-- **The analytic normalizer `N_1(ℂ) ≅ ℂˣ ⋊ Σ_1` is path connected.** -/
theorem pc_normalizer_one : PathConnectedSpace (fixedSN.GP 1) := by
  let f : (Fin (0 + 1) → ℂˣ) → fixedSN.GP (0 + 1) := fun t =>
    (normCEquiv 0).symm (show NC 0 from ⟨t, 1⟩)
  have hf : Continuous f := (continuous_normCEquiv_symm 0).comp
    ((continuous_ts_iff (permAction (0 + 1) ℂˣ) _).2 ⟨continuous_id, continuous_const⟩)
  have hs : Function.Surjective f := fun g => by
    refine ⟨(normCEquiv 0 g : (Fin (0 + 1) → ℂˣ) ⋊[permAction (0 + 1) ℂˣ] Equiv.Perm (Fin (0 + 1))).left, ?_⟩
    change (normCEquiv 0).symm _ = g
    rw [MulEquiv.symm_apply_eq]
    exact SemidirectProduct.ext rfl (Subsingleton.elim _ _)
  rw [pathConnectedSpace_iff_univ, ← hs.range_eq]
  exact isPathConnected_range hf

theorem vecI_rankOneGrade (t : Fin 1) : vecI rankOneGrade t = 1 := by
  fin_cases t
  rfl

theorem nz_zeroRS (n : ℕ) : nz (zeroRS n).carrier = ∅ := by
  ext t
  simp [nz, zeroRS, Fin.succ_ne_zero]

instance pc_compGroup_rankOne : PathConnectedSpace (anCompGroup fixedSN (vecI rankOneGrade) ∅) := by
  have h1 := pc_normalizer_one
  have : ∀ t : {t : Fin 1 // t ∉ (∅ : Finset (Fin 1))}, PathConnectedSpace (fixedSN.GP (vecI rankOneGrade t.1)) :=
    fun t => by rw [vecI_rankOneGrade]; exact h1
  infer_instance

/-! ### Bar nerve spaces of continuous homomorphisms -/

section GL1

variable {G G' : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace G'] [Group G'] [IsTopologicalGroup G']

/-- The bar nerve-space coordinate functor of a continuous homomorphism. -/
def homCoord (φ : G →* G') (hφ : Continuous φ) : TopSimpCoord (trivTopAct G) (trivTopAct G') where
  Ψ :=
    { Φ := fun _ =>
        { F := fun x => x
          L := fun _ g => φ g
          tgt := fun _ _ => rfl
          one := fun _ => map_one φ
          mul := fun _ g h => map_mul φ g h }
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := continuous_id
  contL _ := hφ.comp continuous_snd

/-- **A topological group isomorphism induces an isomorphism of bar nerve spaces.** -/
def bIso (e : G ≃* G') (he : Continuous e) (he' : Continuous e.symm) :
    topDiag (trivTopAct G) ≅ topDiag (trivTopAct G') where
  hom := (homCoord e.toMonoidHom he).topDiagHom
  inv := (homCoord e.symm.toMonoidHom he').topDiagHom
  hom_inv_id := NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p => by
    change ((p.1, fun k => e.symm (e (p.2 k))) : (topDiag (trivTopAct G)).obj s) = p
    exact Prod.ext rfl (funext fun k => e.symm_apply_apply (p.2 k)))
  inv_hom_id := NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p => by
    change ((p.1, fun k => e (e.symm (p.2 k))) : (topDiag (trivTopAct G')).obj s) = p
    exact Prod.ext rfl (funext fun k => e.apply_symm_apply (p.2 k)))

end GL1

/-- The unique index of the rank-one complementary group. -/
instance uniqueIdx : Unique {t : Fin 1 // t ∉ (∅ : Finset (Fin 1))} :=
  ⟨⟨⟨0, Finset.notMem_empty 0⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-! ### The coefficient functor of the étale rows -/

section Kan

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

variable (p : ℕ) [Fact p.Prime]

/-- The coefficient functor `A ↦ Ét_p(A) = Map(ét_p(Spec ℂ), ét_p(A))` of the étale rows. -/
abbrev EtFp : EtGamma.LFTSimp ⥤ SSet.{1} :=
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison.etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (StableAdams.EtaleHomotopyType.etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))

end Kan

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneNorm
