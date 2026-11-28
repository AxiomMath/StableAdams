module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.QuotientComparison
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexIntersection
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.UnitHomologyEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.QuotientLocalHomology
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.QuotientQuasiIso.CollapseQuotient
import StableAdams.Topology.Homotopy.SimplyConnected.RealizationPushout
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RetractiveQuotient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual positive-grade localized quotient comparison and clause (3)

* `pathConnected_rUnion_of_sections`, `simplyConnected_rQuot_of_sections`: for any Γ-space with rigid
  sections `X` whose sections `E_V` (`V ⊆ U`) have simply connected realizations, the realized collapse
  union is path connected and the realized quotient `rQuot X d I U` is simply connected. This is
  the argument of `pathConnected_rUnion`, `real_pushout_simplyConnected` run for an arbitrary
  `X`; it is applied below to the **localized** object
  `componentwisePLocalization p A`.
* **`weq_plQuotCmp_glDiskRigidSections`**: for the actual glDiskRigidSections object `A = glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT` at a positive
  grade `I ≠ 0`, the literal quotient comparison `plQuotCmp p A d I U` is a weak equivalence.
* **`clause3HC_componentwisePLocalization_glDiskRigidSections_iff`**: clause (3) of `componentwisePLocalization p A` at `(d, I, U)` is equivalent to the
  `FS`-image of the clause (3) square of `A` (`clause3HC_componentwisePLocalization_iff_of_weq`).

Inputs used: `sec_sc`, `sec_fin`, `glDiskRigidSections_rQuot_sc_finite_pos`
(pre-localization simple connectivity and finite integral homology); the coefficient adapter
`StableAdams.RigidQuotientQuasiIso.quasiIso_plQuotCmp_of_unit`, fed with the unit quasi-isomorphisms proved
here (`quasiIso_ηFS`, coefficient `ℤ_(p) = (SP p)⁻¹ℤ` only); locality from
`good_FS`. Generic localization is never assumed to preserve pushouts or
homotopy-cartesian squares, and no other coefficient is claimed. The base clause (3) square of `A`
is not proved here: `clause3HC_componentwisePLocalization_glDiskRigidSections_iff` is an
equivalence with it.
-/

open CategoryTheory Limits AlgebraicTopology Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing (realizedCarrier)
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Generic

variable {G : GradedGamma.{u}} (X : RigS G) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
  (U : RS m)

/-- The realized collapse union of any `X` with simply connected sections is path connected. -/
theorem pathConnected_rUnion_of_sections
    (hsc : ∀ V : RS m, V.carrier ⊆ U.carrier → SimplyConnectedSpace (SSet.toTop.obj ((X.sec m I).obj V))) :
    PathConnectedSpace (SSet.toTop.obj (rUnion X d I U : SSet.{u})) := by
  classical
  let F := X.sec m I
  have hcar : realizedCarrier (rUnion X d I U) =
      ⋃ c ∈ SecU.collapseIdx d I U, realizedCarrier (SecU.piece F U c) := by
    rw [SecU.rUnion_eq_sup d I U X]
    exact StableAdams.RetractiveQuotientConnectivity.realizedCarrier_finsetSup _ _
  have := hsc (zeroRS m) (zeroRS_le m U)
  let b₀ : SSet.toTop.obj (F.obj (zeroRS m)) := Classical.arbitrary _
  let p₀ := SSet.toTop.map (rzsec X I U) b₀
  have hpiece : ∀ c ∈ SecU.collapseIdx d I U,
      p₀ ∈ realizedCarrier (SecU.piece F U c) ∧ IsPathConnected (realizedCarrier (SecU.piece F U c)) := by
    intro c hc
    obtain ⟨h0, hcU⟩ := SecU.mem_collapseIdx d I U hc
    have := SecU.mono_map_incl F (S := ⟨c, h0⟩) hcU
    rw [SecU.piece_of F U c h0 hcU, StableAdams.RetractiveQuotientConnectivity.realizedCarrier_range]
    have := hsc (⟨c, h0⟩ : RS m) hcU
    refine ⟨⟨SSet.toTop.map (F.map (incl (S := zeroRS m) (T := ⟨c, h0⟩)
      (zeroRS_le m ⟨c, h0⟩))) b₀, ?_⟩, isPathConnected_range (SSet.toTop.map _).hom.continuous⟩
    change SSet.toTop.map (F.map _) (SSet.toTop.map (F.map _) b₀) = SSet.toTop.map (F.map _) b₀
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      StableAdams.RetractiveQuotientConnectivity.incl_comp_incl]
  have hz := StableAdams.RetractiveQuotientConnectivity.zero_mem_collapseIdx (I := I) d U
  have hS : IsPathConnected (realizedCarrier (rUnion X d I U)) := by
    rw [hcar]
    refine ⟨p₀, Set.mem_biUnion hz (hpiece _ hz).1, fun {y} hy => ?_⟩
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
    exact ((hpiece c hc).2.joinedIn p₀ (hpiece c hc).1 y hyc).mono
      (Set.subset_biUnion_of_mem (u := fun c => realizedCarrier (SecU.piece F U c)) hc)
  have e := (StableAdams.ArithmeticFractureSquare.RealizationIntersections.isClosedEmbedding_toTop_ι
    (rUnion X d I U)).isEmbedding.toHomeomorph
  have hS' : IsPathConnected (Set.range (SSet.toTop.map (rUnion X d I U).ι)) := hS
  have := isPathConnected_iff_pathConnectedSpace.1 hS'
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- The realized quotient of any `X` with simply connected sections is simply connected. -/
theorem simplyConnected_rQuot_of_sections
    (hsc : ∀ V : RS m, V.carrier ⊆ U.carrier → SimplyConnectedSpace (SSet.toTop.obj ((X.sec m I).obj V))) :
    SimplyConnectedSpace (SSet.toTop.obj (rQuot X d I U)) := by
  have := hsc U subset_rfl
  have := hsc (zeroRS m) (zeroRS_le m U)
  have := pathConnected_rUnion_of_sections X d I U hsc
  exact StableAdams.RetractiveQuotientConnectivity.real_pushout_simplyConnected (rUnion X d I U) (rUnionRetr X d I U)

end Generic

section Row

variable (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
  {I : Vec m} (hI : I ≠ zv (FinPt.of m)) (U : RS m)

/-- The actual positive-grade glDiskRigidSections object. -/
abbrev AGL : RigSObj.{1} := glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT

include hI in
/-- The localized sections of the actual glDiskRigidSections object are connected, simply connected and local. -/
theorem good_componentwisePLocalization_sec (V : RS m) :
    (((componentwisePLocalization p (AGL eT)).X.sec m I).obj V).IsConnected ∧
      SimplyConnectedSpace (SSet.toTop.obj (((componentwisePLocalization p (AGL eT)).X.sec m I).obj V)) ∧
      ∀ k, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p)
        (HZ (((componentwisePLocalization p (AGL eT)).X.sec m I).obj V) (k + 1)) := by
  have := StableAdams.RetractiveQuotientConnectivity.sec_sc eT hI V
  have h := good_FS p _ (StableAdams.RetractiveQuotientConnectivity.sec_fin eT hI V)
  rw [componentwisePLocalization_sec]
  exact h

include hI in
/-- **The `ℤ_(p)`-homology equivalence of the actual quotient comparison** (adapter + unit QIs). -/
theorem quasiIso_plQuotCmp_glDiskRigidSections :
    QuasiIso (SSet.chainComplexMap (plQuotCmp p (AGL eT) d I U) (ModuleCat.of (RP.{1} p) (RP.{1} p))) := by
  obtain ⟨hQsc, hQfin⟩ := StableAdams.RetractiveQuotientConnectivity.glDiskRigidSections_rQuot_sc_finite_pos eT d hI U
  refine StableAdams.RigidQuotientQuasiIso.quasiIso_plQuotCmp_of_unit (ModuleCat.of (RP.{1} p) (RP.{1} p)) d I U p
    (AGL eT) (fun V _ => ?_) (quasiIso_ηFS p _ hQfin)
  have := StableAdams.RetractiveQuotientConnectivity.sec_sc eT hI V
  exact quasiIso_ηFS p _ (StableAdams.RetractiveQuotientConnectivity.sec_fin eT hI V)

include hI in
/-- **The actual positive-grade quotient comparison `plQuotCmp` is a weak equivalence.** -/
theorem weq_plQuotCmp_glDiskRigidSections : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (plQuotCmp p (AGL eT) d I U) := by
  obtain ⟨hQsc, hQfin⟩ := StableAdams.RetractiveQuotientConnectivity.glDiskRigidSections_rQuot_sc_finite_pos eT d hI U
  obtain ⟨-, hLsc, hLloc⟩ := good_FS p (rQuot (AGL eT).X d I U) hQfin
  have hKsc := simplyConnected_rQuot_of_sections (componentwisePLocalization p (AGL eT)).X d I U
    (fun V _ => (good_componentwisePLocalization_sec p eT hI V).2.1)
  have hKloc := posLocal_rQuot (ArithmeticFracture.SP p) (componentwisePLocalization p (AGL eT)).X d I U
    (fun s hs => ne_of_gt ((LocalizationCalculus.mem_Spos p s).1 hs).1)
    (fun V _ => ⟨(good_componentwisePLocalization_sec p eT hI V).1, (good_componentwisePLocalization_sec p eT hI V).2.2⟩)
  have hq := quasiIso_plQuotCmp_glDiskRigidSections p eT d hI U
  exact isWeakEquivalence_of_pLocal_homology p (plQuotCmp p (AGL eT) d I U) hKloc hLloc
    (fun k => (quasiIsoAt_iff_isIso_homologyMap _ k).1 (hq.quasiIsoAt k))

include hI in
/-- **Localized clause (3) for the actual positive-grade glDiskRigidSections object.** -/
theorem clause3HC_componentwisePLocalization_glDiskRigidSections_iff :
    Clause3HC (componentwisePLocalization p (AGL eT)).X d I U ↔
      StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact ((FS p).map (tgtRetr (AGL eT).X d I U))
        ((FS p).map ((AGL eT).X.lift d I (zeroRS m))) ((FS p).map (pd (AGL eT).X d I U))
        ((FS p).map (rQuotProj (AGL eT).X d I U)) (FS_pd_proj p (AGL eT) d I U) :=
  clause3HC_componentwisePLocalization_iff_of_weq p (AGL eT) d I U (weq_plQuotCmp_glDiskRigidSections p eT d hI U)

end Row

end StableAdams.ArithmeticFractureSquare.SerreLocal
