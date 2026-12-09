module

public import StableAdams.Topology.Homotopy.SimplyConnected.FinitelyGeneratedHomology
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.WeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.SubcomplexHEPSystem
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.HomotopyFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FractureHypotheses
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.ComparisonWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexIntersection
import StableAdams.Topology.Homotopy.SimplyConnected.RealizationPushout
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.AnodynePullbackClosure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple connectivity and finite integral homology of the actual glDiskRigidSections retractive quotient

For `X = (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X` (the actual topological GL points, `SSet.{1}`), a pointed
`d : 𝐦 → 𝐧`, a positive grade `I ≠ 0` and a pointed `U`, the actual quotient
`Q = rQuot X d I U = E_U ⊔_L B` along the actual collapse union `L = rUnion X d I U`:

* `sec_sc`, `sec_fin`, `sec_finH`: every rigid section `E_S` (`S` arbitrary, including the zero section
  `B` and every piece) is simply connected with finite integral homology — the chain
  `goodU_rigidGL` → `sc_glMayU_of` / `fin_glMayU_final` → `sc_topGL` / `fin_topGL` (`X.sec m I` is
  literally `GU (WtopGL m I)`);
* `finH_piece`, **`finH_rUnion`**: the actual pieces and their nonempty finite intersections
  (`SecU.inf_piece`) have finite homology, so the actual finite union `L` does (`finH_biSup`,
  `SecU.rUnion_eq_sup`, Mayer–Vietoris);
* **`finH_rQuot`**: `Q` has finite homology (Mayer–Vietoris for the mono-leg pushout, `finH_pushout`);
* **`pathConnected_rUnion`**: `|L|` is path connected — it is the union of the path-connected images of
  the pieces, all containing the image of the nonempty zero section;
* **`glDiskRigidSections_rQuot_sc_finite_pos`**: the conjunction of simple connectivity and finite homology, from the realized mono-leg pushout
  theorem `real_pushout_simplyConnected` and `finH_rQuot`.

No hypothesis asserts either conclusion.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ModP.Et

noncomputable section

universe u

namespace StableAdams.RetractiveQuotientConnectivity

open StableAdams.ArithmeticFractureSquare.StrictFibreGluing (realizedCarrier realizedCarrier_sup realizedCarrier_bot)

/-! ### Realized carriers -/

theorem realizedCarrier_finsetSup {K : SSet.{u}} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → K.Subcomplex) : realizedCarrier (s.sup f) = ⋃ i ∈ s, realizedCarrier (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [realizedCarrier_bot]
  | insert a s _ ih => rw [Finset.sup_insert, realizedCarrier_sup, ih, Finset.set_biUnion_insert]

theorem realizedCarrier_range {K L : SSet.{u}} (f : K ⟶ L) [Mono f] :
    realizedCarrier (SSet.Subcomplex.range f) = Set.range (SSet.toTop.map f) := by
  let e := SSet.toTop.mapIso (asIso (SSet.Subcomplex.toRange f))
  have hf : SSet.toTop.map f =
      SSet.toTop.map (SSet.Subcomplex.toRange f) ≫ SSet.toTop.map (SSet.Subcomplex.range f).ι := by
    rw [← Functor.map_comp, SSet.Subcomplex.toRange_ι]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨e.inv w, ?_⟩
    rw [hf]
    change SSet.toTop.map (SSet.Subcomplex.range f).ι (e.hom (e.inv w)) = _
    rw [show e.hom (e.inv w) = w from ConcreteCategory.congr_hom e.inv_hom_id w]
  · rintro ⟨x, rfl⟩
    exact ⟨SSet.toTop.map (SSet.Subcomplex.toRange f) x, by rw [hf]; rfl⟩

variable (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

/-- The actual topological GL points. -/
abbrev XGL := (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X

/-! ### The rigid sections -/

section Sec

variable {m : ℕ} {I : Vec m} (hI : I ≠ zv (FinPt.of m))
include hI

theorem sec_sc (S : RS m) : SimplyConnectedSpace (SSet.toTop.obj (((XGL eT).sec m I).obj S)) := by
  have : SimplyConnectedSpace (SSet.toTop.obj (StableAdams.ArithmeticFractureSquare.DiskSphere.rigidGLU I S)) :=
    (goodU_rigidGL _ _ _).1
  have := StableAdams.ArithmeticFractureSquare.DiskSphere.sc_glMayU_of I S
  exact sc_topGL S hI

theorem sec_fin (S : RS m) (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj (((XGL eT).sec m I).obj S))) k) :=
  fin_topGL S hI (StableAdams.ArithmeticFractureSquare.DiskSphere.fin_glMayU_final I S) k

theorem sec_finH (S : RS m) : FinH (ULift.{1} ℤ) (((XGL eT).sec m I).obj S) := fun k =>
  (moduleFinite_singH_real_iff (ULift.{1} ℤ) _ k).1 (sec_fin eT hI S k)

theorem finH_range_incl {S U : RS m} (h : S.carrier ⊆ U.carrier) :
    FinH (ULift.{1} ℤ) (SSet.Subcomplex.range (((XGL eT).sec m I).map (incl h)) : SSet.{1}) := by
  have := SecU.mono_map_incl ((XGL eT).sec m I) h
  exact finH_of_iso (asIso (SSet.Subcomplex.toRange _)) (sec_finH eT hI S)

theorem finH_piece (U : RS m) (c : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ c)
    (hc : c ⊆ U.carrier) : FinH (ULift.{1} ℤ) (SecU.piece ((XGL eT).sec m I) U c : SSet.{1}) :=
  finH_congr (SecU.piece_of _ U c h0 hc).symm (finH_range_incl eT hI (S := ⟨c, h0⟩) hc)

end Sec

/-! ### The collapse union and the quotient -/

section Quot

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) {I : Vec m} (hI : I ≠ zv (FinPt.of m)) (U : RS m)
include hI

omit hI in
open Classical in
theorem zero_mem_collapseIdx : (zeroRS m).carrier ∈ SecU.collapseIdx d I U :=
  Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (zeroRS_le m U), (zeroRS m).base_mem, Or.inl rfl⟩

omit hI in
theorem collapseIdx_nonempty : (SecU.collapseIdx d I U).Nonempty :=
  ⟨_, zero_mem_collapseIdx d U⟩

/-- **The actual collapse union has finite integral homology.** -/
theorem finH_rUnion : FinH (ULift.{1} ℤ) (rUnion (XGL eT) d I U : SSet.{1}) := by
  refine finH_congr ((SecU.rUnion_eq_sup d I U (XGL eT)).trans
    (Finset.sup_eq_iSup _ _)).symm ?_
  refine finH_biSup (collapseIdx_nonempty d U) _ fun T hT hTne => ?_
  have hall : ∀ c ∈ T, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier :=
    fun c hc => SecU.mem_collapseIdx d I U (hT hc)
  refine finH_congr ((SecU.inf_piece _ U hTne hall).symm.trans (Finset.inf_eq_iInf _ _)) ?_
  exact finH_piece eT hI U _ (SecU.inf_mem_zero fun c hc => (hall c hc).1)
    (SecU.inf_sub U hTne fun c hc => (hall c hc).2)

/-- **The actual retractive quotient has finite integral homology.** -/
theorem finH_rQuot : FinH (ULift.{1} ℤ) (rQuot (XGL eT) d I U) :=
  finH_pushout (IsPushout.of_hasPushout (rUnion (XGL eT) d I U).ι (rUnionRetr (XGL eT) d I U))
    (finH_rUnion eT d hI U) (sec_finH eT hI U) (sec_finH eT hI (zeroRS m))

omit hI in
theorem incl_comp_incl {S T V : RS m} (h₁ : S.carrier ⊆ T.carrier) (h₂ : T.carrier ⊆ V.carrier) :
    (incl h₁ ≫ incl h₂ : S ⟶ V) = incl (h₁.trans h₂) :=
  StableAdams.SectionedFibrationClassification.RigidSubset.hom_ext (by
    rw [StableAdams.SectionedFibrationClassification.RigidSubset.comp_supp]
    exact Finset.inter_eq_left.2 h₁)

/-- **The realized actual collapse union is path connected.** -/
theorem pathConnected_rUnion :
    PathConnectedSpace (SSet.toTop.obj (rUnion (XGL eT) d I U : SSet.{1})) := by
  let F := (XGL eT).sec m I
  have hcar : realizedCarrier (rUnion (XGL eT) d I U) =
      ⋃ c ∈ SecU.collapseIdx d I U, realizedCarrier (SecU.piece F U c) := by
    rw [SecU.rUnion_eq_sup d I U (XGL eT)]
    exact realizedCarrier_finsetSup _ _
  have := sec_sc eT hI (zeroRS m)
  let b₀ : SSet.toTop.obj (F.obj (zeroRS m)) := Classical.arbitrary _
  let p₀ := SSet.toTop.map (rzsec (XGL eT) I U) b₀
  have hpiece : ∀ c ∈ SecU.collapseIdx d I U,
      p₀ ∈ realizedCarrier (SecU.piece F U c) ∧ IsPathConnected (realizedCarrier (SecU.piece F U c)) := by
    intro c hc
    obtain ⟨h0, hcU⟩ := SecU.mem_collapseIdx d I U hc
    have := SecU.mono_map_incl F (S := ⟨c, h0⟩) hcU
    rw [SecU.piece_of F U c h0 hcU, realizedCarrier_range]
    have := sec_sc eT hI (⟨c, h0⟩ : RS m)
    refine ⟨⟨SSet.toTop.map (F.map (incl (S := zeroRS m) (T := ⟨c, h0⟩)
      (zeroRS_le m ⟨c, h0⟩))) b₀, ?_⟩, isPathConnected_range (SSet.toTop.map _).hom.continuous⟩
    change SSet.toTop.map (F.map _) (SSet.toTop.map (F.map _) b₀) = SSet.toTop.map (F.map _) b₀
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, incl_comp_incl]
  have hS : IsPathConnected (realizedCarrier (rUnion (XGL eT) d I U)) := by
    rw [hcar]
    refine ⟨p₀, Set.mem_biUnion (zero_mem_collapseIdx d U) (hpiece _ (zero_mem_collapseIdx d U)).1,
      fun {y} hy => ?_⟩
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
    exact ((hpiece c hc).2.joinedIn p₀ (hpiece c hc).1 y hyc).mono
      (Set.subset_biUnion_of_mem (u := fun c => realizedCarrier (SecU.piece F U c)) hc)
  have e := (StableAdams.ArithmeticFractureSquare.RealizationIntersections.isClosedEmbedding_toTop_ι
    (rUnion (XGL eT) d I U)).isEmbedding.toHomeomorph
  have hS' : IsPathConnected (Set.range (SSet.toTop.map (rUnion (XGL eT) d I U).ι)) := hS
  have := isPathConnected_iff_pathConnectedSpace.1 hS'
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- **The actual positive-grade retractive quotient is simply connected with finite integral
homology in every degree.** -/
theorem glDiskRigidSections_rQuot_sc_finite_pos :
    SimplyConnectedSpace
      (SSet.toTop.obj (rQuot (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X d I U)) ∧
    (∀ k : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
        (TopCat.of (SSet.toTop.obj
          (rQuot (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X d I U))) k)) := by
  refine ⟨?_, fun k => (moduleFinite_singH_real_iff (ULift.{1} ℤ) _ k).2 (finH_rQuot eT d hI U k)⟩
  have := sec_sc eT hI U
  have := sec_sc eT hI (zeroRS m)
  have := pathConnected_rUnion eT d hI U
  exact real_pushout_simplyConnected (rUnion (XGL eT) d I U) (rUnionRetr (XGL eT) d I U)

end Quot

end StableAdams.RetractiveQuotientConnectivity

end
