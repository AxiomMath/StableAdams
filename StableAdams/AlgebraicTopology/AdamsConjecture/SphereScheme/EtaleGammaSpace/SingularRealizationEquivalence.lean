module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.LevelwiseSingular
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.SpecContractible
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.CechZigzagEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerveRow
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyInvariance
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientPresentation
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.LocallyCompactHausdorff
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.CollapseHomotopyEquiv
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLeg
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.ContractibleSource
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.LevelwiseWeakInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Inputs of the rigid `z`-equivalence: the analytic leg and `Map(K, -)`

* `singDiag_weq_of_levelwise`: **the Sing-of-realization adapter** for
  `isWeak_map_of_levelwise`/`isWeak_qZ`/`qZ_natural`: a levelwise weak homotopy equivalence of proper
  CGWH simplicial spaces induces an `SSetW` weak equivalence of the diagonal singular simplicial sets;
* `singZ_weq`: hence the analytic map `diag Sing P(homL z)` of the actual rigid nerves is a weak
  equivalence, given CGWH and properness of the two analytic nerves (the levelwise statement is
  proved: `isWeak_homDiag_app`; so is CGWH: `isCGWH_nEN`, `isCGWH_nSN`);
* `mapK_weq`: `Map(K, -)` preserves weak equivalences once `K` is weakly contractible (constant-map
  embedding, `constMap_isWeakEquivalence_of_contractible`, `constMap_pre_map`).
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

open SimplicialRigidCover StableAdams.EtaleHomotopyType HoLim StableAdams.SimplicialSpaceRealization

/-! ### The Sing-of-realization adapter -/

/-- **Levelwise weak equivalences of proper CGWH spaces give weak equivalences of `diag Sing`.** -/
theorem singDiag_weq_of_levelwise {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Z ⟶ Z')
    (hZ : IsCGWHSimplicial Z) (hZ' : IsCGWHSimplicial Z') (hP : IsProperSimplicialSpace Z)
    (hP' : IsProperSimplicialSpace Z') (hf : ∀ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f.app n).hom) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (singMap f)) := by
  have hm := isWeak_map_of_levelwise f hZ hZ' hP hP' hf
  have hsq : (qZ Z').comp (SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (singMap f))).hom =
      (StableAdams.SimplicialSpaceRealization.map f).comp (qZ Z) := ContinuousMap.ext (qZ_natural f)
  have h2 : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      ((qZ Z').comp (SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (singMap f))).hom) := by
    rw [hsq]; exact hm.comp (isWeak_qZ hZ hP)
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_left (isWeak_qZ hZ' hP') h2

/-- On maps, `singBisimp ⋙ bisimplicialDiag` is `Bisimplicial.diag` of `singMap`. -/
lemma singBisimp_diag_map {Xo Yo : SimplicialObject (Over SpecC)} (φ : Xo ⟶ Yo) :
    (singBisimp ⋙ bisimplicialDiag).map φ =
      StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (singMap (Functor.whiskerRight φ ptFunctor)) := rfl

namespace EtGamma

open GradedPermCat

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- A locally compact Hausdorff space is compactly generated (via `Unit × Y`). -/
lemma uCG_of_locallyCompact (Y : Type) [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] :
    UCompactlyGeneratedSpace.{0} Y := by
  have : UCompactlyGeneratedSpace.{0} (Unit × Y) := compactlyGenerated_prod
  exact uCompactlyGeneratedSpace_of_coinduced (Homeomorph.punitProd Y).continuous
    (Homeomorph.punitProd Y).coinduced_eq.symm

/-- Degreewise, the analytic rigid nerves are locally compact Hausdorff. -/
lemma lcT2_nerve {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
    [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (s : SimplexCategoryᵒᵖ) :
    LocallyCompactSpace (Pt ((BlockPres.rowSO (P := P) J S s.unop.len).obj s).hom) ∧
      T2Space (Pt ((BlockPres.rowSO (P := P) J S s.unop.len).obj s).hom) :=
  ⟨(BlockPres.rowPtHomeo J S s.unop.len s).isOpenEmbedding.locallyCompactSpace,
    (BlockPres.rowPtHomeo J S s.unop.len s).isEmbedding.t2Space⟩

/-- **The actual analytic rigid nerve of `(E, N)` is a CGWH simplicial space.** -/
theorem isCGWH_nEN : IsCGWHSimplicial (anSO (nEN J S)) where
  cg s := by
    obtain ⟨h1, h2⟩ := lcT2_nerve (P := PEN) J S s
    exact @uCG_of_locallyCompact ((anSO (nEN J S)).obj s) _ h1 h2
  wh s := by
    obtain ⟨-, h2⟩ := lcT2_nerve (P := PEN) J S s
    exact @StableAdams.ArithmeticFractureSquare.CWHEP.isWeakHausdorff_of_t2 ((anSO (nEN J S)).obj s) _ h2

/-- **The actual analytic rigid nerve of `(S, N)` is a CGWH simplicial space.** -/
theorem isCGWH_nSN : IsCGWHSimplicial (anSO (nSN J S)) where
  cg s := by
    obtain ⟨h1, h2⟩ := lcT2_nerve (P := PSN) J S s
    exact @uCG_of_locallyCompact ((anSO (nSN J S)).obj s) _ h1 h2
  wh s := by
    obtain ⟨-, h2⟩ := lcT2_nerve (P := PSN) J S s
    exact @StableAdams.ArithmeticFractureSquare.CWHEP.isWeakHausdorff_of_t2 ((anSO (nSN J S)).obj s) _ h2

/-- **The analytic leg of the rigid `z`**: `diag Sing P(homL z)` is a weak equivalence, given CGWH and
properness of the actual analytic rigid nerves. -/
theorem singZ_weq (hZ : IsCGWHSimplicial (anSO (nEN J S))) (hZ' : IsCGWHSimplicial (anSO (nSN J S)))
    (hP : IsProperSimplicialSpace (anSO (nEN J S))) (hP' : IsProperSimplicialSpace (anSO (nSN J S))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((singBisimp ⋙ bisimplicialDiag).map (zNerve J S)) :=
  singDiag_weq_of_levelwise (Functor.whiskerRight (zNerve J S) ptFunctor) hZ hZ' hP hP'
    fun s => isWeak_homDiag_app J S s

end EtGamma

/-! ### `Map(K, -)` -/

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **`Map(K, -)` preserves weak equivalences**, `K = ét_C(Spec ℂ)` weakly contractible. -/
theorem mapK_weq (hC : EtGamma.CoefficientProps C) (h : Nonempty (ℂ →+* Ω)) {F F' : SSet.{1}} (g : F ⟶ F')
    (hg : WeakEquivalence g) : WeakEquivalence ((ihom (EtGamma.Kt Ω C)).map g) := by
  have := hC.kan
  have : SSet.KanComplex (EtGamma.Kt Ω C) := StableAdams.EtaleHomotopyType.SimplicialZigzag.etC_kanComplex Ω (constSpec ℂ) C
  have hK := EtGamma.Kt_contractible Ω C hC h
  obtain ⟨e⟩ := nonempty_vertex_of_contractible hK
  have hc : ∀ G : SSet.{1}, WeakEquivalence (constMap (EtGamma.Kt Ω C) G) := fun G =>
    (kq_weakEquivalence_iff _).2 (constMap_isWeakEquivalence_of_contractible (F := G) e hK).1
  have hsq : constMap (EtGamma.Kt Ω C) F ≫ (ihom (EtGamma.Kt Ω C)).map g = g ≫ constMap (EtGamma.Kt Ω C) F' := by
    have := constMap_pre_map (E := EtGamma.Kt Ω C) (F := F) (𝟙 _) g
    rwa [pre_id, NatTrans.id_app, Category.id_comp] at this
  have h1 : WeakEquivalence (constMap (EtGamma.Kt Ω C) F ≫ (ihom (EtGamma.Kt Ω C)).map g) := by
    rw [hsq]; infer_instance
  exact weakEquivalence_of_precomp (constMap (EtGamma.Kt Ω C) F) _

end StableAdams.AlgebraicPermutativeCategories
