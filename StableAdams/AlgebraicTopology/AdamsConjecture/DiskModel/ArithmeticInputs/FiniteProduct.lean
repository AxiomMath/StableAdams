module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RealizedMayModel
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.FiniteProduct
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.HigherFactorRemoval
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.HomotopyOfHomology
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SerreFibrationTransfer
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite-product reduction of the endpoint properties (simple connectivity; finite integral homology)

* `scRev`, `cubical_coord`, **`sc_tensor`**: simple connectivity of `|K ⊗ M|` from that of `|K|`, `|M|` (through the
  compact-test weak equivalence `coord : |K ⊗ M| → |K| × |M|` and the product instance);
* `isSerreFibration_fst`, `fstFiberHomeo`, **`fin_tensor`**: finite integral homology of `|K ⊗ M|` from that of `|K|`
  (simply connected) and `|M|` (path connected), by the integral Serre total-space theorem on the trivial
  fibration `|K| × |M| → |K|`;
* `uliftTensorIso`, `sc_ulift_tensor`; `SCU`, `GoodU` (universe-one endpoint properties), `scU_of_weq`,
  `goodU_of_weq`, `goodU_of_iso`, `scU_tensor`, `goodU_tensor`, `subsingleton_singPtU`, `toSingPtU`,
  `goodU_of_subsingleton`;
* **`scU_piβ`**, **`goodU_piβ`**: for `CompFamily.piβ` (every `n`, the empty product included) the
  properties hold for `B(∀ X, ∀ G)` as soon as they hold for every factor;
* **`sc_glMayU_of_factors`**, **`fin_glMayU_of_factors`**: endpoints 2 and 3 for the actual `glMayU S` from the
  single-factor bars `B(sphSet i b, GL_i)` (`fGL i b`).

Not here: the single-factor statements themselves.
-/

open CategoryTheory MonoidalCategory Opposite SSet.modelCategoryQuillen

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

universe u

/-- Simple connectivity pulls back along a cubical weak equivalence (any universe). -/
theorem scRev {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace B] (g : C(A, B)) (hg : StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence g) :
    SimplyConnectedSpace A := by
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨a₀, -⟩ := hg.1 b₀
  have hpc : PathConnectedSpace A :=
    ⟨⟨a₀⟩, fun a a' => hg.2.1 a a' (PathConnectedSpace.joined (g a) (g a'))⟩
  have h1 : Subsingleton (HomotopyGroup (Fin 1) B (g a₀)) :=
    StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected (g a₀)
  have h2 : Subsingleton (HomotopyGroup (Fin 1) A a₀) :=
    (hg.2.2 1 a₀).1.subsingleton
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun a =>
    StableAdams.ArithmeticFractureSquare.PostnikovFibers.subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined a₀ a) 1 h2

/-- The coordinate map `|K ⊗ M| → |K| × |M|` is a cubical weak equivalence. -/
theorem cubical_coord (K M : SSet.{u}) :
    StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence
      (⟨StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.coord K M, StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.continuous_coord K M⟩ :
        C(SSet.toTop.obj (K ⊗ M), SSet.toTop.obj K × SSet.toTop.obj M)) :=
  StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
    (StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.isCTHomeo_coord K M).isWeakHomotopyEquivalence

/-- **Simple connectivity of realized products.** -/
theorem sc_tensor (K M : SSet.{u}) [SimplyConnectedSpace (SSet.toTop.obj K)]
    [SimplyConnectedSpace (SSet.toTop.obj M)] : SimplyConnectedSpace (SSet.toTop.obj (K ⊗ M)) :=
  scRev _ (cubical_coord K M)

/-- The first projection of a product is a Serre fibration. -/
theorem isSerreFibration_fst (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration (ContinuousMap.fst : C(X × Y, X)) := by
  intro m g H hH
  refine ⟨⟨fun p => (H p, (g p.1).2), H.continuous.prodMk (continuous_snd.comp (g.continuous.comp continuous_fst))⟩,
    fun x => Prod.ext (hH x) rfl, ?_⟩
  ext p; rfl

/-- The fibre of `X × Y → X` over `x` is `Y`. -/
def fstFiberHomeo {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) :
    ((ContinuousMap.fst : C(X × Y, X)) ⁻¹' {x}) ≃ₜ Y where
  toFun z := z.1.2
  invFun y := ⟨(x, y), rfl⟩
  left_inv z := Subtype.ext (Prod.ext z.2.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- **Finite integral homology of realized products** over a simply connected first factor. -/
theorem fin_tensor (K M : SSet.{u}) [SimplyConnectedSpace (SSet.toTop.obj K)]
    [PathConnectedSpace (SSet.toTop.obj M)]
    (hK : ∀ i, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) i))
    (hM : ∀ i, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj M)) i))
    (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj (K ⊗ M))) k) := by
  let p : TopCat.of (SSet.toTop.obj K × SSet.toTop.obj M) ⟶ TopCat.of (SSet.toTop.obj K) :=
    TopCat.ofHom ContinuousMap.fst
  have : HomotopicalAlgebra.Fibration (TopCat.toSSet.map p) :=
    StableAdams.ArithmeticFractureSquare.SerreSingularTransport.isKanFibration_toSSet_map p (isSerreFibration_fst _ _)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty (SSet.toTop.obj K))
  have hF : ∀ i, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ)
      (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) i) := fun i => by
    have hMi := hM i
    rw [Module.Finite.iff_addGroup_fg] at hMi ⊢
    exact (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_kanW (ULift.{u} ℤ)
      (TopCat.ofHom (fstFiberHomeo (Y := SSet.toTop.obj M) b₀ : C(_, _)))
      (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph _) i).2 hMi
  have hE := StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.integral_serre_total p b₀ hK hF k
  rw [Module.Finite.iff_addGroup_fg] at hE ⊢
  exact (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_kanW (ULift.{u} ℤ)
    (TopCat.ofHom (⟨StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.coord K M, StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.continuous_coord K M⟩ :
      C(SSet.toTop.obj (K ⊗ M), SSet.toTop.obj K × SSet.toTop.obj M)))
    (StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.isCTHomeo_coord K M).isWeakHomotopyEquivalence k).2 hE

/-- `ulift` commutes with binary products of simplicial sets. -/
def uliftTensorIso (A B : SSet.{0}) :
    SSet.uliftFunctor.{1, 0}.obj (A ⊗ B) ≅ SSet.uliftFunctor.{1, 0}.obj A ⊗ SSet.uliftFunctor.{1, 0}.obj B :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun z => (ULift.up z.down.1, ULift.up z.down.2)
      invFun := fun z => ULift.up (z.1.down, z.2.down)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ => rfl)

theorem sc_ulift_tensor (A B : SSet.{0}) [SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj A))]
    [SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj B))] :
    SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (A ⊗ B))) := by
  have := sc_tensor (SSet.uliftFunctor.{1, 0}.obj A) (SSet.uliftFunctor.{1, 0}.obj B)
  exact scRev (SSet.toTop.map (uliftTensorIso A B).hom).hom
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
      (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph (TopCat.homeoOfIso (SSet.toTop.mapIso (uliftTensorIso A B)))))

/-- The endpoint properties of a simplicial set (after `ulift`): simple connectivity and finite integral homology
of the universe-one realization. -/
def GoodU (A : SSet.{0}) : Prop :=
  SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj A)) ∧
    ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj A))) k)

/-- Transfer of the endpoint properties along a weak equivalence of universe-one simplicial sets. -/
theorem goodU_of_weq {A B : SSet.{0}} (f : SSet.uliftFunctor.{1, 0}.obj A ⟶ SSet.uliftFunctor.{1, 0}.obj B)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) (hB : GoodU B) : GoodU A := by
  obtain ⟨hsc, hfin⟩ := hB
  refine ⟨scRev (SSet.toTop.map f).hom
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence hf), fun k => ?_⟩
  have h := hfin k
  rw [Module.Finite.iff_addGroup_fg] at h ⊢
  exact (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_kanW (ULift.{1} ℤ) (SSet.toTop.map f) hf k).2 h

theorem goodU_of_iso {A B : SSet.{0}} (e : A ≅ B) (hB : GoodU B) : GoodU A :=
  goodU_of_weq (SSet.uliftFunctor.{1, 0}.map e.hom) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _) hB

/-- **The endpoint properties are closed under binary products.** -/
theorem goodU_tensor {A B : SSet.{0}} (hA : GoodU A) (hB : GoodU B) : GoodU (A ⊗ B) := by
  obtain ⟨hscA, hfA⟩ := hA
  obtain ⟨hscB, hfB⟩ := hB
  refine ⟨sc_ulift_tensor A B, fun k => ?_⟩
  have h := fin_tensor (SSet.uliftFunctor.{1, 0}.obj A) (SSet.uliftFunctor.{1, 0}.obj B) hfA hfB k
  rw [Module.Finite.iff_addGroup_fg] at h ⊢
  exact (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_kanW (ULift.{1} ℤ)
    (SSet.toTop.map (uliftTensorIso A B).hom)
    (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph (TopCat.homeoOfIso (SSet.toTop.mapIso (uliftTensorIso A B))))
    k).2 h

instance subsingleton_singPtU (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit.{2})).obj k) :=
  ⟨fun _ _ => (TopCat.toSSetObjEquiv (TopCat.of PUnit.{2}) k).injective
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- The constant map to `Sing *` in universe one. -/
def toSingPtU (Y : SSet.{1}) : Y ⟶ TopCat.toSSet.obj (TopCat.of PUnit.{2}) where
  app k := TypeCat.ofHom fun _ => (TopCat.toSSetObjEquiv _ k).symm (ContinuousMap.const _ PUnit.unit)
  naturality _ _ _ := by ext; exact Subsingleton.elim _ _

/-- **The endpoint properties for simplicial sets with subsingleton nonempty levels** (e.g. the empty product). -/
theorem goodU_of_subsingleton (A : SSet.{0}) (h : ∀ k, Subsingleton (A.obj k)) (hn : ∀ k, Nonempty (A.obj k)) :
    GoodU A := by
  have hiso : IsIso (toSingPtU (SSet.uliftFunctor.{1, 0}.obj A)) := by
    have : ∀ k, IsIso ((toSingPtU (SSet.uliftFunctor.{1, 0}.obj A)).app k) := fun k => by
      rw [isIso_iff_bijective]
      have := h k
      obtain ⟨a⟩ := hn k
      refine ⟨fun x y _ => ?_, fun _ => ⟨ULift.up a, Subsingleton.elim _ _⟩⟩
      exact ULift.ext (Subsingleton.elim _ _)
    exact NatIso.isIso_of_isIso_app _
  let g : C(SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj A), PUnit.{2}) :=
    (sSetTopAdj.counit.app (TopCat.of PUnit.{2})).hom.comp (SSet.toTop.map (toSingPtU _)).hom
  have hg : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence g :=
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit _).comp
      (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph (TopCat.homeoOfIso (SSet.toTop.mapIso (@asIso _ _ _ _ (toSingPtU (SSet.uliftFunctor.{1, 0}.obj A)) hiso))))
  refine ⟨scRev g (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence hg),
    fun k => ?_⟩
  rw [Module.Finite.iff_addGroup_fg]
  exact (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_kanW (ULift.{1} ℤ)
    (TopCat.ofHom g : TopCat.of (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj A)) ⟶ TopCat.of PUnit.{2}) hg k).2
    (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_contractible (ULift.{1} ℤ)
      StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fact_fg_uliftInt.out (TopCat.of PUnit.{2}) k)

open StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification in
/-- **Finite products of action bars** (`CompFamily.piβ`, every `n` including `0`): the endpoint
properties hold for `B(∀ X, ∀ G)` as soon as they hold for every factor `B(X t, G t)`. -/
theorem goodU_piβ : ∀ {n : ℕ} (F : CompFamily n), (∀ t, GoodU (F.β t).actionCat.singNerve) →
    GoodU F.piβ.actionCat.singNerve
  | 0, F, _ => by
    refine goodU_of_subsingleton _ (fun k => ?_) (fun k => ?_)
    · induction k using Opposite.rec with | op k =>
      induction k using SimplexCategory.rec with | _ p =>
      have : Subsingleton (F.piβ.actionCat.internalNerve.obj (Opposite.op (SimplexCategory.mk p))) :=
        ⟨fun a b => (F.piβ.levelHomeomorph p).injective
          (@Subsingleton.elim _ (inferInstanceAs (Subsingleton ((∀ t : Fin 0, F.X t) × (Fin p → ∀ t : Fin 0, F.G t))))
            _ _)⟩
      exact ⟨fun a b => (TopCat.toSSetObjEquiv _ _).injective
        (ContinuousMap.ext fun _ => @Subsingleton.elim _ this _ _)⟩
    · induction k using Opposite.rec with | op k =>
      induction k using SimplexCategory.rec with | _ p =>
      exact ⟨(TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ ((F.piβ.levelHomeomorph p).symm
        (show KSpace _ from (fun t => Fin.elim0 t, fun _ t => Fin.elim0 t))))⟩
  | n + 1, F, h => by
    have := isIso_splitβ F
    exact goodU_of_iso (asIso (actMap F.piβ (prodAction (F.β 0) F.tail.piβ (F.hβ 0) (continuous_piAction _ _))
        (piSplitHomeo F.X) (piSplitHomeo F.X).continuous (piSplitMulEquiv F.G).toMonoidHom
        (piSplitHomeo F.G).continuous (fun _ _ => rfl)) ≪≫
        prodActIso (F.β 0) F.tail.piβ (F.hβ 0) (continuous_piAction _ _))
      (goodU_tensor (h 0) (goodU_piβ F.tail fun t => h t.succ))

/-- The simple-connectivity endpoint property alone. -/
def SCU (A : SSet.{0}) : Prop := SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj A))

theorem scU_of_weq {A B : SSet.{0}} (f : SSet.uliftFunctor.{1, 0}.obj A ⟶ SSet.uliftFunctor.{1, 0}.obj B)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) (hB : SCU B) : SCU A :=
  @scRev _ _ _ _ hB (SSet.toTop.map f).hom
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence hf)

theorem scU_tensor {A B : SSet.{0}} (hA : SCU A) (hB : SCU B) : SCU (A ⊗ B) :=
  @sc_ulift_tensor A B hA hB

open StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification in
/-- **Finite products of action bars, simple connectivity.** -/
theorem scU_piβ : ∀ {n : ℕ} (F : CompFamily n), (∀ t, SCU (F.β t).actionCat.singNerve) →
    SCU F.piβ.actionCat.singNerve
  | 0, F, _ => (goodU_piβ F fun t => Fin.elim0 t).1
  | n + 1, F, h => by
    have := isIso_splitβ F
    have e := asIso (actMap F.piβ (prodAction (F.β 0) F.tail.piβ (F.hβ 0) (continuous_piAction _ _))
        (piSplitHomeo F.X) (piSplitHomeo F.X).continuous (piSplitMulEquiv F.G).toMonoidHom
        (piSplitHomeo F.G).continuous (fun _ _ => rfl)) ≪≫
        prodActIso (F.β 0) F.tail.piβ (F.hβ 0) (continuous_piAction _ _)
    exact scU_of_weq (SSet.uliftFunctor.{1, 0}.map e.hom) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)
      (scU_tensor (h 0) (scU_piβ F.tail fun t => h t.succ))

section Endpoints
open StableAdams.ConnectiveComplexKTheory.GammaBar

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

set_option maxHeartbeats 4000000 in
/-- **Endpoint 2 from the single-factor bars** `B(sphSet i b, GL_i)` (`fGL i b`), every `n`, `I`, `S`. -/
theorem sc_glMayU_of_factors
    (hfac : ∀ t : Fin n, SCU (StableAdams.ConnectiveComplexKTheory.fGL (Iv I t) (decide (t ∈ Sv S))).actionCat.singNerve) :
    SimplyConnectedSpace (SSet.toTop.obj (StableAdams.ArithmeticFractureSquare.ModP.Et.glMayU (I := I) S)) :=
  @sc_glMayU_of_pi n I S (scU_piβ (StableAdams.ConnectiveComplexKTheory.rigidFam n (Iv I) (Sv S)) hfac)

set_option maxHeartbeats 4000000 in
/-- **Endpoint 3 from the single-factor bars** (simple connectivity and finite integral homology of each). -/
theorem fin_glMayU_of_factors
    (hfac : ∀ t : Fin n, GoodU (StableAdams.ConnectiveComplexKTheory.fGL (Iv I t) (decide (t ∈ Sv S))).actionCat.singNerve)
    (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj (StableAdams.ArithmeticFractureSquare.ModP.Et.glMayU (I := I) S))) k) :=
  (fin_glMayU_iff_pi I S k).2 ((goodU_piβ (StableAdams.ConnectiveComplexKTheory.rigidFam n (Iv I) (Sv S)) hfac).2 k)

end Endpoints

end StableAdams.ArithmeticFractureSquare.DiskSphere
