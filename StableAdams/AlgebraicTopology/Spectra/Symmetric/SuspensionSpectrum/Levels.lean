module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.Forget
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all Mathlib.CategoryTheory.Iso
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Basic

@[expose] public section

/-!
# `F_0 K` and the sequential suspension spectrum
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk

lemma whiskerRight_zero {k : ℕ} (τ : 𝔪 k ⟶ 𝔪 k) : (τ ▷ 𝔪 0 : 𝔪 (k + 0) ⟶ 𝔪 (k + 0)) = τ := by
  refine FiniteBijection.hom_ext fun i => ?_
  exact FiniteBijection.toEquiv_whiskerRight_castAdd τ (𝔪 0) i

variable (m : ℕ) (K : PointedSSet.{0})

/-- The cofork `∐_σ C^{∧m} ∧ K → C^{∧m} ∧ K`, `σ ↦ σ_* ∧ 1`. -/
noncomputable def zeroCofork : Cofork (balLeft m 0 K) (balRight m 0 K) :=
  Cofork.ofπ (P := Sph m ⊗ K)
    (Sigma.desc fun σ => SymmetricSequence.sphere.functor.map σ ▷ K) (by
      refine Sigma.hom_ext _ _ fun p => ?_
      rw [balLeft, balRight, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc,
        Sigma.ι_desc, Sigma.ι_desc]
      change SymmetricSequence.sphere.functor.map ((p.1 ▷ 𝔪 0) ≫ p.2) ▷ K = _
      rw [whiskerRight_zero, CategoryTheory.Functor.map_comp, comp_whiskerRight])

/-- For `n = 0` the balancing is by the full symmetric group: the quotient is `C^{∧m} ∧ K`. -/
noncomputable def zeroCoforkIsColimit : IsColimit (zeroCofork m K) :=
  Cofork.IsColimit.mk _
    (fun s => Sigma.ι (fun _ : (𝔪 (m + 0) ⟶ 𝔪 (m + 0)) => Sph m ⊗ K) (𝟙 _) ≫ s.π)
    (fun s => by
      refine Sigma.hom_ext _ _ fun σ => ?_
      have h := coforkFamily_balanced s σ (𝟙 _)
      rw [whiskerRight_zero] at h
      erw [Category.comp_id] at h
      have e : Sigma.ι (fun _ : (𝔪 (m + 0) ⟶ 𝔪 (m + 0)) => Sph m ⊗ K) σ ≫
          Sigma.desc (fun σ => SymmetricSequence.sphere.functor.map σ ▷ K) =
            SymmetricSequence.sphere.functor.map σ ▷ K := Sigma.ι_desc _ _
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans h.symm)
    (fun s m' hm => by
      have h := congrArg (Sigma.ι (fun _ : (𝔪 (m + 0) ⟶ 𝔪 (m + 0)) => Sph m ⊗ K) (𝟙 _) ≫ ·) hm
      have e : (Sigma.ι (fun _ : (𝔪 (m + 0) ⟶ 𝔪 (m + 0)) => Sph m ⊗ K) (𝟙 _) ≫
          Sigma.desc (fun σ => SymmetricSequence.sphere.functor.map σ ▷ K) :
            Sph m ⊗ K ⟶ Sph m ⊗ K) = 𝟙 _ := by
        rw [Sigma.ι_desc, CategoryTheory.Functor.map_id, id_whiskerRight]
        rfl
      exact (Category.id_comp m').symm.trans ((congrArg (· ≫ m') e.symm).trans
        ((Category.assoc _ _ _).trans h)))

/-- `(F_0 K)_m ≅ C^{∧m} ∧ K`. -/
noncomputable def freeZeroLevelIso :
    ((freeSpectrum 0).obj K).X.functor.obj (𝔪 m) ≅ Sph m ⊗ K :=
  (freeCoforkIsColimit m 0 K).coconePointUniqueUpToIso (zeroCoforkIsColimit m K)

/-- The generator `g_m : C^{∧m} ∧ K → (F_0 K)_m`. -/
noncomputable abbrev genZero : Sph m ⊗ K ⟶ ((freeSpectrum 0).obj K).X.functor.obj (𝔪 m) :=
  freeLeg m 0 K (𝟙 _)

lemma genZero_freeZeroLevelIso_hom : genZero m K ≫ (freeZeroLevelIso m K).hom = 𝟙 _ := by
  have h := (freeCoforkIsColimit m 0 K).comp_coconePointUniqueUpToIso_hom
    (zeroCoforkIsColimit m K) WalkingParallelPair.one
  have h' := congrArg (Sigma.ι (fun _ : (𝔪 (m + 0) ⟶ 𝔪 (m + 0)) => Sph m ⊗ K) (𝟙 _) ≫ ·) h
  have h5 : Sigma.ι (fun _ : (𝔪 (m + 0) ⟶ 𝔪 (m + 0)) => Sph m ⊗ K) (𝟙 _) ≫
    Sigma.desc (freeLeg m 0 K) = freeLeg m 0 K (𝟙 _) := Sigma.ι_desc _ _
  have h6 : Sigma.ι (fun _ : (𝔪 (m + 0) ⟶ 𝔪 (m + 0)) => Sph m ⊗ K) (𝟙 _) ≫
    Sigma.desc (fun σ => SymmetricSequence.sphere.functor.map σ ▷ K) = 𝟙 _ := by
    rw [Sigma.ι_desc, CategoryTheory.Functor.map_id, id_whiskerRight]
    rfl
  refine Eq.trans ?_ (h'.trans h6)
  exact (congrArg (· ≫ (freeZeroLevelIso m K).hom) h5).symm

lemma genZero_eq : genZero m K = (freeZeroLevelIso m K).inv :=
  (Iso.comp_hom_eq_id _).1 (genZero_freeZeroLevelIso_hom m K)

instance : IsIso (genZero m K) := by
  rw [genZero_eq]
  infer_instance

open scoped ExternalProduct in
private lemma η_assoc_inv_gen {C V : Type*} [Category C] [Category V]
    [MonoidalCategory C] [MonoidalCategory V]
    [∀ (F G : C ⥤ V), (tensor C).HasPointwiseLeftKanExtension (F ⊠ G)]
    [(Functor.fromPUnit.{0} <| 𝟙_ C).HasPointwiseLeftKanExtension
      (Functor.fromPUnit.{0} <| 𝟙_ V)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorRight v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((𝟭 C).prod <| Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((tensor C).prod (𝟭 C)) d) (tensorRight v)]
    (F G H : C ⊛⥤ V) (x y z : C) :
    F.functor.obj x ◁ (DayFunctor.η G H).app (y, z) ≫ (DayFunctor.η F (G ⊗ H)).app (x, y ⊗ z) ≫
        (α_ F G H).inv.natTrans.app (x ⊗ (y ⊗ z)) =
      (α_ _ _ _).inv ≫ (DayFunctor.η F G).app (x, y) ▷ H.functor.obj z ≫
        (DayFunctor.η (F ⊗ G) H).app (x ⊗ y, z) ≫
          ((F ⊗ G) ⊗ H).functor.map (α_ x y z).hom := by
  have h := DayFunctor.η_app_whiskerRight_comp_η_app_comp_associator_hom_natTrans_app F G H x y z
  rw [← cancel_epi (α_ (F.functor.obj x) (G.functor.obj y) (H.functor.obj z)).hom,
    Iso.hom_inv_id_assoc]
  have key : (α_ (F.functor.obj x) (G.functor.obj y) (H.functor.obj z)).hom ≫
      F.functor.obj x ◁ (DayFunctor.η G H).app (y, z) ≫ (DayFunctor.η F (G ⊗ H)).app (x, y ⊗ z) ≫
        (F ⊗ G ⊗ H).functor.map (α_ x y z).inv ≫ (F ⊗ G ⊗ H).functor.map (α_ x y z).hom ≫
          (α_ F G H).inv.natTrans.app (x ⊗ (y ⊗ z)) =
      (α_ (F.functor.obj x) (G.functor.obj y) (H.functor.obj z)).hom ≫
      F.functor.obj x ◁ (DayFunctor.η G H).app (y, z) ≫ (DayFunctor.η F (G ⊗ H)).app (x, y ⊗ z) ≫
          (α_ F G H).inv.natTrans.app (x ⊗ (y ⊗ z)) := by
    rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← key]
  rw [(α_ F G H).inv.natTrans.naturality (α_ x y z).hom]
  have h2 := congrArg (· ≫ (α_ F G H).inv.natTrans.app ((x ⊗ y) ⊗ z) ≫
    ((F ⊗ G) ⊗ H).functor.map (α_ x y z).hom) h
  simp only [Category.assoc] at h2
  refine h2.symm.trans ?_
  have e : (α_ F G H).hom.natTrans.app ((x ⊗ y) ⊗ z) ≫
      (α_ F G H).inv.natTrans.app ((x ⊗ y) ⊗ z) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← DayFunctor.comp_natTrans, Iso.hom_inv_id]
    rfl
  rw [reassoc_of% e]

/-- The inverse associator of Day functors along the Day units. -/
@[reassoc]
lemma η_assoc_inv (F G H : SymmetricSequence.{0}) (x y z : FiniteBijection) :
    F.functor.obj x ◁ (DayFunctor.η G H).app (y, z) ≫ (DayFunctor.η F (G ⊗ H)).app (x, y ⊗ z) ≫
        (α_ F G H).inv.natTrans.app (x ⊗ (y ⊗ z)) =
      (α_ _ _ _).inv ≫ (DayFunctor.η F G).app (x, y) ▷ H.functor.obj z ≫
        (DayFunctor.η (F ⊗ G) H).app (x ⊗ y, z) ≫
          ((F ⊗ G) ⊗ H).functor.map (α_ x y z).hom :=
  η_assoc_inv_gen F G H x y z

lemma genZero_eq_unit (p : ℕ) : genZero p K =
    Sph p ◁ Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => K) (𝟙 _) ≫
      (DayFunctor.η SymmetricSequence.sphere (freeSeqG 0 K)).app (𝔪 p, 𝔪 0) := by
  simp only [genZero, freeLeg]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma assoc_one_n_zero (n : ℕ) : (α_ (𝔪 1) (𝔪 n) (𝔪 0)).hom = 𝟙 _ := by
  refine FiniteBijection.hom_ext fun i => ?_
  rfl

/-- Generic form: the free-module action along the Day units. -/
lemma freeAction_units (S G : SymmetricSequence.{0}) [MonObj S] (x y z : FiniteBijection)
    {L : PointedSSet.{0}} (ι : L ⟶ G.functor.obj z) :
    S.functor.obj x ◁ (S.functor.obj y ◁ ι ≫ (DayFunctor.η S G).app (y, z)) ≫
        (DayFunctor.η S (S ⊗ G)).app (x, y ⊗ z) ≫ (α_ S S G).inv.natTrans.app (x ⊗ (y ⊗ z)) ≫
          ((MonObj.mul : S ⊗ S ⟶ S) ▷ G).natTrans.app (x ⊗ (y ⊗ z)) =
      (α_ _ _ _).inv ≫
        ((DayFunctor.η S S).app (x, y) ≫ (MonObj.mul : S ⊗ S ⟶ S).natTrans.app (x ⊗ y)) ▷ L ≫
          S.functor.obj (x ⊗ y) ◁ ι ≫ (DayFunctor.η S G).app (x ⊗ y, z) ≫
            (S ⊗ G).functor.map (α_ x y z).hom := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, η_assoc_inv_assoc]
  have hn := ((MonObj.mul : S ⊗ S ⟶ S) ▷ G).natTrans.naturality (α_ x y z).hom
  rw [hn, DayFunctor.η_app_comp_whiskerRight_natTrans_app_assoc,
    ← comp_whiskerRight_assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc]

/-- On generators, the action of the first sphere coordinate on `F_0 K` is concatenation. -/
lemma genZero_action (n : ℕ) :
    Sph 1 ◁ genZero n K ≫ actionAt ((freeSpectrum 0).obj K) 1 n =
      (α_ (Sph 1) (Sph n) K).inv ≫
        (Functor.LaxMonoidal.μ (PointedSSet.smashPowFunctor PointedSSet.circle) (𝔪 1) (𝔪 n) ▷ K) ≫
          genZero (1 + n) K := by
  rw [genZero_eq_unit, genZero_eq_unit]
  have h := freeAction_units SymmetricSequence.sphere (freeSeqG 0 K) (𝔪 1) (𝔪 n) (𝔪 0)
    (Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => K) (𝟙 _))
  rw [sphere_mul_restrict, assoc_one_n_zero] at h
  refine h.trans ?_
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

instance seqStructure_freeZero_isIso (n : ℕ) :
    IsIso (seqStructure ((freeSpectrum 0).obj K) n) := by
  have h : actionAt ((freeSpectrum 0).obj K) 1 n = inv (Sph 1 ◁ genZero n K) ≫
      (α_ (Sph 1) (Sph n) K).inv ≫
        (Functor.LaxMonoidal.μ (PointedSSet.smashPowFunctor PointedSSet.circle) (𝔪 1) (𝔪 n) ▷ K) ≫
          genZero (1 + n) K := by
    rw [← genZero_action, IsIso.inv_hom_id_assoc]
  rw [seqStructure, h]
  infer_instance

/-- The retained smash of two isomorphisms. -/
noncomputable def smashMapIso {X X' Y Y' : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0}} (e₁ : X ≅ X') (e₂ : Y ≅ Y') :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.smash X Y ≅ StableAdams.GammaSpaceHomotopyTheory.PtSSet.smash X' Y' where
  hom := StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashMap e₁.hom e₂.hom
  inv := StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashMap e₁.inv e₂.inv
  hom_inv_id := NatTrans.ext (funext fun d => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun x y => by
    change StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk ((e₁.inv.app d).toFun ((e₁.hom.app d).toFun x))
      ((e₂.inv.app d).toFun ((e₂.hom.app d).toFun y)) = StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk x y
    have hx := congrArg (fun f => (f.app d).toFun x) e₁.hom_inv_id
    have hy := congrArg (fun f => (f.app d).toFun y) e₂.hom_inv_id
    exact congrArg₂ StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk hx hy)
  inv_hom_id := NatTrans.ext (funext fun d => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun x y => by
    change StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk ((e₁.hom.app d).toFun ((e₁.inv.app d).toFun x))
      ((e₂.hom.app d).toFun ((e₂.inv.app d).toFun y)) = StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk x y
    have hx := congrArg (fun f => (f.app d).toFun x) e₁.inv_hom_id
    have hy := congrArg (fun f => (f.app d).toFun y) e₂.inv_hom_id
    exact congrArg₂ StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk hx hy)

lemma ptCircleToSph1_eq : ptCircleToSph1 = (ptCircleIso ≪≫
    PointedSSet.toSimplicialPointed.mapIso (smashPowOneIso PointedSSet.circle)).hom := rfl

@[no_expose] instance forgetσ_freeZero_isIso (n : ℕ) : IsIso (forgetσ ((freeSpectrum 0).obj K) n) := by
  have h1 : StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashMap ptCircleToSph1
      (𝟙 (PointedSSet.toSimplicialPointed.obj
        (((freeSpectrum 0).obj K).X.functor.obj (𝔪 n)))) =
      (smashMapIso (ptCircleIso ≪≫
        PointedSSet.toSimplicialPointed.mapIso (smashPowOneIso PointedSSet.circle))
        (Iso.refl _)).hom := rfl
  have h2 : smashCmp (Sph 1) (((freeSpectrum 0).obj K).X.functor.obj (𝔪 n)) =
      (smashCmpIso _ _).hom := rfl
  rw [forgetσ, h1, h2]
  infer_instance

/-- Levels of the retained sequential suspension spectrum: `A, C ∧ A, C ∧ (C ∧ A), …`. -/
def suspLevel (A : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0}) : ℕ → StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0} :=
  fun n => Nat.rec A (fun _ X => StableAdams.GammaSpaceHomotopyTheory.PtSSet.smash StableAdams.GammaSpaceHomotopyTheory.ptCircle X) n

/-- The retained sequential suspension spectrum `Σ^∞ A`, with identity structure maps. -/
def seqSuspension (A : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0}) : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0} where
  E := suspLevel A
  σ _ := 𝟙 _

/-- Level zero: `(F_0 K)_0 ≅ C^{∧0} ∧ K ≅ S⁰ ∧ K ≅ K`. -/
noncomputable def freeZeroLevelZeroIso :
    ((freeSpectrum 0).obj K).X.functor.obj (𝔪 0) ≅ K :=
  freeZeroLevelIso 0 K ≪≫ whiskerRightIso (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0)).symm K ≪≫
    λ_ K

end StableAdams.SectionedFibrationClassification.SymSp
