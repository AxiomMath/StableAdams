module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.FreeSpectrumLevel
import Mathlib.Algebra.Order.Algebra
import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic

@[expose] public section

/-!
# `F_0 K`: levels and generators (CGWH)
-/

universe u

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp (freeModule freeModuleFunctor freeModuleAdjunction freeModuleHomEquiv freeModuleAdjunction_unit_app freeModule_X freeModObj freeModObj_smul freeModuleFunctor_map_hom)
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk

/-- The sphere action `C^{∧p} ∧ E_q → E_{p+q}` of a symmetric spectrum on levels. -/
noncomputable def actionAt (E : TopSymSpectrum.{u}) (p q : ℕ) :
    Sph p ⊗ E.X.functor.obj (𝔪 q) ⟶ E.X.functor.obj (𝔪 (p + q)) :=
  (DayFunctor.η sphereT.{u} E.X).app (𝔪 p, 𝔪 q) ≫
    (ModObj.smul (M := sphereT.{u}) (X := E.X)).natTrans.app (𝔪 p ⊗ 𝔪 q)

lemma whiskerRight_zero {k : ℕ} (τ : 𝔪 k ⟶ 𝔪 k) : (τ ▷ 𝔪 0 : 𝔪 (k + 0) ⟶ 𝔪 (k + 0)) = τ := by
  refine FiniteBijection.hom_ext fun i => ?_
  exact FiniteBijection.toEquiv_whiskerRight_castAdd τ (𝔪 0) i

variable (m : ℕ) (K : PtCGWH.{u})

/-- The cofork `∐_σ C^{∧m} ∧ K → C^{∧m} ∧ K`, `σ ↦ σ_* ∧ 1`. -/
noncomputable def zeroCofork : Cofork (balLeft m 0 K) (balRight m 0 K) :=
  Cofork.ofπ (P := Sph m ⊗ K)
    (Sigma.desc fun σ => sphereT.{u}.functor.map σ ▷ K) (by
      refine Sigma.hom_ext _ _ fun p => ?_
      rw [balLeft, balRight, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc,
        Sigma.ι_desc, Sigma.ι_desc]
      change sphereT.{u}.functor.map ((p.1 ▷ 𝔪 0) ≫ p.2) ▷ K = _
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
          Sigma.desc (fun σ => sphereT.{u}.functor.map σ ▷ K) =
            sphereT.{u}.functor.map σ ▷ K := Sigma.ι_desc _ _
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans h.symm)
    (fun s m' hm => by
      have h := congrArg (Sigma.ι (fun _ : (𝔪 (m + 0) ⟶ 𝔪 (m + 0)) => Sph m ⊗ K) (𝟙 _) ≫ ·) hm
      have e : (Sigma.ι (fun _ : (𝔪 (m + 0) ⟶ 𝔪 (m + 0)) => Sph m ⊗ K) (𝟙 _) ≫
          Sigma.desc (fun σ => sphereT.{u}.functor.map σ ▷ K) :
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
    Sigma.desc (fun σ => sphereT.{u}.functor.map σ ▷ K) = 𝟙 _ := by
    rw [Sigma.ι_desc, CategoryTheory.Functor.map_id, id_whiskerRight]
    rfl
  refine Eq.trans ?_ (h'.trans h6)
  exact (congrArg (· ≫ (freeZeroLevelIso m K).hom) h5).symm

lemma genZero_eq : genZero m K = (freeZeroLevelIso m K).inv :=
  (Iso.comp_hom_eq_id _).1 (genZero_freeZeroLevelIso_hom m K)

instance : IsIso (genZero m K) := by
  rw [genZero_eq]
  infer_instance

/-- The inverse associator of Day functors along the Day units. -/
@[reassoc]
lemma η_assoc_inv (F G H : TopSymSeq.{u}) (x y z : FiniteBijection) :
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

lemma genZero_eq_unit (p : ℕ) : genZero p K =
    Sph p ◁ Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => K) (𝟙 _) ≫
      (DayFunctor.η sphereT.{u} (freeSeqG 0 K)).app (𝔪 p, 𝔪 0) := by
  simp only [genZero, freeLeg]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- Generic form: the free-module action along the Day units. -/
lemma freeAction_units (S G : TopSymSeq.{u}) [MonObj S] (x y z : FiniteBijection)
    {L : PtCGWH.{u}} (ι : L ⟶ G.functor.obj z) :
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

end StableAdams.SectionedFibrationClassification.TopSp
