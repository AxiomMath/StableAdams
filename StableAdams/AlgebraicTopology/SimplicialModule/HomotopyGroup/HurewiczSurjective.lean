module

public import StableAdams.AlgebraicTopology.Completion.StableRange.Basic
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ReedyFibrancy
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.PathModule
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Surjectivity on homology from Moore homology, and the map `jW`

* `epi_homologyMap_of_epi_moore_V` (any commutative ring): for `f : X ⟶ Y` with a vertex of `Y`
  and `k ≥ 1`, if `V f : V X ⟶ V Y` is onto on Moore homology `H_k`, then `f` is onto on
  `H_k(−; R)` (`R[Y] = V Y ⊕ R[y₀]`, the second summand factoring through `Δ[0]`);
* `jW W w₀ : W ⟶ U (KMod W)`, `w ↦ [w] - [w₀]` (`R = ULift ℚ`); with `V W ≅ KMod W` (`kvIso`),
  for a linear `ψ : KMod W ⟶ N` the composite `V(jW ≫ U ψ) ≫ eps N` is `kvIso ≫ ψ`
  (`eps_Vmap_jW`).
-/

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### From Moore homology of `V f` to the homology of `f` -/

section Transfer

variable (R : Type u) [CommRing R]

lemma mapDomain_const_eq {S T : Type u} (t : T) (a : S →₀ R) :
    mapDomain (fun _ => t) a = single t (Affine.aug R a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [Affine.aug]
  | add a b ha hb => rw [mapDomain_add, ha, hb, Affine.aug_add, single_add]
  | single s c => rw [mapDomain_single, Affine.aug_single]

lemma rmap_imap_add (Y : SSet.{u}) (y₀ : Y _⦋0⦌) :
    rmap R Y y₀ ≫ imap R Y + Fmap R (SSet.const y₀ : Y ⟶ Y) = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
  change ((rlin R (pt Y y₀ n) a : Y.obj n →₀ R)) + mapDomain (fun _ => pt Y y₀ n) a = a
  erw [rlin_apply_val, mapDomain_const_eq]
  rw [smul_single_one]
  exact sub_add_cancel (G := Y.obj n →₀ R) _ _

lemma isZero_homology_alt_pt (k : ℕ) (hk : 1 ≤ k) :
    IsZero (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (F R (Δ[0] : SSet.{u}))).homology k) :=
  ((Δ[0] : SSet.{u}).isZero_homology_of_hasDimensionLT (ModuleCat.of R R) k 1 hk).of_iso
    ((HomologicalComplex.homologyFunctor _ _ k).mapIso (chainIso R _))

lemma homologyMap_alt_const_eq_zero (Y : SSet.{u}) (y₀ : Y _⦋0⦌) (k : ℕ) (hk : 1 ≤ k) :
    HomologicalComplex.homologyMap ((alternatingFaceMapComplex (ModuleCat.{u} R)).map
      (Fmap R (SSet.const y₀ : Y ⟶ Y))) k = 0 := by
  have : (SSet.const y₀ : Y ⟶ Y) =
      stdSimplex.isTerminalObj₀.from Y ≫ (SSet.yonedaEquiv.symm y₀ : Δ[0] ⟶ Y) := by
    ext n z
    change Y.map (n.unop.const _ 0).op y₀ =
      (SSet.yonedaEquiv.symm y₀).app n ((stdSimplex.isTerminalObj₀.from Y).app n z)
    rw [SSet.yonedaEquiv_symm_app, SimplexCategory.eq_const_to_zero (stdSimplex.objEquiv _)]
  rw [this, Fmap, Functor.whiskerRight_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp,
    (isZero_homology_alt_pt R k hk).eq_of_tgt
      (HomologicalComplex.homologyMap _ k) 0, Limits.zero_comp]

lemma imap_natural {X Y : SSet.{u}} (f : X ⟶ Y) : imap R X ≫ Fmap R f = Vmap R f ≫ imap R Y := rfl

theorem epi_alt_F_of_epi_alt_V {X Y : SSet.{u}} (f : X ⟶ Y) (y₀ : Y _⦋0⦌) (k : ℕ) (hk : 1 ≤ k)
    (h : Epi (HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (Vmap R f)) k)) :
    Epi (HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (Fmap R f)) k) := by
  let A := alternatingFaceMapComplex (ModuleCat.{u} R)
  have hid : HomologicalComplex.homologyMap (A.map (rmap R Y y₀)) k ≫
      HomologicalComplex.homologyMap (A.map (imap R Y)) k = 𝟙 _ := by
    have := congrArg (fun φ => HomologicalComplex.homologyMap (A.map φ) k) (rmap_imap_add R Y y₀)
    simp only [Functor.map_add, Functor.map_comp, HomologicalComplex.homologyMap_add,
      HomologicalComplex.homologyMap_comp, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id] at this
    rw [homologyMap_alt_const_eq_zero R Y y₀ k hk, add_zero] at this
    exact this
  rw [ModuleCat.epi_iff_surjective] at h ⊢
  intro x
  obtain ⟨z, hz⟩ := h ((HomologicalComplex.homologyMap (A.map (rmap R Y y₀)) k).hom x)
  refine ⟨(HomologicalComplex.homologyMap (A.map (imap R X)) k).hom z, ?_⟩
  have hnat := congrArg (fun φ : A.obj (V R X) ⟶ A.obj (F R Y) =>
    (HomologicalComplex.homologyMap φ k).hom z) (congrArg A.map (imap_natural R f))
  simp only [Functor.map_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply] at hnat
  rw [hnat, hz]
  have := congrArg (fun φ => φ.hom x) hid
  simpa using this

theorem epi_homologyMap_of_epi_alt_F {X Y : SSet.{u}} (f : X ⟶ Y) (k : ℕ)
    (h : Epi (HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (Fmap R f)) k)) :
    Epi (SSet.homologyMap f (ModuleCat.of R R) k) := by
  have e : SSet.chainComplexMap f (ModuleCat.of R R) =
      (chainIso R X).inv ≫ (alternatingFaceMapComplex (ModuleCat.{u} R)).map (Fmap R f) ≫
        (chainIso R Y).hom := by
    rw [Iso.eq_inv_comp]
    exact chainIso_comm R f
  change Epi (HomologicalComplex.homologyMap (SSet.chainComplexMap f (ModuleCat.of R R)) k)
  rw [e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  infer_instance

theorem epi_homologyMap_of_epi_moore_V {X Y : SSet.{u}} (f : X ⟶ Y) (y₀ : Y _⦋0⦌) (k : ℕ)
    (hk : 1 ≤ k) (h : Epi (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map (Vmap R f)) k)) :
    Epi (SSet.homologyMap f (ModuleCat.of R R) k) := by
  have : IsIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R X)) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := V R X)).quasiIso_hom.quasiIsoAt k)
  have : IsIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R Y)) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := V R Y)).quasiIso_hom.quasiIsoAt k)
  have hN := homologyMap_transfer ((normalizedMooreComplex (ModuleCat.{u} R)).map (Vmap R f))
    ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (Vmap R f))
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R X))
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R Y))
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).naturality (Vmap R f)) k
  exact epi_homologyMap_of_epi_alt_F R f k (epi_alt_F_of_epi_alt_V R f y₀ k hk (hN.2.1 h))

end Transfer

/-! ### The map `jW` into the augmentation ideal -/

section Hurewicz

open StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.BKRational SSet.modelCategoryQuillen

lemma aug_sub' {S : Type u} (a b : S →₀ Qu.{u}) :
    Affine.aug Qu.{u} (a - b) = Affine.aug Qu.{u} a - Affine.aug Qu.{u} b :=
  map_sub (StableAdams.ArithmeticFractureSquare.ReducedFree.augL (R := Qu.{u}) S) a b

lemma mem_K_iff {S : Type u} (a : S →₀ Qu.{u}) :
    a ∈ StableAdams.ArithmeticFractureSquare.ReducedFree.K (R := Qu.{u}) S ↔ Affine.aug Qu.{u} a = 0 := Iff.rfl

/-- `jW : W ⟶ U (KMod W)`, `w ↦ [w] - [w₀]`. -/
def jW (W : SSet.{u}) (w₀ : W _⦋0⦌) : W ⟶ UM (KMod Qu.{u} W) where
  app n := TypeCat.ofHom fun w => ⟨single w 1 - single (pt W w₀ n) 1, by
    rw [mem_K_iff, aug_sub', Affine.aug_single, Affine.aug_single, sub_self]⟩
  naturality m n θ := by
    ext w
    apply Subtype.ext
    exact (show (single (W.map θ w) 1 - single (pt W w₀ n) 1 : W.obj n →₀ Qu.{u}) =
      mapDomain (W.map θ) (single w 1 - single (pt W w₀ m) 1) by
        rw [mapDomain_sub, mapDomain_single, mapDomain_single, pt_map])

lemma jW_app_val (W : SSet.{u}) (w₀ : W _⦋0⦌) {n : SimplexCategoryᵒᵖ} (w : W.obj n) :
    ((jW W w₀).app n w).1 = single w 1 - single (pt W w₀ n) 1 := rfl

/-- `V W ≅ KMod W` (the same augmentation ideal). -/
def kvIso (W : SSet.{u}) : V Qu.{u} W ≅ KMod Qu.{u} W where
  hom :=
    { app n := ModuleCat.ofHom ((Vsub Qu.{u} (W.obj n)).subtype.codRestrict _ fun a => by
        rw [mem_K_iff]; exact (mem_Vsub Qu.{u} a.1).1 a.2)
      naturality _ _ _ := rfl }
  inv :=
    { app n := ModuleCat.ofHom ((StableAdams.ArithmeticFractureSquare.ReducedFree.K (R := Qu.{u}) (W.obj n)).subtype.codRestrict
        _ fun a => by rw [mem_Vsub]; exact a.2)
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `b ↦ b - ε(b) [w₀]`, onto the augmentation ideal. -/
def kprojW (W : SSet.{u}) (w₀ : W _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    (W.obj n →₀ Qu.{u}) →ₗ[Qu.{u}] (KMod Qu.{u} W).obj n :=
  LinearMap.codRestrict _ (LinearMap.id - (LinearMap.toSpanSingleton Qu.{u} _
    (single (pt W w₀ n) 1)) ∘ₗ StableAdams.ArithmeticFractureSquare.ReducedFree.augL _) fun b => by
      rw [mem_K_iff]
      simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.toSpanSingleton_apply, StableAdams.ArithmeticFractureSquare.ReducedFree.augL_apply]
      rw [aug_sub', Affine.aug_smul, Affine.aug_single, mul_one, sub_self]

lemma kprojW_val (W : SSet.{u}) (w₀ : W _⦋0⦌) (n : SimplexCategoryᵒᵖ) (b : W.obj n →₀ Qu.{u}) :
    (kprojW W w₀ n b).1 = b - Affine.aug Qu.{u} b • single (pt W w₀ n) 1 := rfl

lemma eps_Vmap_jW (W : SSet.{u}) (w₀ : W _⦋0⦌) (N : SimplicialObject (ModuleCat.{u} Qu.{u}))
    (ψ : KMod Qu.{u} W ⟶ N) :
    Vmap Qu.{u} (jW W w₀ ≫ Umap ψ) ≫ eps N = (kvIso W).hom ≫ ψ := by
  ext n a
  have key : (Finsupp.linearCombination Qu.{u} (fun x : N.obj n => x)) ∘ₗ
      Finsupp.lmapDomain Qu.{u} Qu.{u} ((jW W w₀ ≫ Umap ψ).app n) =
      (ψ.app n).hom ∘ₗ kprojW W w₀ n := by
    refine Finsupp.lhom_ext fun w c => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lmapDomain_apply,
      mapDomain_single, Finsupp.linearCombination_single]
    have hP : kprojW W w₀ n (single w c) = c • (jW W w₀).app n w := by
      apply Subtype.ext
      rw [kprojW_val, Affine.aug_single]
      change _ = c • (single w 1 - single (pt W w₀ n) 1 : W.obj n →₀ Qu.{u})
      rw [smul_sub, smul_single_one, smul_single_one]
    rw [hP, map_smul]
    rfl
  have h1 := LinearMap.congr_fun key a.1
  have hk : kprojW W w₀ n a.1 = ((kvIso W).hom.app n).hom a := by
    apply Subtype.ext
    rw [kprojW_val, (mem_Vsub Qu.{u} a.1).1 a.2, zero_smul, sub_zero]
    rfl
  simp only [LinearMap.coe_comp, Function.comp_apply] at h1
  rw [hk] at h1
  exact h1

end Hurewicz

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
