module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Integers
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Completion.Product.Finite
import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Products for `PCAll`

For simplicial modules `G`, `H` (over any commutative ring):

* `isIso_lift_Umap`: `U (G ⊞ H) ⟶ U G × U H`, `x ↦ (fst x, snd x)`, is an isomorphism;
* **`PCAll.biprod`**: `PCAll G → PCAll H → PCAll (G ⊞ H)`. The projections induce bijections
  `π_{k+1}(U (G ⊞ H)) ≅ π_{k+1}(U G) × π_{k+1}(U H)`, and the same after `𝔽_p`-completion
  (through the projection comparison `projComparison`, a weak equivalence).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

local notation "UU" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable {S : Type u} [CommRing S] (G H : SimplicialObject (ModuleCat.{u} S))

/-- `U (G ⊞ H) ⟶ U G × U H`. -/
abbrev liftU : UU (G ⊞ H) ⟶ UU G ⊗ UU H := lift (Umap biprod.fst) (Umap biprod.snd)

lemma biprod_app_total (n : SimplexCategoryᵒᵖ) (x : (G ⊞ H).obj n) :
    ((biprod.inl : G ⟶ G ⊞ H).app n).hom (((biprod.fst : G ⊞ H ⟶ G).app n).hom x) +
      ((biprod.inr : H ⟶ G ⊞ H).app n).hom (((biprod.snd : G ⊞ H ⟶ H).app n).hom x) = x := by
  have h := congrArg (fun φ : G ⊞ H ⟶ G ⊞ H => (φ.app n).hom x) (biprod.total (X := G) (Y := H))
  simp only [NatTrans.app_add, NatTrans.comp_app, ModuleCat.hom_add, LinearMap.add_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.hom_id,
    LinearMap.id_apply] at h
  exact h

lemma isIso_lift_Umap : IsIso (liftU G H) := by
  suffices h : ∀ n, Function.Bijective ((liftU G H).app n) by
    have : ∀ n, IsIso ((liftU G H).app n) := fun n => (isIso_iff_bijective _).2 (h n)
    exact NatIso.isIso_of_isIso_app _
  intro n
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have h1 : ((biprod.fst : G ⊞ H ⟶ G).app n).hom x = ((biprod.fst : G ⊞ H ⟶ G).app n).hom y :=
      congrArg Prod.fst hxy
    have h2 : ((biprod.snd : G ⊞ H ⟶ H).app n).hom x = ((biprod.snd : G ⊞ H ⟶ H).app n).hom y :=
      congrArg Prod.snd hxy
    rw [← biprod_app_total G H n x, ← biprod_app_total G H n y, h1, h2]
  · rintro ⟨a, b⟩
    refine ⟨((biprod.inl : G ⟶ G ⊞ H).app n).hom a + ((biprod.inr : H ⟶ G ⊞ H).app n).hom b, ?_⟩
    have e1 := congrArg (fun φ : G ⟶ G => (φ.app n).hom a) (biprod.inl_fst (X := G) (Y := H))
    have e2 := congrArg (fun φ : H ⟶ G => (φ.app n).hom b) (biprod.inr_fst (X := G) (Y := H))
    have e3 := congrArg (fun φ : G ⟶ H => (φ.app n).hom a) (biprod.inl_snd (X := G) (Y := H))
    have e4 := congrArg (fun φ : H ⟶ H => (φ.app n).hom b) (biprod.inr_snd (X := G) (Y := H))
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app,
      ModuleCat.hom_id, LinearMap.id_apply, zero_app, ModuleCat.hom_zero,
      LinearMap.zero_apply] at e1 e2 e3 e4
    change (((biprod.fst : G ⊞ H ⟶ G).app n).hom (_ + _),
      ((biprod.snd : G ⊞ H ⟶ H).app n).hom (_ + _)) = (a, b)
    rw [map_add, map_add, e1, e2, e3, e4, add_zero, zero_add]

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Products**: `PCAll G → PCAll H → PCAll (G ⊞ H)`. -/
theorem PCAll.biprod (hG : PCAll p G) (hH : PCAll p H) : PCAll p (G ⊞ H) := by
  intro k
  let P := G ⊞ H
  let _ := kanComplex_tensor (UU G) (UU H)
  let _ := kanComplex_tensor ((Cp.{u} p).obj (UU G)) ((Cp.{u} p).obj (UU H))
  let _ := kanComplex_affineCompletion (Fp.{u} p) (UU G ⊗ UU H) (pairV (zeroV G) (zeroV H))
  have hI := isIso_lift_Umap G H
  have hv1 := Umap_zeroV (biprod.fst : G ⊞ H ⟶ G)
  have hv2 := Umap_zeroV (biprod.snd : G ⊞ H ⟶ H)
  have hc1 := completion_Umap_vZ (Fp.{u} p) (biprod.fst : G ⊞ H ⟶ G)
  have hc2 := completion_Umap_vZ (Fp.{u} p) (biprod.snd : G ⊞ H ⟶ H)
  -- the uncompleted product map
  have hlv : (liftU G H).app _ (zeroV P) = pairV (zeroV G) (zeroV H) := Prod.ext hv1 hv2
  have hbU : Function.Bijective (fun a : KanCx.π (UU P) (k + 1) (zeroV P) =>
      (KanCx.mapπ (Umap biprod.fst) hv1 a, KanCx.mapπ (Umap biprod.snd) hv2 a)) := by
    have h1 := bijective_mapπ_of_eq _ _ (k + 1)
      (mapπ_bijective_of_iso (asIso (liftU G H)) (k + 1) (zeroV P)) _ hlv
    have h2 := piProdHom_bijective k (zeroV G) (zeroV H)
    convert h2.comp h1 using 1
    funext a
    refine Prod.ext ?_ ?_
    · exact (KanCx.mapπ_comp (liftU G H) (fst _ _) hlv (fst_pairV _ _) a).symm
    · exact (KanCx.mapπ_comp (liftU G H) (snd _ _) hlv (snd_pairV _ _) a).symm
  -- the completed product map
  have hW := isWeakEquivalence_projComparison (Fp.{u} p) (UU G) (UU H)
  let cP := (Cp.{u} p).map (liftU G H)
  have hcv : cP.app _ (vZ (Fp.{u} p) P) = vC p _ (pairV (zeroV G) (zeroV H)) :=
    (unitAff_naturality_app p (liftU G H) (zeroV P)).trans (congrArg _ hlv)
  have hpv : (projComparison (Fp.{u} p) (UU G) (UU H)).app _ (vC p _ (pairV (zeroV G) (zeroV H))) =
      pairV (vZ (Fp.{u} p) G) (vZ (Fp.{u} p) H) :=
    Prod.ext (unitAff_naturality_app p (fst _ _) _) (unitAff_naturality_app p (snd _ _) _)
  have hbC : Function.Bijective (fun a : KanCx.π ((Cp.{u} p).obj (UU P)) (k + 1) (vZ (Fp.{u} p) P) =>
      (KanCx.mapπ ((Cp.{u} p).map (Umap biprod.fst)) hc1 a,
        KanCx.mapπ ((Cp.{u} p).map (Umap biprod.snd)) hc2 a)) := by
    have h1 := bijective_mapπ_of_eq _ _ (k + 1)
      (mapπ_bijective_of_iso ((Cp.{u} p).mapIso (asIso (liftU G H))) (k + 1) (vZ (Fp.{u} p) P)) _ hcv
    have h2 := bijective_mapπ_of_eq _ _ (k + 1) (bijective_mapπ_of_isWeakEquivalence _ hW
      (vC p _ (pairV (zeroV G) (zeroV H))) k) _ hpv
    have h3 := piProdHom_bijective k (vZ (Fp.{u} p) G) (vZ (Fp.{u} p) H)
    convert h3.comp (h2.comp h1) using 1
    funext a
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ ((congrArg (KanCx.mapπ (fst _ _) (fst_pairV _ _))
        (KanCx.mapπ_comp cP _ hcv hpv a)).trans
          (KanCx.mapπ_comp _ (fst _ _) _ (fst_pairV _ _) a)).symm
      refine StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ a
      change _ = (cP ≫ projComparison (Fp.{u} p) (UU G) (UU H)) ≫ fst _ _
      rw [Category.assoc, projComparison, lift_fst, ← Functor.map_comp, lift_fst]
    · refine Eq.trans ?_ ((congrArg (KanCx.mapπ (snd _ _) (snd_pairV _ _))
        (KanCx.mapπ_comp cP _ hcv hpv a)).trans
          (KanCx.mapπ_comp _ (snd _ _) _ (snd_pairV _ _) a)).symm
      refine StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ a
      change _ = (cP ≫ projComparison (Fp.{u} p) (UU G) (UU H)) ≫ snd _ _
      rw [Category.assoc, projComparison, lift_snd, ← Functor.map_comp, lift_snd]
  -- additive forms
  let _ := commGroupOf (UU P) (zeroV P) k (mul_comm_π_U P k (zeroV P))
  let _ := commGroupOf ((Cp.{u} p).obj (UU P)) _ k (mul_comm_π_completion (Fp.{u} p) P k)
  let _ := commGroupOf (UU G) (zeroV G) k (mul_comm_π_U G k (zeroV G))
  let _ := commGroupOf ((Cp.{u} p).obj (UU G)) _ k (mul_comm_π_completion (Fp.{u} p) G k)
  let _ := commGroupOf (UU H) (zeroV H) k (mul_comm_π_U H k (zeroV H))
  let _ := commGroupOf ((Cp.{u} p).obj (UU H)) _ k (mul_comm_π_completion (Fp.{u} p) H k)
  let ΦU : Additive (KanCx.π (UU P) (k + 1) (zeroV P)) →+
      Additive (KanCx.π (UU G) (k + 1) (zeroV G)) × Additive (KanCx.π (UU H) (k + 1) (zeroV H)) :=
    AddMonoidHom.mk' (fun a => (Additive.ofMul (KanCx.mapπ (Umap biprod.fst) hv1 (Additive.toMul a)),
      Additive.ofMul (KanCx.mapπ (Umap biprod.snd) hv2 (Additive.toMul a)))) fun a b =>
        Prod.ext ((KanCx.mapπHom (Umap biprod.fst) hv1).map_mul _ _)
          ((KanCx.mapπHom (Umap biprod.snd) hv2).map_mul _ _)
  let ΦC : Additive (KanCx.π ((Cp.{u} p).obj (UU P)) (k + 1) (vC p _ (zeroV P))) →+
      Additive (KanCx.π ((Cp.{u} p).obj (UU G)) (k + 1) (vC p _ (zeroV G))) ×
        Additive (KanCx.π ((Cp.{u} p).obj (UU H)) (k + 1) (vC p _ (zeroV H))) :=
    AddMonoidHom.mk' (fun a =>
      (Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map (Umap biprod.fst)) hc1 (Additive.toMul a)),
        Additive.ofMul (KanCx.mapπ ((Cp.{u} p).map (Umap biprod.snd)) hc2 (Additive.toMul a))))
      fun a b => Prod.ext ((KanCx.mapπHom ((Cp.{u} p).map (Umap biprod.fst)) hc1).map_mul _ _)
        ((KanCx.mapπHom ((Cp.{u} p).map (Umap biprod.snd)) hc2).map_mul _ _)
  let eU := AddEquiv.ofBijective ΦU (by exact hbU)
  let eC := AddEquiv.ofBijective ΦC (by exact hbC)
  have hnat : ∀ (Y : SimplicialObject (ModuleCat.{u} S)) (π' : P ⟶ Y)
      (a : KanCx.π (UU P) (k + 1) (zeroV P)),
      KanCx.mapπ ((Cp.{u} p).map (Umap π')) (completion_Umap_vZ (Fp.{u} p) π')
        (KanCx.mapπ (unitC p (UU P)) rfl a) =
      KanCx.mapπ (unitC p (UU Y)) rfl (KanCx.mapπ (Umap π') (Umap_zeroV π') a) := by
    intro Y π' a
    let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) (UU Y))) :=
      kan_C_U (Fp.{u} p) Y
    rw [KanCx.mapπ_comp, KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (unitAff_naturality (Fp.{u} p) (Umap π')).symm _ _ a
  show Zp.IsZpComp p (unitAdd p (UU P) (zeroV P) k _ _)
  refine Zp.IsZpComp.congr (Zp.IsZpComp.prodMap (hG k) (hH k)) eU.symm eC.symm fun a => ?_
  apply eC.injective
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ := eU.surjective a
  rw [AddEquiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · exact congrArg Additive.ofMul (hnat G biprod.fst (Additive.toMul x))
  · exact congrArg Additive.ofMul (hnat H biprod.snd (Additive.toMul x))

end StableAdams.ArithmeticFractureSquare.ModP
