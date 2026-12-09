module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.DiagonalNerveMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerveRow
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.ActionNerveMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual `z` on the rows of the rigid action nerves

For a grading `I`, a rigid subset `S` and a nerve degree `r`:

* `rowZ I S r : rowSO (P := PEN) I S r ⟶ rowSO (P := PSN) I S r`: row `r` of the actual bisimplicial
  map induced by `sphereZHom specC` (`homSimpCoord … ).bisimplicialHom`), whose diagonal is
  `homDiag … (homL)`;
* `rowPtHomeo_rowZ`: on analytic points the singleton coordinates go through the actual `z^{I_k}`
  and the comparison-group and label coordinates are unchanged.

All gradings (including zero grades), all rigid subsets (including `∅`) and all `n` (including `0`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Simplicial Topology StableAdams.ArithmeticFractureSquare.CompactTest

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

open StableAdams.SimplicialSpaceRealization GradedPermCat

/-! ### The rows -/

variable {n : ℕ} (I : Fin n → ℕ) (S : Finset (Fin n))

/-- Row `r` of the actual bisimplicial map induced by `z`. -/
def rowZ (r : ℕ) : BlockPres.rowSO (P := PEN) I S r ⟶ BlockPres.rowSO (P := PSN) I S r where
  app s := (homCoord (sphereZHom SpecC) (I := I) s S).nerveFun r
  naturality _ _ α := ((homSimpCoord (sphereZHom SpecC) (I := I) S).nerveFun_natural α r).symm

lemma rowZ_app (r : ℕ) (s : SimplexCategoryᵒᵖ) :
    (rowZ I S r).app s = ((homSimpCoord (sphereZHom SpecC) (I := I) S).Φ s).nerveFun r := rfl

/-- On the diagonal the rows of `z` are the actual rigid nerve map `homDiag` (the map of `homL`). -/
lemma rowZ_diag (s : SimplexCategoryᵒᵖ) :
    (homDiag (sphereZHom SpecC) I S).app s = (rowZ I S s.unop.len).app s := rfl

variable (r : ℕ)

lemma ptE_rowZ (s : SimplexCategoryᵒᵖ) (x : (anSO (BlockPres.rowSO (P := PEN) I S r)).obj s) :
    ptE (nerveObj (PSN.OIS I s S) (PSN.KI I) r) ((Functor.whiskerRight (rowZ I S r) ptFunctor).app s x) =
      ptE (nerveObj (PEN.OIS I s S) (PEN.KI I) r) x ≫ (homCoord (sphereZHom SpecC) (I := I) s S).nerveFun r :=
  Over.OverMorphism.ext rfl

lemma ptE_fX {i : ℕ} (s : SimplexCategoryᵒᵖ) (x : PEN.XP i s) :
    ptE _ ((Functor.whiskerRight ((sphereZHom SpecC).fX i) ptFunctor).app s x) =
      ptE _ x ≫ ((sphereZHom SpecC).fX i).app s :=
  Over.OverMorphism.ext rfl

/-- **The actual `z` on analytic row points**: singleton coordinates through `z^{I_k}`; comparison-group and
label coordinates unchanged. -/
theorem rowPtHomeo_rowZ (s : SimplexCategoryᵒᵖ) (x : (anSO (BlockPres.rowSO (P := PEN) I S r)).obj s) :
    BlockPres.rowPtHomeo (P := PSN) I S r s ((Functor.whiskerRight (rowZ I S r) ptFunctor).app s x) =
      ((BlockPres.rowPtHomeo (P := PEN) I S r s x).1, fun k =>
        (Functor.whiskerRight ((sphereZHom SpecC).fX _) ptFunctor).app s ((BlockPres.rowPtHomeo (P := PEN) I S r s x).2 k)) := by
  set h : 𝟙_ (Over SpecC) ⟶ nerveObj (PEN.OIS I s S) (PEN.KI I) r := ptE _ x with hh
  have hz := EtGamma.nervePts_homNerve (sphereZHom SpecC) I S s r h
  have hF : (h ≫ (homCoord (sphereZHom SpecC) (I := I) s S).nerveFun r) ≫ fst _ _ =
      (h ≫ fst _ _) ≫ OIShom (sphereZHom SpecC) I s S :=
    congrArg Prod.fst hz
  have hL : ∀ k, (h ≫ (homCoord (sphereZHom SpecC) (I := I) s S).nerveFun r) ≫ snd _ _ ≫ Pi.π _ k =
      (h ≫ snd _ _ ≫ Pi.π _ k) ≫ KIhom (sphereZHom SpecC) I :=
    fun k => congrFun (congrArg Prod.snd hz) k
  refine Prod.ext (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) (funext fun k => ?_)
  · refine (BlockPres.rowPtHomeo_comp r s _ k).trans ((congrArg (ptE _).symm ?_).trans
      (BlockPres.rowPtHomeo_comp r s x k).symm)
    rw [ptE_rowZ, ← hh, ← Category.assoc, hF, Category.assoc, ← Category.assoc (OIShom _ _ _ _),
      EtGamma.OIShom_z_cc]
    exact Category.assoc _ _ _
  · refine (BlockPres.rowPtHomeo_label r s _ k).trans ((congrArg (ptE _).symm ?_).trans
      (BlockPres.rowPtHomeo_label r s x k).symm)
    rw [ptE_rowZ, ← hh, hL, EtGamma.KIhom_z]
    exact Category.comp_id _
  · refine (BlockPres.rowPtHomeo_sing r s _ k).trans ?_
    apply (ptE _).injective
    rw [ptE_symm_apply, ptE_fX, BlockPres.rowPtHomeo_sing r s x k, ptE_symm_apply, ptE_rowZ, ← hh,
      ← Category.assoc, hF, Category.assoc, EtGamma.OIShom_z_xc]
    simp only [Category.assoc]

end

end StableAdams.AlgebraicPermutativeCategories
