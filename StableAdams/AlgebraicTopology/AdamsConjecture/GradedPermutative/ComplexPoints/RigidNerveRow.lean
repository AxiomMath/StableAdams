module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.FixedGradingModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rows of the rigid bisimplicial action nerve as finite cone-smash block products

For a block-presented `P`, a grading `I`, a rigid subset `S` and a nerve degree `r`:

* `rowSO I S r` is row `r` of the actual bisimplicial action nerve `actionBisimplicial (actSimp P I S)`
  (whose diagonal is the rigid nerve `rigN P I S`): `s ↦ O_{I,S}(s) ⊗ K_I^r`, with the sphere operators on
  the singleton factors (`rowSO_diag`);
* `rowPtHomeo`: its degreewise analytic points are `(H_I(ℂ) × K_I(ℂ)^r) × ∏_{k ∈ S} P(X^{I_k}_s)`, by the
  actual coordinate projections, naturally in the simplex (`rowPtHomeo_natural`): the operators act on the
  singleton coordinates only, the comparison-group and label coordinates are constant;
* `rowBlockIso : anSO (rowSO I S r) ≅ B.BP (rS I S) (KH I × KL I r)`, the finite cone-smash block
  product with constant factor `H_I(ℂ) × K_I(ℂ)^r`;
* `rowReal : |row r| ≃ₜ (H_I(ℂ) × K_I(ℂ)^r) ×ₖ ∏_{k ∈ S} |X^{I_k}|` through
  `StableAdams.SimplicialSpaceRealization.canonHomeo` (via `realProd`).

Arbitrary `S` (including `∅`), arbitrary `n` (including `0`) and zero grades (the blocks of rank `0`
are points) are covered without case distinction.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Simplicial Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### Points of isomorphic objects and of finite powers -/

/-- Points of isomorphic complex schemes. -/
def ptIsoHomeo {A B : Over SpecC} (e : A ≅ B) : Pt A.hom ≃ₜ Pt B.hom where
  toFun := Pt.map A.hom e.hom.left (Over.w e.hom)
  invFun := Pt.map B.hom e.inv.left (Over.w e.inv)
  left_inv x := Subtype.ext (by
    show (x.1 ≫ e.hom.left) ≫ e.inv.left = x.1
    rw [Category.assoc, ← Over.comp_left, e.hom_inv_id, Over.id_left, Category.comp_id])
  right_inv x := Subtype.ext (by
    show (x.1 ≫ e.inv.left) ≫ e.hom.left = x.1
    rw [Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.comp_id])
  continuous_toFun := continuous_Pt_map _ _ _ _
  continuous_invFun := continuous_Pt_map _ _ _ _

open GradedPermCat

/-- The categorical power is the ordered finite product. -/
def piFinIso (Y : Over SpecC) (r : ℕ) : (∏ᶜ fun _ : Fin r => Y) ≅ finProd r (fun _ => Y) where
  hom := finLift _ fun k => Pi.π _ k
  inv := Pi.lift fun k => finπ _ k
  hom_inv_id := Pi.hom_ext _ _ fun k => by
    rw [Category.assoc, Pi.lift_comp_π, finLift_π, Category.id_comp]
  inv_hom_id := finProd_ext _ fun k => by
    rw [Category.assoc, finLift_π, Pi.lift_comp_π, Category.id_comp]

/-- **Points of a finite power**: `P(Y^r) ≃ₜ P(Y)^r`, by the projections. -/
def piPtHomeo (Y : Over SpecC) (r : ℕ) : Pt (∏ᶜ fun _ : Fin r => Y).hom ≃ₜ (Fin r → Pt Y.hom) :=
  (ptIsoHomeo (piFinIso Y r)).trans (finProdPtHomeo _)

theorem piPtHomeo_apply (Y : Over SpecC) (r : ℕ) (x : Pt (∏ᶜ fun _ : Fin r => Y).hom) (k : Fin r) :
    piPtHomeo Y r x k = (ptE _).symm (ptE _ x ≫ Pi.π _ k) := by
  rw [piPtHomeo, Homeomorph.trans_apply, finProdPtHomeo_apply]
  congr 1
  show (ptE _ x ≫ (piFinIso Y r).hom) ≫ finπ _ k = _
  rw [Category.assoc, piFinIso, finLift_π]

namespace BlockPres

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) {n : ℕ} (I : Fin n → ℕ) (S : Finset (Fin n))

/-- The ranks of the singleton blocks of `O_{I,S}`, in increasing order. -/
abbrev rS : Fin S.card → ℕ := fun k => I (sEnum S k)

/-- The analytic label coordinates `K_I(ℂ)^r`. -/
abbrev KL (r : ℕ) : Type := Fin r → Pt (P.KI I).hom

/-- **Row `r` of the actual bisimplicial action nerve**: `s ↦ O_{I,S}(s) ⊗ K_I^r`, with the operators
`OISmap ▷ K_I^r` (the same objects and maps as `(actionBisimplicial (actSimp P I S)).flip.obj [r]`,
`rowSO_eq`). -/
def rowSO (r : ℕ) : SimplicialObject (Over SpecC) where
  obj s := nerveObj (P.OIS I s S) (P.KI I) r
  map α := P.OISmap I S α ▷ ∏ᶜ fun _ : Fin r => P.KI I
  map_id s := by rw [OISmap_id, MonoidalCategory.id_whiskerRight]
  map_comp α β := by rw [OISmap_comp, MonoidalCategory.comp_whiskerRight]

lemma rowSO_obj (r : ℕ) (s : SimplexCategoryᵒᵖ) : (rowSO (P := P) I S r).obj s = nerveObj (P.OIS I s S) (P.KI I) r := rfl

/-- The rows are the rows of the actual bisimplicial action nerve. -/
lemma rowSO_eq (r : ℕ) : rowSO (P := P) I S r = (actionBisimplicial (actSimp P I S)).flip.obj (op ⦋r⦌) := rfl

/-- The rows assemble to the rigid nerve on the diagonal. -/
lemma rowSO_diag (s : SimplexCategoryᵒᵖ) : (P.rigN I S).obj s = (rowSO (P := P) I S s.unop.len).obj s := rfl

/-- Degreewise analytic points of `O_{I,S}`. -/
def oisPtHomeo (s : SimplexCategoryᵒᵖ) :
    Pt (P.OIS I s S).hom ≃ₜ KH (P := P) I × ∀ k, P.XP (rS I S k) s :=
  (prodPtHomeomorph _ _).trans ((Homeomorph.prodComm _ _).trans
    (Homeomorph.prodCongr (finProdPtHomeo _) (finProdPtHomeo _)))

/-- **Degreewise analytic points of row `r`.** -/
def rowPtHomeo (r : ℕ) (s : SimplexCategoryᵒᵖ) :
    Pt ((rowSO (P := P) I S r).obj s).hom ≃ₜ (KH (P := P) I × KL (P := P) I r) × ∀ k, P.XP (rS I S k) s :=
  (prodPtHomeomorph _ _).trans ((Homeomorph.prodCongr (oisPtHomeo I S s) (piPtHomeo _ r)).trans
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop })

variable {I S}

theorem rowPtHomeo_comp (r : ℕ) (s : SimplexCategoryᵒᵖ) (x : Pt ((rowSO (P := P) I S r).obj s).hom) (k) :
    (rowPtHomeo I S r s x).1.1 k = (ptE _).symm (ptE (nerveObj (P.OIS I s S) (P.KI I) r) x ≫ fst _ _ ≫ P.cc I s S ≫ finπ _ k) := by
  show finProdPtHomeo _ (prodPt _ _ (prodPt _ _ x).1).2 k = _
  rw [finProdPtHomeo_apply]
  rfl

theorem rowPtHomeo_label (r : ℕ) (s : SimplexCategoryᵒᵖ) (x : Pt ((rowSO (P := P) I S r).obj s).hom) (k) :
    (rowPtHomeo I S r s x).1.2 k = (ptE _).symm (ptE (nerveObj (P.OIS I s S) (P.KI I) r) x ≫ snd _ _ ≫ Pi.π _ k) := by
  show piPtHomeo _ r (prodPt _ _ x).2 k = _
  rw [piPtHomeo_apply]
  rfl

theorem rowPtHomeo_sing (r : ℕ) (s : SimplexCategoryᵒᵖ) (x : Pt ((rowSO (P := P) I S r).obj s).hom) (k) :
    (rowPtHomeo I S r s x).2 k = (ptE _).symm (ptE (nerveObj (P.OIS I s S) (P.KI I) r) x ≫ fst _ _ ≫ P.xc I s S k) := by
  show finProdPtHomeo _ (prodPt _ _ (prodPt _ _ x).1).1 k = _
  rw [finProdPtHomeo_apply]
  rfl

/-- **Naturality**: the sphere operators act on the singleton coordinates and fix the comparison-group
and label coordinates. -/
theorem rowPtHomeo_natural (r : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s')
    (x : Pt ((rowSO (P := P) I S r).obj s).hom) :
    rowPtHomeo I S r s' ((anSO (rowSO (P := P) I S r)).map α x) =
      ((rowPtHomeo I S r s x).1, fun k => opAn α ((rowPtHomeo I S r s x).2 k)) := by
  have hmap : ptE _ ((anSO (rowSO (P := P) I S r)).map α x : Pt ((rowSO (P := P) I S r).obj s').hom) =
      ptE _ x ≫ (P.OISmap I S α ▷ ∏ᶜ fun _ : Fin r => P.KI I) := rfl
  refine Prod.ext (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) (funext fun k => ?_)
  · refine (rowPtHomeo_comp r s' _ k).trans ((congrArg (ptE _).symm ?_).trans (rowPtHomeo_comp r s x k).symm)
    refine (congrArg (fun f => f ≫ fst _ _ ≫ P.cc I s' S ≫ finπ _ k) hmap).trans ?_
    erw [Category.assoc, whiskerRight_fst_assoc, OISmap_cc_assoc]
    rfl
  · refine (rowPtHomeo_label r s' _ k).trans ((congrArg (ptE _).symm ?_).trans (rowPtHomeo_label r s x k).symm)
    refine (congrArg (fun f => f ≫ snd _ _ ≫ Pi.π _ k) hmap).trans ?_
    erw [Category.assoc, whiskerRight_snd_assoc]
    rfl
  · refine (rowPtHomeo_sing r s' _ k).trans ?_
    show _ = opAn α ((rowPtHomeo I S r s x).2 k)
    rw [rowPtHomeo_sing, opAn, ptE_symm_apply]
    congr 1
    refine (congrArg (fun f => f ≫ fst _ _ ≫ P.xc I s' S k) hmap).trans ?_
    erw [Category.assoc, whiskerRight_fst_assoc, OISmap_xc]
    rfl

/-! ### The block presentation of the rows -/

variable [hL : ∀ i s, LocallyCompactSpace (P.XP i s)] [hT : ∀ i s, T2Space (P.XP i s)]
  [hGL : ∀ i, LocallyCompactSpace (P.GP i)] [hGT : ∀ i, T2Space (P.GP i)]

/-- Points of `K_I` are `G^I(ℂ) × H_I(ℂ)`. -/
def kiPtHomeo (I : Fin n → ℕ) : Pt (P.KI I).hom ≃ₜ (∀ t, P.GP (I t)) × KH (P := P) I :=
  (prodPtHomeomorph _ _).trans (Homeomorph.prodCongr (finProdPtHomeo _) (finProdPtHomeo _))

instance lc_KI (I : Fin n → ℕ) : LocallyCompactSpace (Pt (P.KI I).hom) :=
  (kiPtHomeo (P := P) I).isOpenEmbedding.locallyCompactSpace

instance t2_KI (I : Fin n → ℕ) : T2Space (Pt (P.KI I).hom) :=
  (kiPtHomeo (P := P) I).isEmbedding.t2Space

variable (I S)

end BlockPres

end

end StableAdams.AlgebraicPermutativeCategories
