module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryMap
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Transformations of the full-domain rigid sections

For any transformation `α : E0 ⟶ E0'` of functors on the same
full subcategory `C` of simplicial `B`-schemes, the actual components of `α` at the rigid nerves `D_I^S` give:

* `secMap α n I : secC E0 n I ⟶ secC E0' n I` (sectionwise `α`, natural in the rigid subset), with
  `secMap_id`, `secMap_comp`;
* `preFiberMap α n I` on the actual grading fibres and `embP_secMap` (embeddings);
* the normalized versions `normSecMap`, `normEmb_secMap`;
* `normGradedHom α e e'` and **`normRigSHom α e e'`**, a morphism of Γ-spaces with rigid sections
  `normRigS E0 e ⟶ normRigS E0' e'` for arbitrary (unrelated) vertices, with `normRigSHom_comp`.

No use of `E.map` on pointed-category morphisms: everything is a formula in the components of `α`.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory Opposite

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

open GradedPermCat StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B))
  (hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J))
  (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S)) (hpt : P.BasepointFixed)
  {E0 E0' E0'' : C.FullSubcategory ⥤ SSet.{v}} (α : E0 ⟶ E0') (β : E0' ⟶ E0'')

/-! ### Section maps -/

/-- **The section maps** `E0(D_I^S) ⟶ E0'(D_I^S)`: the components of `α` at the rigid nerves. -/
def secMap (n : ℕ) (I : Vec n) : secC C E0 hR hpt n I ⟶ secC C E0' hR hpt n I where
  app S := α.app (rigC P C hR (vecI I) (nz S.carrier))
  naturality _ _ f := α.naturality ((rigidNerveC C hR hpt (vecI I)).map f)

@[simp] lemma secMap_app (n : ℕ) (I : Vec n) (S : RS n) :
    (secMap C hR hpt α n I).app S = α.app (rigC P C hR (vecI I) (nz S.carrier)) := rfl

lemma secMap_id (n : ℕ) (I : Vec n) : secMap C hR hpt (𝟙 E0) n I = 𝟙 _ := rfl

lemma secMap_comp (n : ℕ) (I : Vec n) :
    secMap C hR hpt (α ≫ β) n I = secMap C hR hpt α n I ≫ secMap C hR hpt β n I := rfl

/-! ### Grading fibres and embeddings -/

/-- **The map of actual grading fibres** `{p : ∐ E0(D_J) | p.1 = I}`, summandwise `α`. -/
def preFiberMap (n : ℕ) (I : Vec n) : preFiber P C hD E0 n I ⟶ preFiber P C hD E0' n I where
  app k := TypeCat.ofHom fun p => ⟨⟨p.1.1, (α.app _).app k p.1.2⟩, p.2⟩
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨⟨a, x⟩, h⟩ := p
    exact Subtype.ext (congrArg (Sigma.mk a) (NatTrans.naturality_apply (α.app _) θ x))

lemma preFiberMap_val (n : ℕ) (I : Vec n) (k : SimplexCategoryᵒᵖ) (p : (preFiber P C hD E0 n I).obj k) :
    ((preFiberMap C hD α n I).app k p).1 = ((preGammaMap P C hD α).app (FinPt.of n)).app k p.1 := rfl

lemma fiberIso_preFiberMap (n : ℕ) (I : Vec n) :
    α.app (fullC P C hD (vecI I)) ≫ (fiberIso P C hD E0' n I).hom =
      (fiberIso P C hD E0 n I).hom ≫ preFiberMap C hD α n I := rfl

/-- **Compatibility with the embeddings into the grading fibres.** -/
theorem embP_secMap (n : ℕ) (I : Vec n) (S : RS n) :
    (secMap C hR hpt α n I).app S ≫ embP C hD E0' hR hpt n I S =
      embP C hD E0 hR hpt n I S ≫ preFiberMap C hD α n I := by
  rw [embP, embP, secMap_app, ← Category.assoc, ← α.naturality, Category.assoc, fiberIso_preFiberMap, Category.assoc]

/-! ### Normalized section maps -/

/-- **The normalized section maps** (collapse of `secMap`). -/
def normSecMap (n : ℕ) (I : Vec n) : normSec C E0 hR hpt n I ⟶ normSec C E0' hR hpt n I :=
  Functor.whiskerRight (secMap C hR hpt α n I) (collapseF (I = zv (FinPt.of n)))

lemma normSecMap_mk (n : ℕ) (I : Vec n) (S : RS n) (k : SimplexCategoryᵒᵖ)
    (x : ((secC C E0 hR hpt n I).obj S).obj k) :
    ((normSecMap C hR hpt α n I).app S).app k (Quot.mk _ x) =
      Quot.mk _ ((α.app (rigC P C hR (vecI I) (nz S.carrier))).app k x) := rfl

/-! ### The graded map and the morphism of rigid sections -/

variable (hT : C ptSimp) (e : (E0.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (e' : (E0'.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (e'' : (E0''.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))

/-- **The grade-preserving map of normalized Γ-spaces** induced by `α`. -/
def normGradedHom : GradedHom (normGraded P C hD E0 hT e) (normGraded P C hD E0' hT e') :=
  ⟨normGammaMap P C hD α hT e e', normGammaMap_grade P C hD α hT e e'⟩

lemma normGammaMap_comp :
    normGammaMap P C hD (α ≫ β) hT e e'' = normGammaMap P C hD α hT e e' ≫ normGammaMap P C hD β hT e' e'' := by
  refine ObjectProperty.hom_ext _ ?_
  change EtGamma.normMap _ _ (preGammaMap P C hD (α ≫ β)) =
    EtGamma.normMap _ _ (preGammaMap P C hD α) ≫ EtGamma.normMap _ _ (preGammaMap P C hD β)
  rw [show preGammaMap P C hD (α ≫ β) = preGammaMap P C hD α ≫ preGammaMap P C hD β from
    NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))]
  exact EtGamma.normMap_comp _ _ _ _ _

lemma normGradedHom_comp :
    normGradedHom C hD (α ≫ β) hT e e'' = (normGradedHom C hD α hT e e').comp (normGradedHom C hD β hT e' e'') :=
  GradedHom.ext (normGammaMap_comp C hD α β hT e e' e'')

/-- **Compatibility with the normalized embeddings into the actual grading fibres.** -/
theorem normEmb_secMap (n : ℕ) (I : Vec n) (S : RS n) :
    (normSecMap C hR hpt α n I).app S ≫ normEmb C hD E0' hT e' hR hpt n I S =
      normEmb C hD E0 hT e hR hpt n I S ≫ (normGradedHom C hD α hT e e').fiberMap n I :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    have h := congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _) x) (embP_secMap C hD hR hpt α n I S)
    exact Subtype.ext (congrArg (Quot.mk _) (congrArg Subtype.val h)))

variable (hcs : ConstSymm P)

/-- **The morphism of Γ-spaces with rigid sections induced by `α`**: base the normalized map, section maps
`normSecMap α`. -/
def normRigSHom : RigSHom (normRigS C hD E0 hT e hR hpt hcs) (normRigS C hD E0' hT e' hR hpt hcs) where
  base := normGradedHom C hD α hT e e'
  φ n I S := (normSecMap C hR hpt α n I).app S
  φ_emb n I S := normEmb_secMap C hD hR hpt α hT e e' n I S
  φ_natural n I _ _ g := (normSecMap C hR hpt α n I).naturality g

lemma normRigSHom_base : (normRigSHom C hD hR hpt α hT e e' hcs).base = normGradedHom C hD α hT e e' := rfl

lemma normRigSHom_φ (n : ℕ) (I : Vec n) (S : RS n) :
    (normRigSHom C hD hR hpt α hT e e' hcs).φ n I S = (normSecMap C hR hpt α n I).app S := rfl

lemma normRigSHom_comp :
    normRigSHom C hD hR hpt (α ≫ β) hT e e'' hcs =
      (normRigSHom C hD hR hpt α hT e e' hcs).comp (normRigSHom C hD hR hpt β hT e' e'' hcs) :=
  RigSHom.ext (normGradedHom_comp C hD α β hT e e' e'')

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
