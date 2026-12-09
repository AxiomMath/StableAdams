module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryRigidSectionMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.NonemptyVertex
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The étale-type Γ-spaces with rigid sections at universe `1`, and sectionwise weak rigid maps

For a graded permutative category `P` over `Spec ℂ` with good factors, fixed basepoints and grade-constant
symmetry, and a functor `E : LFTSimp ⥤ SSet.{1}` on the locally-finite-type domain (literally the full
subcategory of `lftC`) with a vertex `e` of its terminal value:

* `etRigObj P hP hpt hcs E e : RigSObj.{1}`: the actual normalized graded Γ-space of `E` with its normalized rigid
  sections — `normRigS` on `lftC` with the `GoodFactors` witnesses `lft_hD`, `lft_hR`;
  its section functor is literally the collapsed `normSec`, collapsed exactly at zero rank;
* `etRigHom θ e e'`: the rigid map of every transformation `θ : E ⟶ E'` (`normRigSHom`, arbitrary
  vertices), with identity and composition laws, its section maps the collapsed components of `θ` at the rigid
  nerves `D_I^S` (`etRigHom_φ`), and equal transformations giving equal rigid maps;
* **sectionwise weakness**: collapsing preserves weak equivalences (`weq_collapseMap`, using that weak
  equivalences reflect vertices, `vertex_iff_of_weq`), hence `etRigHom θ` is a weak equivalence on every
  normalized rigid section as soon as `θ` is objectwise weak on the rigid nerves (`weq_etRigHom_φ`).
-/

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

universe v

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### Collapsing preserves weak equivalences -/

section Collapse

/-- **Weak equivalences reflect vertices.** -/
theorem vertex_iff_of_weq {X Y : SSet.{v}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    Nonempty (X _⦋0⦌) ↔ Nonempty (Y _⦋0⦌) := by
  refine ⟨fun h => StableAdams.ArithmeticFractureSquare.ModP.vertex_of_map f h, fun ⟨y⟩ => ?_⟩
  obtain ⟨c, -⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨x⟩

/-- An `n`-simplex from a vertex (the degenerate simplex). -/
def simplexOfVertex (X : SSet.{v}) (k : SimplexCategoryᵒᵖ) (x : X _⦋0⦌) : X.obj k :=
  X.map (Quiver.Hom.op (SimplexCategory.Hom.mk (OrderHom.const _ 0) : k.unop ⟶ ⦋0⦌)) x

/-- A vertex from an `n`-simplex. -/
def vertexOfSimplex (X : SSet.{v}) (k : SimplexCategoryᵒᵖ) (x : X.obj k) : X _⦋0⦌ :=
  X.map (Quiver.Hom.op (SimplexCategory.Hom.mk (OrderHom.const _ 0) : ⦋0⦌ ⟶ k.unop)) x

lemma collapseMap_eq_of_not {c : Prop} (hc : ¬ c) {X Y : SSet.{v}} (f : X ⟶ Y) :
    (collapseF c).map f = (collapseIsoOfNot hc X).hom ≫ f ≫ (collapseIsoOfNot hc Y).inv :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | mk x => rfl)

/-- **Collapsing preserves weak equivalences.** -/
theorem weq_collapseMap (c : Prop) {X Y : SSet.{v}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence ((collapseF c).map f) := by
  by_cases hc : c
  · have hk : ∀ k, IsIso (((collapseF c).map f).app k) := fun k => by
      rw [isIso_iff_bijective]
      refine ⟨fun a b _ => (collapse_subsingleton hc X k).elim a b, fun q => ?_⟩
      induction q using Quot.ind with
      | mk y =>
        obtain ⟨x⟩ := (vertex_iff_of_weq f hf).2 ⟨vertexOfSimplex Y k y⟩
        exact ⟨Quot.mk _ (simplexOfVertex X k x), (collapse_subsingleton hc Y k).elim _ _⟩
    have : IsIso ((collapseF c).map f) := NatIso.isIso_of_isIso_app _
    exact SSetW.isWeakEquivalence_of_isIso _
  · rw [collapseMap_eq_of_not hc]
    exact (SSetW.isWeakEquivalence_of_isIso (collapseIsoOfNot hc X).hom).comp
      (hf.comp (SSetW.isWeakEquivalence_of_isIso (collapseIsoOfNot hc Y).inv))

end Collapse

/-! ### The étale rigid objects and maps -/

section Rig

variable (P : GradedPermCat (Over specC)) (hP : GoodFactors P) (hpt : P.BasepointFixed)
  (hcs : ConstSymm P)

/-- **The étale-type Γ-space with rigid sections** of `E` (normalized, at the vertex `e`). -/
abbrev etRigObj (E : EtGamma.LFTSimp ⥤ SSet.{1})
    (e : (E.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0))) : RigSObj.{1} :=
  ⟨normGraded P lftC (lft_hD P hP) E lft_hT e,
    normRigS lftC (lft_hD P hP) E lft_hT e (lft_hR P hP) hpt hcs⟩

variable {P} {E E' E'' : EtGamma.LFTSimp ⥤ SSet.{1}}

/-- **The rigid map of a transformation** (arbitrary vertices). -/
abbrev etRigHom (θ : E ⟶ E') (e : (E.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))
    (e' : (E'.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0))) :
    etRigObj P hP hpt hcs E e ⟶ etRigObj P hP hpt hcs E' e' :=
  normRigSHom lftC (lft_hD P hP) (lft_hR P hP) hpt θ lft_hT e e' hcs

variable (e : (E.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))
  (e' : (E'.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))
  (e'' : (E''.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))

/-- The section maps are the collapsed components of `θ` at the rigid nerves. -/
theorem etRigHom_φ (θ : E ⟶ E') (n : ℕ) (I : Vec n) (S : RS n) :
    (show RigSHom _ _ from etRigHom hP hpt hcs θ e e').φ n I S =
      (collapseF (I = zv (FinPt.of n))).map
        (θ.app (rigC P lftC (lft_hR P hP) (vecI I) (nz S.carrier))) := rfl

/-- Composition law. -/
theorem etRigHom_comp (θ : E ⟶ E') (θ' : E' ⟶ E'') :
    etRigHom hP hpt hcs (θ ≫ θ') e e'' = etRigHom hP hpt hcs θ e e' ≫ etRigHom hP hpt hcs θ' e' e'' :=
  normRigSHom_comp lftC (lft_hD P hP) (lft_hR P hP) hpt θ θ' lft_hT e e' e'' hcs

/-- **Equal transformations give equal rigid maps.** -/
theorem etRigHom_congr {θ θ' : E ⟶ E'} (h : θ = θ') :
    etRigHom hP hpt hcs θ e e' = etRigHom hP hpt hcs θ' e e' := by subst h; rfl

/-- **Sectionwise weakness**: if `θ` is objectwise weak on the rigid nerves, the rigid map is weak on every
normalized rigid section (every grade, including zero, and every support). -/
theorem weq_etRigHom_φ (θ : E ⟶ E')
    (hθ : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)),
      SSetW.IsWeakEquivalence (θ.app (rigC P lftC (lft_hR P hP) J S)))
    (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from etRigHom hP hpt hcs θ e e').φ n I S) := by
  rw [etRigHom_φ]
  exact weq_collapseMap _ _ (hθ _ _)

end Rig

end StableAdams.ArithmeticFractureSquare.ModP.Et
