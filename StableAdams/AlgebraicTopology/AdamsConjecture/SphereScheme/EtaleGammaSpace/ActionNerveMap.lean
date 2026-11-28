module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.DiagonalNerveMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelFunctor
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid `z` on the actual fixed-index action nerves, coordinatewise

For a functor `F` of graded permutative categories over `Spec ℂ`, the map of rigid diagonal action
nerves `homDiag F J S` (the underlying map of `homL`) is, in bidegree `(s, r)` of the bisimplicial
action nerve `(s, r) ↦ O_{J,S}(s) ⊗ K_J^r`, the map
`(x, g₁, …, g_r) ↦ (OIShom x, KIhom g₁, …, KIhom g_r)` (`homDiag_app`, `nervePts_homNerve`): the
action enters only through the simplicial operators in `r`, and the map is equivariant
(`OIShom_act`), with no inverse involved.

For `z = sphereZHom`:
* the group maps are identities (`sphereZHom_fG`), hence so are the comparison-group and label maps
  `HIhom`, `GIhom`, `KIhom` (`HIhom_z`, `KIhom_z`);
* on the singleton factors `OIShom z` is `z^{J_k}` (`OIShom_z_xc`), and the identity on the
  comparison group coordinate (`OIShom_z_cc`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite Simplicial

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat StrictPermCat

variable {B : Scheme.{0}} {P Q : GradedPermCat (Over B)} (F : GradedPermCat.Hom P Q) {n : ℕ} (J : Fin n → ℕ)
  (S : Finset (Fin n))

/-- The degree-`s` component of the rigid nerve map is the nerve map of the coordinate functor. -/
lemma homDiag_app (s : SimplexCategoryᵒᵖ) :
    (homDiag F J S).app s = ((homSimpCoord F (I := J) S).Φ s).nerveFun s.unop.len := rfl

/-- **The rigid nerve map in coordinates**: `(x, g) ↦ (OIShom x, KIhom ∘ g)`. -/
theorem nervePts_homNerve (s : SimplexCategoryᵒᵖ) (r : ℕ) {T : Over B}
    (h : T ⟶ nerveObj (P.OIS J s S) (P.KI J) r) :
    nervePts T (h ≫ ((homSimpCoord F (I := J) S).Φ s).nerveFun r) =
      ((nervePts T h).1 ≫ OIShom F J s S, fun k => (nervePts T h).2 k ≫ KIhom F J) := by
  refine (InternalCoordFunctor.nervePts_nerveFun ((homSimpCoord F (I := J) S).Φ s) h).trans
    (Prod.ext rfl (funext fun k => ?_))
  show lift (lift _ _ ≫ (P.actIS J s S).act) ((nervePts T h).2 k) ≫ snd _ _ ≫ KIhom F J = _
  rw [lift_snd_assoc]

/-! ### The collapse `z` -/

/-- The group maps of `z` are identities. -/
lemma sphereZHom_fG (i : ℕ) : (sphereZHom B).fG i = 𝟙 _ := by
  cases i <;> rfl

lemma HIhom_z : HIhom (sphereZHom B) J = 𝟙 _ :=
  finProd_ext _ fun k => by
    rw [HIhom_finπ, sphereZHom_fG]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma GIhom_z : GIhom (sphereZHom B) J = 𝟙 _ :=
  finProd_ext _ fun k => by
    rw [GIhom, finLift_π, sphereZHom_fG]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The label map of `z` is the identity.** -/
lemma KIhom_z : KIhom (sphereZHom B) J = 𝟙 _ := by
  rw [KIhom, GIhom_z, HIhom_z]
  exact CartesianMonoidalCategory.hom_ext _ _
    (by rw [lift_fst]; exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (by rw [lift_snd]; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- On the singleton factors, `OIShom z` is the actual `z^{J_k}`. -/
lemma OIShom_z_xc (s : SimplexCategoryᵒᵖ) (k : Fin S.card) :
    OIShom (sphereZHom B) J s S ≫ (sphereSN B).toGradedPermCat.xc J s S k =
      (sphereEN B).toGradedPermCat.xc J s S k ≫ ((sphereZHom B).fX _).app s :=
  OIShom_xc _ k

/-- On the comparison-group coordinate, `OIShom z` is the identity. -/
lemma OIShom_z_cc (s : SimplexCategoryᵒᵖ) :
    OIShom (sphereZHom B) J s S ≫ (sphereSN B).toGradedPermCat.cc J s S = (sphereEN B).toGradedPermCat.cc J s S := by
  rw [OIShom_cc, HIhom_z]
  exact Category.comp_id _

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
