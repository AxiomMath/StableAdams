module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.IntegralForm
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The basepoint sections of the rigid diagonal nerves

* `rigSec P I S`: the basepoint section `(∗, 1, …, 1)` of the rigid diagonal nerve `Δ∘N𝒜_I^S`, a
  map of simplicial objects from the constant terminal object (`nervePt_nerveMap`,
  `nervePt_whisker`);
* `isIso_eEt_DGL`, `isIso_eEt_EN`, `isIso_eEt_SN`: the comparison maps `eEt_DGL`, `eEt_EN`,
  `eEt_SN` on `Map(K, ét_C(-))` induced by the integral identifications are isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite Simplicial MonoidalClosed

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

lemma prefixProd_const_one {H : Type*} [Group H] {r : ℕ} (m : Fin (r + 1)) :
    prefixProd (fun _ : Fin r => (1 : H)) m = 1 := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih => rw [prefixProd_succ, ih, _root_.mul_one]

/-- The nerve operators fix the identity chains. -/
lemma nerveOp_const_one {S H : Type*} [Group H] (A : RightActData S H) {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) (x : S) :
    nerveOp A α (x, fun _ => 1) = (x, fun _ => 1) := by
  simp only [nerveOp, prefixProd_const_one, A.act_one, inv_one, _root_.mul_one]

namespace GradedPermCat

section sec

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) {n : ℕ} (I : Fin n → ℕ) (S : Finset (Fin n))

lemma nervePts_nervePt (s : SimplexCategoryᵒᵖ) (r : ℕ) :
    nervePts _ (P.nervePt I s S r) = (P.ptIS I s S, fun _ => 1) :=
  Prod.ext (P.nervePt_fst I s S r) (funext fun k => P.nervePt_label I s S r k)

/-- The identity chains are fixed by the nerve operators. -/
lemma nervePt_nerveMap (s : SimplexCategoryᵒᵖ) {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) :
    P.nervePt I s S r ≫ nerveMap (P.actIS I s S) α = P.nervePt I s S q := by
  apply (nervePts _).injective
  rw [nervePts_nerveMap, nervePts_nervePt, nervePts_nervePt]
  exact nerveOp_const_one _ α _

/-- The identity chains are fixed by the simplicial operators of the model. -/
lemma nervePt_whisker {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (r : ℕ) :
    P.nervePt I s S r ≫ (P.OISmap I S α ▷ ∏ᶜ fun _ : Fin r => P.KI I) = P.nervePt I t S r := by
  rw [nervePt, nervePt, lift_whiskerRight, P.ptIS_natural]

/-- **The basepoint section of the rigid diagonal nerve** `Δ∘N𝒜_I^S`. -/
noncomputable def rigSec : (Functor.const SimplexCategoryᵒᵖ).obj (𝟙_ (Over B)) ⟶ rigN P I S where
  app s := P.nervePt I s S s.unop.len
  naturality s t α := by
    show 𝟙 _ ≫ P.nervePt I t S _ =
      P.nervePt I s S _ ≫ (P.OISmap I S α ▷ _) ≫ nerveMap (P.actIS I t S) α.unop
    rw [Category.id_comp, ← Category.assoc, nervePt_whisker, nervePt_nerveMap]

lemma rigSec_app (s : SimplexCategoryᵒᵖ) : (rigSec P I S).app s = P.nervePt I s S s.unop.len := rfl

variable {B' : Scheme.{0}} {b : B' ⟶ B} {P' : GradedPermCat (Over B')} (β : BCHom b P' P)

end sec

end GradedPermCat

namespace EtGamma

open GradedPermCat

/-! ### The integral comparison maps are isomorphisms -/

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

instance isIso_eEt_DGL : IsIso (eEt_DGL Ω C J S) := (eEt_DGL_iso Ω C J S).isIso_hom
instance isIso_eEt_EN : IsIso (eEt_EN Ω C J S) := (eEt_EN_iso Ω C J S).isIso_hom
instance isIso_eEt_SN : IsIso (eEt_SN Ω C J S) := (eEt_SN_iso Ω C J S).isIso_hom

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
