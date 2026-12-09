module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local finite type of the action nerves from local finite type of the factors

For arbitrary `B` and `P : GradedPermCat (Over B)` with only

* `hX : ∀ i k, LocallyOfFiniteType ((P.X i).obj k).hom` and `hG : ∀ i, LocallyOfFiniteType (P.G i).hom`,

every nerve degree `nerveObj (P.OIS I k S) (P.KI I) r` is locally of finite type over `B`
(`lft_nerveObj`), from the actual finite-product formulas (binary products are pullbacks over `B`,
the unit is `𝟙 B`, `∏ᶜ` is the iterated binary product) and Mathlib's base-change and composition
stability. Hence every degree of `rigN P I S` and `diagN P I` (`lft_rigN_degree`, `lft_diagN_degree`), and for
`B = Spec ℂ` the membership witnesses of the locally-finite-type full subcategory (`lftF_hD`, `lftF_hR`). No
quasi-projectivity, quasi-compactness, coproduct decomposition, fixed action, symmetry or `GoodFactors` is used.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}}

/-- An object over `B` whose structure map is locally of finite type. -/
def LFTOver (X : Over B) : Prop := LocallyOfFiniteType X.hom

lemma lftOver_unit : LFTOver (𝟙_ (Over B)) := by
  show LocallyOfFiniteType (𝟙 B); infer_instance

lemma lftOver_tensor {X Y : Over B} (hX : LFTOver X) (hY : LFTOver Y) : LFTOver (X ⊗ Y) := by
  haveI : LocallyOfFiniteType X.hom := hX
  haveI : LocallyOfFiniteType Y.hom := hY
  show LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom)
  infer_instance

lemma lftOver_iso {X Y : Over B} (e : X ≅ Y) (hY : LFTOver Y) : LFTOver X := by
  haveI : LocallyOfFiniteType Y.hom := hY
  haveI : IsIso e.hom.left := (Over.forget B).map_isIso e.hom
  show LocallyOfFiniteType X.hom
  rw [← Over.w e.hom]
  infer_instance

lemma lftOver_finProd : ∀ {m : ℕ} (f : Fin m → Over B), (∀ k, LFTOver (f k)) → LFTOver (finProd m f)
  | 0, _, _ => lftOver_unit
  | _ + 1, f, h => lftOver_tensor (h 0) (lftOver_finProd (fun k => f k.succ) fun k => h k.succ)

lemma lftOver_pi {m : ℕ} (f : Fin m → Over B) (h : ∀ k, LFTOver (f k)) : LFTOver (∏ᶜ f) :=
  lftOver_iso (piIsoFinProd f) (lftOver_finProd f h)

namespace GradedPermCat

variable {P : GradedPermCat (Over B)} {n : ℕ}
  (hX : ∀ i k, LocallyOfFiniteType ((P.X i).obj k).hom) (hG : ∀ i, LocallyOfFiniteType (P.G i).hom)

include hX hG in
/-- **Every nerve degree of every rigid action category is locally of finite type**, from LFT factors only. -/
theorem lft_nerveObj (I : Fin n → ℕ) (k : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) (r : ℕ) :
    LocallyOfFiniteType (nerveObj (P.OIS I k S) (P.KI I) r).hom :=
  lftOver_tensor
    (lftOver_tensor (lftOver_finProd _ fun _ => hX _ _) (lftOver_finProd _ fun _ => hG _))
    (lftOver_pi _ fun _ => lftOver_tensor (lftOver_finProd _ fun _ => hG _) (lftOver_finProd _ fun _ => hG _))

include hX hG in
/-- Every degree of the rigid diagonal nerve `D_I^S`. -/
theorem lft_rigN_degree (I : Fin n → ℕ) (S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) :
    LocallyOfFiniteType ((rigN P I S).obj s).hom :=
  lft_nerveObj hX hG I s S s.unop.len

include hX hG in
/-- Every degree of the full diagonal nerve `D_I`. -/
theorem lft_diagN_degree (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) : LocallyOfFiniteType ((diagN P I).obj s).hom :=
  lft_rigN_degree hX hG I Finset.univ s

end GradedPermCat

namespace FullDomain

open GradedPermCat

variable {P : GradedPermCat (Over specC)}
  (hX : ∀ i k, LocallyOfFiniteType ((P.X i).obj k).hom) (hG : ∀ i, LocallyOfFiniteType (P.G i).hom)

include hX hG in
/-- **Membership of every `D_I` in the locally-finite-type domain**, from LFT factors only. -/
theorem lftF_hD {n : ℕ} (J : Fin n → ℕ) : lftC (diagN P J) := fun s => lft_diagN_degree hX hG J s

include hX hG in
/-- **Membership of every `D_I^S` in the locally-finite-type domain**, from LFT factors only. -/
theorem lftF_hR {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : lftC (rigN P J S) :=
  fun s => lft_rigN_degree hX hG J S s

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
