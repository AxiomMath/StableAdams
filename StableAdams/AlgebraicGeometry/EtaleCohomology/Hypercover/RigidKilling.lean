module

public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.VerticalCoinduction
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.CoproductGluing
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochainNaturality
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.ConstantCoefficients
public import StableAdams.AlgebraicGeometry.Morphisms.LocallyConnected
public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.EdgeMap
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.IsHypercover
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Cofiltered
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.Etale
public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.CompBaseChange

@[expose] public section

/-!
# The vertical refinement of a simplicial scheme over `X`

* `vRef W k g = W ×_{E_k W_k} E_k U`, for a map `g : U ⟶ W_k` of `Sch/X`: the vertical
  refinement, with projection `vRefπ W k g` to `W`. **`isRelPHyper_vRef`**: it is a relative
  étale-surjective hypercovering of `W` if `g` is étale and surjective (`isRelPHyper_vE_map`).
* `vRefCol`, `vRefCol_comp`: in degree `k` the projection factors through `g`.
-/

noncomputable section

universe w' u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology AlgebraicGeometry Abelian
open StableAdams.EtaleHomotopyType.PathPullback

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {X : Scheme.{u}}

/-! ### The vertical refinement in `Sch/X` -/

section vRef

variable (W : SimplicialObject (Over X)) (k : ℕ) {U : Over X} (g : U ⟶ W.obj (op ⦋k⦌))

/-- **The vertical refinement** `W ×_{E_k W_k} E_k U`. -/
abbrev vRef : SimplicialObject (Over X) := pullback ((vAdj k).unit.app W) ((vE k).map g)

/-- The projection `vRef W k g ⟶ W`. -/
abbrev vRefπ : vRef W k g ⟶ W := pullback.fst _ _

/-- **The vertical refinement is a relative étale-surjective hypercovering.** -/
theorem isRelPHyper_vRef (hg : etSurj X g) : IsRelPHyper (vRefπ W k g) (etSurj X) :=
  isRelPHyper_of_isPullback (IsPullback.of_hasPullback _ _).flip (etSurj X)
    (isRelPHyper_vE_map (k := k) (g := g) (P := etSurj X) hg)

/-- The degree-`k` map `vRef_k ⟶ U`. -/
def vRefCol : (vRef W k g).obj (op ⦋k⦌) ⟶ U :=
  (pullback.snd ((vAdj k).unit.app W) ((vE k).map g)).app (op ⦋k⦌) ≫ vπ U (op ⦋k⦌) (𝟙 _)

/-- **In degree `k` the refinement factors through `g`.** -/
theorem vRefCol_comp : vRefCol W k g ≫ g = (vRefπ W k g).app (op ⦋k⦌) := by
  have hc := congr_app (pullback.condition (f := (vAdj k).unit.app W) (g := (vE k).map g)) (op ⦋k⦌)
  rw [NatTrans.comp_app, NatTrans.comp_app] at hc
  rw [vRefCol, Category.assoc, ← vE_map_app_π, ← Category.assoc, ← hc, Category.assoc,
    vAdj_unit_π, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

end vRef

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))

variable [IsLocallyNoetherian X]

variable [HasExt.{w'} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

end SheafCech

end StableAdams.EtaleHomotopyType
