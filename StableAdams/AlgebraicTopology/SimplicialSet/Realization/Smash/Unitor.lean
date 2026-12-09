module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseMonoidal
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization–smash homeomorphism respects the unit

For the constant pointed simplicial set `S⁰ = {*, 1}`, the simplicial left unitor
`X ≅ S⁰ ∧ X`, `x ↦ [1, x]`, realizes under `realizationSmashHomeo` to the insertion
`x ↦ [(1, x)]` of `|X|` into `|S⁰| ∧ |X|`; consequently this insertion is a homeomorphism
`|X| ≃ₜ |S⁰| ∧ |X|`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

open RealizationPiZero ProdSimplex

namespace PtSSet

/-- The constant pointed simplicial set `S⁰`. -/
abbrev ptS0 : PtSSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PointedSmash.unit

/-- The non-basepoint vertex `Δ[0] ⟶ S⁰`. -/
def oneS0 : (Δ[0] : SSet.{u}) ⟶ toSSet.obj ptS0.{u} where
  app _ := TypeCat.ofHom fun _ => (⟨true⟩ : ULift.{u} Bool)
  naturality _ _ _ := rfl

/-- The non-basepoint point of `|S⁰|`. -/
noncomputable def realOne : |toSSet.obj ptS0.{u}| := SSet.toTop.map oneS0 (stdSimplexHomeo 0 default)

variable (X : PtSSet.{u})

/-- The simplicial left unitor `X ≅ S⁰ ∧ X`. -/
def unitorS0 : X ≅ smash ptS0 X where
  hom := { app := fun K => (PointedSmash.leftUnitor (X.obj K)).inv
           naturality := fun _ _ _ => rfl }
  inv := { app := fun K => (PointedSmash.leftUnitor (X.obj K)).hom
           naturality := fun _ _ θ => PointedSmash.hom_ext fun b x => by
             obtain ⟨b⟩ := b
             cases b
             · exact ((X.map θ).map_point).symm
             · rfl }
  hom_inv_id := NatTrans.ext <| funext fun K => (PointedSmash.leftUnitor (X.obj K)).inv_hom_id
  inv_hom_id := NatTrans.ext <| funext fun K => (PointedSmash.leftUnitor (X.obj K)).hom_inv_id

/-- `x ↦ (1, x)` on simplicial sets. -/
def unitPair : toSSet.obj X ⟶ toSSet.obj ptS0 ⊗ toSSet.obj X :=
  CartesianMonoidalCategory.lift (toStdZero _ ≫ oneS0) (𝟙 _)

lemma unitPair_smashQuot : unitPair X ≫ smashQuot ptS0 X = toSSet.map (unitorS0 X).hom := by
  ext K x
  change PointedSmash.mk (X := ptS0.{u}.obj K) (Y := X.obj K) ⟨true⟩ x =
    PointedSmash.mk (X := PointedSmash.unit) (Y := X.obj K) ⟨true⟩ x
  rfl

lemma toTop_const_one (z : |toSSet.obj X|) :
    SSet.toTop.map (toStdZero _ ≫ oneS0) z = realOne := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply]
  unfold realOne
  congr 1
  apply (stdSimplexHomeo 0).symm.injective
  exact Subsingleton.elim _ _

/-- **Realization respects the unit**: the unitor realizes to `x ↦ [(1, x)]`. -/
theorem realizationSmashHomeo_unitor (x : |toSSet.obj X|) :
    realizationSmashHomeo ptS0 X (SSet.toTop.map (toSSet.map (unitorS0 X).hom) x) =
      TopSmash.mk (show KSpace (|toSSet.obj ptS0| × |toSSet.obj X|) from (realOne, x)) := by
  have h : SSet.toTop.map (toSSet.map (unitorS0 X).hom) x =
      SSet.toTop.map (smashQuot ptS0 X) (SSet.toTop.map (unitPair X) x) := by
    change _ = (SSet.toTop.map (unitPair X) ≫ SSet.toTop.map (smashQuot ptS0 X)) x
    rw [← Functor.map_comp, unitPair_smashQuot]
  rw [h, realizationSmashHomeo_smashQuot]
  congr 1
  change (cgwhProductHomeo _ _ (SSet.toTop.map (unitPair X) x) : _ × _) = (realOne, x)
  rw [cgwhProductHomeo_apply]
  refine Prod.ext ?_ ?_
  · change (SSet.toTop.map (unitPair X) ≫ SSet.toTop.map (CartesianMonoidalCategory.fst _ _)) x = _
    rw [← Functor.map_comp]
    exact toTop_const_one X x
  · change (SSet.toTop.map (unitPair X) ≫ SSet.toTop.map (CartesianMonoidalCategory.snd _ _)) x = x
    rw [← Functor.map_comp]
    change SSet.toTop.map (𝟙 _) x = x
    rw [CategoryTheory.Functor.map_id]
    rfl

end PtSSet

end StableAdams.GammaSpaceHomotopyTheory
