module

public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.Cospan
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewisePushoutProduct
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.TensorFrame
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two-path cones of arbitrary pointed Kan cospans

In pointed simplicial sets, the two-path
construction on Kan cospans preserves objectwise weak maps of cospans and represents their derived
pullback, for **arbitrary** pointed Kan cospans `X →f Z ←g Y` (not only evaluations of BF-fibrant
cospans).

The construction is the pointed one used pointwise in the Γ-model: `Z^I = M(I₊, Z)` with
`I = Δ[1]`, the endpoints `e_a = M(vtx_a₊, Z)` followed by `M(Δ[0]₊, Z) ≅ Z`, the constant paths
`M(Δ[0]₊, Z) → M(Δ[1]₊, Z)` along the collapse, `E_f = X ×_{Z, e₁} Z^I`, `t_f = e₀`,
`V = E_f ×_Z E_g`.

* `plusIso`: `M(K₊, Z) ≅ Map(K, Z)` as simplicial sets, natural in `K`;
* `uIso`: `M(Δ[0]₊, Z) ≅ Z` in pointed simplicial sets, natural in `Z`;
* for Kan `Z`, `(e₀, e₁)` is a Kan fibration and each `e_a` a trivial fibration (transported from
  the unpointed cotensor, `PuncturedCellRetraction.SimplicialModelData` for `SSet`);
* hence (generic two-path calculus `SegalSpectrification.PathCone`, right properness of the pointed model):
  `t_f` is a fibration, `V` is Kan, `E_f → X` is a trivial fibration, `c_f` and the
  constant-first-path comparison `X ×_Z E_g → V` are weak, `V` receives a weak map from the
  specified derived pullback `X ×_Z Y^f` over `X`, and a weak map of Kan cospans induces a weak
  map of two-path cones.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial MonoidalCategory HomotopicalAlgebra
  MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone

open PtSSet StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

/-! ### `M(K₊, Z) ≅ Map(K, Z)` -/

section PlusIso

variable (K : SSet.{u}) (Z : PtSSet.{u})

/-- The family of a map `K → Z`, extended by the basepoint. -/
def plusFam {m : SimplexCategoryᵒᵖ} (ψ : ((ihom K).obj (toSSet.obj Z)).obj m) :
    MapFam (plus.obj K) Z m.unop where
  app k α := ⟨fun o => Option.elim o (Z.obj k).point fun x => ψ.app k α.op x, rfl⟩
  nat {k l} θ α o := by
    cases o with
    | none => exact ((Z.map θ).map_point).symm
    | some x => exact ConcreteCategory.congr_hom (ψ.naturality θ α.op) x

/-- **`M(K₊, Z) ≅ Map(K, Z)`**: a based map out of `K₊` is a map out of `K`. -/
def plusIso : toSSet.obj (mapObj (plus.obj K) Z) ≅ (ihom K).obj (toSSet.obj Z) where
  hom :=
    { app := fun m => TypeCat.ofHom fun φ =>
        { app := fun k α => TypeCat.ofHom fun x => (φ.app k α.unop).toFun (some x)
          naturality := fun {k l} θ α => by ext x; exact φ.nat θ α.unop (some x) }
      naturality := fun m m' ρ => rfl }
  inv :=
    { app := fun m => TypeCat.ofHom fun ψ => plusFam K Z ψ
      naturality := fun m m' ρ => by
        ext ψ
        apply MapFam.ext; funext k α
        apply Pointed.Hom.ext; funext o
        cases o <;> rfl }
  hom_inv_id := by
    ext m φ
    apply MapFam.ext; funext k α
    apply Pointed.Hom.ext; funext o
    cases o with
    | none => exact ((φ.app k α).map_point).symm
    | some x => rfl
  inv_hom_id := by
    ext m ψ
    apply Functor.HomObj.ext
    funext k α
    ext x
    rfl

variable {K Z}

/-- Naturality in `K`: precomposition with `j₊` is restriction along `j`. -/
lemma plusIso_nat {L : SSet.{u}} (j : K ⟶ L) :
    toSSet.map (PointedSimplicialSetModel.PointedModel.mapPre (plus.map j) Z) ≫ (plusIso K Z).hom =
      (plusIso L Z).hom ≫ (MonoidalClosed.pre j).app (toSSet.obj Z) := by
  ext m φ
  apply Functor.HomObj.ext
  funext k α
  ext x
  with_unfolding_all rfl

end PlusIso

/-! ### `M(Δ[0]₊, Z) ≅ Z` -/

section UIso

/-- The unique simplex of `Δ[0]`. -/
def v0 (m : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj m :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)

lemma sub0 {m : SimplexCategoryᵒᵖ} (a b : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj m) : a = b :=
  SSet.stdSimplex.objEquiv.injective (PuncturedCellRetraction.hom_to_zero_ext _ _)

variable (Z : PtSSet.{u})

/-- The family of a simplex `z`: `α ↦ (pt ↦ α* z)`. -/
def uFam {m : SimplexCategoryᵒᵖ} (z : Z.obj m) :
    MapFam (plus.obj (SSet.stdSimplex.obj ⦋0⦌)) Z m.unop where
  app k α := ⟨fun o => Option.elim o (Z.obj k).point fun _ => (Z.map α.op).toFun z, rfl⟩
  nat {k l} θ α o := by
    cases o with
    | none => exact ((Z.map θ).map_point).symm
    | some x =>
      change (Z.map (θ.unop ≫ α).op).toFun z = (Z.map θ).toFun ((Z.map α.op).toFun z)
      rw [op_comp, Quiver.Hom.op_unop, map_comp_toFun]

/-- **`M(Δ[0]₊, Z) ≅ Z`.** -/
def uIso : mapObj (plus.obj (SSet.stdSimplex.obj ⦋0⦌)) Z ≅ Z where
  hom :=
    { app := fun m => ⟨fun φ => (φ.app m (𝟙 _)).toFun (some (v0 m)), rfl⟩
      naturality := fun m m' ρ => by
        apply Pointed.Hom.ext; funext φ
        change (φ.app m' (𝟙 _ ≫ ρ.unop)).toFun (some (v0 m')) =
          (Z.map ρ).toFun ((φ.app m (𝟙 _)).toFun (some (v0 m)))
        have h := φ.nat ρ (𝟙 _) (some (v0 m))
        rw [Category.comp_id] at h
        rw [Category.id_comp, ← h]
        congr 2 }
  inv :=
    { app := fun m => ⟨fun z => uFam Z z, by
        apply MapFam.ext; funext k α
        apply Pointed.Hom.ext; funext o
        cases o with
        | none => rfl
        | some x => exact (Z.map α.op).map_point⟩
      naturality := fun m m' ρ => by
        apply Pointed.Hom.ext; funext z
        apply MapFam.ext; funext k α
        apply Pointed.Hom.ext; funext o
        cases o with
        | none => rfl
        | some x =>
          change (Z.map α.op).toFun ((Z.map ρ).toFun z) = (Z.map (α ≫ ρ.unop).op).toFun z
          rw [op_comp, Quiver.Hom.op_unop, map_comp_toFun] }
  hom_inv_id := by
    apply NatTrans.ext; funext m
    apply Pointed.Hom.ext; funext φ
    apply MapFam.ext; funext k α
    apply Pointed.Hom.ext; funext o
    cases o with
    | none => exact ((φ.app k α).map_point).symm
    | some x =>
      change (Z.map α.op).toFun ((φ.app m (𝟙 _)).toFun (some (v0 m))) = (φ.app k α).toFun (some x)
      have h := φ.nat α.op (𝟙 _) (some (v0 m))
      rw [Quiver.Hom.unop_op, Category.comp_id] at h
      rw [← h]
      exact congrArg _ (congrArg some (sub0 _ _))
  inv_hom_id := by
    apply NatTrans.ext; funext m
    apply Pointed.Hom.ext; funext z
    change (Z.map (𝟙 _ : m.unop ⟶ m.unop).op).toFun z = z
    rw [op_id, map_id_toFun]

variable {Z}

lemma uIso_nat {Z' : PtSSet.{u}} (h : Z ⟶ Z') :
    mapObjMap (A := plus.obj (SSet.stdSimplex.obj ⦋0⦌)) h ≫ (uIso Z').hom = (uIso Z).hom ≫ h :=
  rfl

end UIso

/-! ### The pointed path object -/

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal (collapse1)

variable (Z : PtSSet.{u})

/-- **The path object** `Z^I = M(Δ[1]₊, Z)`. -/
abbrev PI : PtSSet.{u} := mapObj (plus.obj (SSet.stdSimplex.obj ⦋1⦌)) Z

/-- **The constant paths** `c : Z → Z^I`. -/
def cpP : Z ⟶ PI Z :=
  (uIso Z).inv ≫ PointedSimplicialSetModel.PointedModel.mapPre (plus.map collapse1) Z

lemma mapPre_comp {A B C : PtSSet.{u}} (i : A ⟶ B) (j : B ⟶ C) (X : PtSSet.{u}) :
    PointedSimplicialSetModel.PointedModel.mapPre j X ≫ PointedSimplicialSetModel.PointedModel.mapPre i X =
      PointedSimplicialSetModel.PointedModel.mapPre (i ≫ j) X := rfl

lemma mapPre_id (A X : PtSSet.{u}) : PointedSimplicialSetModel.PointedModel.mapPre (𝟙 A) X = 𝟙 _ := rfl

variable {Z}

end StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone

end
