module

public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.WeakInvariance
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Categories of data for the mixed profunctor comparison

The data for naturality of the comparison under change of `S, T` with
compatible coefficient maps:

* `MData`: small `S`, `T` with a bifunctor `K : Sᵒᵖ × T ⥤ Type`; a morphism `(u, v, φ)` is a
  change of `S, T` with a compatible coefficient map `φ : K ⟶ (uᵒᵖ × v) ⋙ K'`;
* `CData`: a small index category `I` with `G : I ⥤ Cat`; morphisms `(v, ψ : G ⟶ v ⋙ G')`;
* `barMapV v α : 𝖡(I, F) ⟶ 𝖡(J, F')` for `α : F ⟶ v ⋙ F'`, `(σ, x) ↦ (v σ, α x)`, and the
  functors `barP P : CData ⥤ SSet`, `(I, G) ↦ 𝖻(I, P ∘ G)` for `P : Cat ⥤ SSet`, with
  `barNat η : barP P ⟶ barP Q` for `η : P ⟶ Q`.
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar

/-! ### Bifunctor data -/

/-- Small `S`, `T` with a bifunctor `K : Sᵒᵖ × T ⥤ Type`. -/
structure MData : Type (w + 1) where
  /-- the contravariant index -/
  S : Type w
  [catS : SmallCategory S]
  /-- the covariant index -/
  T : Type w
  [catT : SmallCategory T]
  /-- the bifunctor -/
  K : Sᵒᵖ × T ⥤ Type w

attribute [instance] MData.catS MData.catT

/-- A change of `S, T` with a compatible coefficient map. -/
@[ext]
structure MData.Hom (D D' : MData.{w}) where
  /-- change of `S` -/
  u : D.S ⥤ D'.S
  /-- change of `T` -/
  v : D.T ⥤ D'.T
  /-- the coefficient map -/
  φ : D.K ⟶ (u.op.prod v) ⋙ D'.K

instance : Category MData.{w} where
  Hom := MData.Hom
  id D := ⟨𝟭 _, 𝟭 _, 𝟙 D.K⟩
  comp f g := ⟨f.u ⋙ g.u, f.v ⋙ g.v, f.φ ≫ Functor.whiskerLeft (f.u.op.prod f.v) g.φ⟩
  id_comp f := by
    cases f
    exact MData.Hom.ext rfl rfl (heq_of_eq (by ext; simp))
  comp_id f := by
    cases f
    exact MData.Hom.ext rfl rfl (heq_of_eq (by ext; simp))
  assoc f g h := MData.Hom.ext rfl rfl (heq_of_eq (by ext; simp))

@[simp] lemma MData.id_u (D : MData.{w}) : (𝟙 D : MData.Hom D D).u = 𝟭 _ := rfl
@[simp] lemma MData.id_v (D : MData.{w}) : (𝟙 D : MData.Hom D D).v = 𝟭 _ := rfl
@[simp] lemma MData.comp_u {D D' D'' : MData.{w}} (f : D ⟶ D') (g : D' ⟶ D'') :
    (f ≫ g : MData.Hom D D'').u = (f : MData.Hom D D').u ⋙ (g : MData.Hom D' D'').u := rfl
@[simp] lemma MData.comp_v {D D' D'' : MData.{w}} (f : D ⟶ D') (g : D' ⟶ D'') :
    (f ≫ g : MData.Hom D D'').v = (f : MData.Hom D D').v ⋙ (g : MData.Hom D' D'').v := rfl

/-- Fixed `S, T`: the bifunctors as data, `K ↦ (S, T, K)`, `φ ↦ (𝟭, 𝟭, φ)`. -/
def ofK (S T : Type w) [SmallCategory S] [SmallCategory T] : (Sᵒᵖ × T ⥤ Type w) ⥤ MData.{w} where
  obj K := ⟨S, T, K⟩
  map φ := ⟨𝟭 _, 𝟭 _, φ⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Category-valued data -/

/-- A small `I` with `G : I ⥤ Cat`. -/
structure CData : Type (w + 1) where
  /-- the index -/
  I : Type w
  [cat : SmallCategory I]
  /-- the coefficients -/
  G : I ⥤ Cat.{w, w}

attribute [instance] CData.cat

/-- A change of index with a strict natural coefficient map. -/
@[ext]
structure CData.Hom (D D' : CData.{w}) where
  /-- change of index -/
  v : D.I ⥤ D'.I
  /-- the coefficient map -/
  ψ : D.G ⟶ v ⋙ D'.G

instance : Category CData.{w} where
  Hom := CData.Hom
  id D := ⟨𝟭 _, 𝟙 D.G⟩
  comp f g := ⟨f.v ⋙ g.v, f.ψ ≫ Functor.whiskerLeft f.v g.ψ⟩
  id_comp f := by
    cases f
    exact CData.Hom.ext rfl (heq_of_eq (by ext; simp))
  comp_id f := by
    cases f
    exact CData.Hom.ext rfl (heq_of_eq (by ext; simp))
  assoc f g h := CData.Hom.ext rfl (heq_of_eq (by ext; simp))

/-- Postcomposition with an endofunctor `R : Cat ⥤ Cat`. -/
def post (R : Cat.{w, w} ⥤ Cat.{w, w}) : CData.{w} ⥤ CData.{w} where
  obj D := ⟨D.I, D.G ⋙ R⟩
  map f := ⟨f.v, Functor.whiskerRight f.ψ R⟩
  map_id D := CData.Hom.ext rfl (heq_of_eq (by
    ext x; exact congrArg Cat.Hom.toFunctor (R.map_id (D.G.obj x))))
  map_comp f g := CData.Hom.ext rfl (heq_of_eq (by
    ext x; exact congrArg Cat.Hom.toFunctor (R.map_comp _ _)))

/-! ### Bars along a change of index -/

section BarV

variable {I J : Type w} [SmallCategory I] [SmallCategory J]

/-- **`𝖡(I, F) ⟶ 𝖡(J, F')`** along `v : I ⥤ J` and `α : F ⟶ v ⋙ F'`. -/
def barMapV (v : I ⥤ J) {F : I ⥤ SSet.{w}} {F' : J ⥤ SSet.{w}} (α : F ⟶ v ⋙ F') :
    bar F ⟶ bar F' where
  app n :=
    { app := fun m => TypeCat.ofHom fun x => ⟨x.1 ⋙ v, (α.app (x.1.obj 0)).app m x.2⟩
      naturality := fun m m' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact NatTrans.naturality_apply (α.app (x.1.obj 0)) θ x.2 }
  naturality n n' θ := by
    ext m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (α.app _).app m ((F.map (head x.1 θ.unop)).app m x.2) =
      (F'.map (v.map (head x.1 θ.unop))).app m ((α.app (x.1.obj 0)).app m x.2)
    exact congrArg (fun φ : F.obj (x.1.obj 0) ⟶ F'.obj (v.obj _) => (φ.app m) x.2)
      (α.naturality (head x.1 θ.unop))

end BarV

/-- `(I, G) ↦ 𝖻(I, P ∘ G)`, for `P : Cat ⥤ SSet`. -/
def barP (P : Cat.{w, w} ⥤ SSet.{w}) : CData.{w} ⥤ SSet.{w} where
  obj D := Bisimplicial.diag.obj (bar (D.G ⋙ P))
  map f := Bisimplicial.diag.map (barMapV f.v (F' := _ ⋙ P) (Functor.whiskerRight f.ψ P))
  map_id D := by
    rw [← Bisimplicial.diag.map_id]
    congr 1
    ext n m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (P.map (𝟙 (D.G.obj (x.1.obj 0)))).app m x.2 = x.2
    rw [P.map_id]; rfl
  map_comp f g := by
    rw [← Bisimplicial.diag.map_comp]
    congr 1
    ext n m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (P.map (_ ≫ _)).app m x.2 = _
    rw [P.map_comp]; rfl

/-- `η : P ⟶ Q` induces `barP P ⟶ barP Q`, `(σ, x) ↦ (σ, η x)`. -/
def barNat {P Q : Cat.{w, w} ⥤ SSet.{w}} (η : P ⟶ Q) : barP P ⟶ barP Q where
  app D := Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barMap (Functor.whiskerLeft D.G η))
  naturality D D' f := by
    change Bisimplicial.diag.map _ ≫ Bisimplicial.diag.map _ =
      Bisimplicial.diag.map _ ≫ Bisimplicial.diag.map _
    rw [← Bisimplicial.diag.map_comp, ← Bisimplicial.diag.map_comp]
    congr 1
    ext n m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (η.app _).app m ((P.map (f.ψ.app (x.1.obj 0))).app m x.2) =
      (Q.map (f.ψ.app (x.1.obj 0))).app m ((η.app _).app m x.2)
    exact congrArg (fun φ => φ.app m x.2) (η.naturality (f.ψ.app (x.1.obj 0)))

end StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData
