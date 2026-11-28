module

public import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.JHomotopyNatIso
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Categorical equivalences induce equivalences of `h₂`

For quasicategories `X, Y` and `f : X → Y` with `JInv.IsCatEquivJ f` (for every quasicategory `D`,
`f^* : D^Y → D^X` has an inverse up to actual `J`-homotopy), take `D = X` and `D = Y`:

* the vertex `s = g'(1_X)` of `X^Y` and the `J`-path `g'(f^*(1)) ⇝ 1` in `X^X` give
  `hMap (f ≫ s) ≅ hMap (𝟙 X)` (`jIso`, through the uncurried path `unc`);
* the three `J`-paths `g''(f^*(sf)) ⇝ sf`, `g''(f^* (sf)) ⇝ g''(f^* 1)` (the first path postcomposed
  with `f`, then `g''`) and `g''(f^* 1) ⇝ 1` in `Y^Y` give `hMap (s ≫ f) ≅ hMap (𝟙 Y)`.

Hence **`h2_isEquivalence`**: `hMap f : h₂X ⥤ h₂Y` is an equivalence of categories (so full, faithful
and essentially surjective).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat

/-! ### Vertices of `Fun K L` and uncurried `J`-paths -/

section Fun

variable {K L : SSet.{u}}

lemma Δ0_eq {U : SimplexCategoryᵒᵖ} (a b : (Δ[0] : SSet.{u}).obj U) : a = b :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

lemma const_app0 {A B : SSet.{u}} (v : B _⦋0⦌) (a : A _⦋0⦌) : (SSet.const v : A ⟶ B).app _ a = v := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _, op_id,
    Functor.map_id_apply]

/-- The vertex of `Δ[0]`. -/
abbrev pt0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

/-- The map `K → L` underlying a vertex `Φ : K × Δ[0] → L` of `Fun K L`. -/
def und (Φ : (Fun K L) _⦋0⦌) : K ⟶ L := lift (𝟙 K) (SSet.const pt0) ≫ (Φ : K ⊗ Δ[0] ⟶ L)

/-- The vertex `f ∘ pr₁` of `Fun K L`. -/
def vtxF (f : K ⟶ L) : (Fun K L) _⦋0⦌ := (fst K (Δ[0] : SSet.{u}) ≫ f : K ⊗ Δ[0] ⟶ L)

lemma und_vtxF (f : K ⟶ L) : und (vtxF f) = f := by
  unfold und vtxF
  rw [lift_fst_assoc, Category.id_comp]

lemma und_pre {D : SSet.{u}} (f : K ⟶ L) (Φ : (Fun L D) _⦋0⦌) :
    und ((JInv.pre D f).app _ Φ) = f ≫ und Φ := by
  let Φ' : L ⊗ Δ[0] ⟶ D := Φ
  change lift (𝟙 K) (SSet.const pt0) ≫ (f ▷ _) ≫ Φ' = f ≫ lift (𝟙 L) (SSet.const pt0) ≫ Φ'
  rw [← Category.assoc, ← Category.assoc]
  congr 1

lemma und_post {D : SSet.{u}} (φ : L ⟶ D) (Φ : (Fun K L) _⦋0⦌) :
    und ((JInv.post φ K).app _ Φ) = und Φ ≫ φ := by
  let Φ' : K ⊗ Δ[0] ⟶ L := Φ
  change lift (𝟙 K) (SSet.const pt0) ≫ (Φ' ≫ φ) = (lift (𝟙 K) (SSet.const pt0) ≫ Φ') ≫ φ
  rw [Category.assoc]

/-- **Evaluation** `ev : L^K × K → L`, `(Φ, x) ↦ Φ(x, ι)`. -/
def evF : Fun K L ⊗ K ⟶ L where
  app U := ↾fun p => (p.1 : K ⊗ SSet.stdSimplex.obj U.unop ⟶ L).app U
    ((p.2, ProductCone.idS U) : (K ⊗ SSet.stdSimplex.obj U.unop : SSet.{u}).obj U)
  naturality {U V} θ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨φ, c⟩ := p
    let φ' : K ⊗ SSet.stdSimplex.obj U.unop ⟶ L := φ
    exact (NatTrans.naturality_apply φ' θ
      ((c, ProductCone.idS U) : (K ⊗ SSet.stdSimplex.obj U.unop : SSet.{u}).obj U))

/-- The uncurried `J`-path `K × J → L` of `c : J → L^K`. -/
def unc (c : J.{u} ⟶ Fun K L) : K ⊗ J.{u} ⟶ L := lift (snd _ _ ≫ c) (fst _ _) ≫ evF

lemma unc_end (c : J.{u} ⟶ Fun K L) (v : J.{u} _⦋0⦌) :
    lift (𝟙 K) (SSet.const v) ≫ unc c = und (c.app _ v) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h1 : c.app U ((SSet.const v : K ⟶ J).app U x) =
      (Fun K L).map (U.unop.const ⦋0⦌ 0).op (c.app _ v) := NatTrans.naturality_apply c _ v
  change (evF : Fun K L ⊗ K ⟶ L).app U (c.app U ((SSet.const v : K ⟶ J).app U x), x) = _
  rw [h1]
  change (c.app _ v : K ⊗ Δ[0] ⟶ L).app U
      (x, (SSet.stdSimplex.map (U.unop.const ⦋0⦌ 0)).app U (ProductCone.idS U)) =
    (c.app _ v : K ⊗ Δ[0] ⟶ L).app U (x, (SSet.const pt0 : K ⟶ Δ[0]).app U x)
  rw [Δ0_eq ((SSet.stdSimplex.map (U.unop.const ⦋0⦌ 0)).app U (ProductCone.idS U))
    ((SSet.const pt0 : K ⟶ Δ[0]).app U x)]

/-- The `J`-path through a vertex of a `J`-homotopy of maps of simplicial sets. -/
lemma Hpt {M N : SSet.{u}} (H : M ⊗ J.{u} ⟶ N) (v : M _⦋0⦌) (i : Fin 2) (g : M ⟶ N)
    (h : lift (𝟙 M) (SSet.const (jVertex i)) ≫ H = g) :
    (lift (SSet.const v) (𝟙 J.{u}) ≫ H).app _ (jVertex i) = g.app _ v := by
  have := congrArg (fun m => m.app (op ⦋0⦌) v) h
  rw [← this]
  change H.app _ ((SSet.const v : J.{u} ⟶ M).app _ (jVertex i), jVertex i) =
    H.app _ (v, (SSet.const (jVertex i) : M ⟶ J.{u}).app _ v)
  rw [const_app0, const_app0]

variable [K.Quasicategory] [L.Quasicategory]

/-- **The natural isomorphism of a `J`-path** `c : J → L^K` from `Φ₀` to `Φ₁`. -/
def pathIso (c : J.{u} ⟶ Fun K L) (Φ₀ Φ₁ : (Fun K L) _⦋0⦌) (h₀ : c.app _ (jVertex 0) = Φ₀)
    (h₁ : c.app _ (jVertex 1) = Φ₁) : hMap (und Φ₀) ≅ hMap (und Φ₁) :=
  jIso ⟨unc c, by rw [unc_end, h₀], by rw [unc_end, h₁]⟩

end Fun

/-! ### Functoriality of `hMap` up to isomorphism -/

section HMap

variable {X Y Z : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]

/-- `hMap (𝟙 X) ≅ 𝟭`. -/
def hMapId (X : SSet.{u}) [X.Quasicategory] : hMap (𝟙 X) ≅ 𝟭 (h2 X) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {A B} φ => by
    obtain ⟨f, rfl⟩ := cls_surjective (x := A.pt) (y := B.pt) φ
    change cls (f.map (𝟙 X)) ≫ 𝟙 _ = 𝟙 _ ≫ cls f
    rw [Category.comp_id, Category.id_comp]
    rfl)

/-- `hMap (f ≫ g) ≅ hMap f ⋙ hMap g`. -/
def hMapComp (f : X ⟶ Y) (g : Y ⟶ Z) : hMap (f ≫ g) ≅ hMap f ⋙ hMap g :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {A B} φ => by
    obtain ⟨e, rfl⟩ := cls_surjective (x := A.pt) (y := B.pt) φ
    change cls (e.map (f ≫ g)) ≫ 𝟙 _ = 𝟙 _ ≫ cls ((e.map f).map g)
    rw [Category.comp_id, Category.id_comp]
    rfl)

end HMap

/-! ### The equivalence -/

section Equiv

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)

/-- **A categorical equivalence induces an equivalence `h₂X ≌ h₂Y`.** -/
theorem h2_isEquivalence (hf : JInv.IsCatEquivJ f) : (hMap f).IsEquivalence := by
  obtain ⟨g₁, ⟨_A₁⟩, ⟨B₁⟩⟩ := hf X
  obtain ⟨g₂, ⟨A₂⟩, ⟨_B₂⟩⟩ := hf Y
  let Φs : (Fun Y X) _⦋0⦌ := g₁.app _ (vtxF (𝟙 X))
  let s : Y ⟶ X := und Φs
  -- the unit: the `J`-path `f^*(Φs) ⇝ 1` in `X^X`
  let c₁ : J.{u} ⟶ Fun X X := lift (SSet.const (vtxF (𝟙 X))) (𝟙 J.{u}) ≫ B₁.H
  have c₁0 : c₁.app _ (jVertex 0) = (JInv.pre X f).app _ Φs := Hpt B₁.H _ 0 _ B₁.h₀
  have c₁1 : c₁.app _ (jVertex 1) = vtxF (𝟙 X) := Hpt B₁.H _ 1 _ B₁.h₁
  let η' : hMap (f ≫ s) ≅ hMap (𝟙 X) :=
    eqToIso (congrArg hMap (und_pre f Φs)).symm ≪≫ pathIso c₁ _ _ c₁0 c₁1 ≪≫
      eqToIso (congrArg hMap (und_vtxF (𝟙 X)))
  -- the counit
  let Ψ : (Fun Y Y) _⦋0⦌ := (JInv.post f Y).app _ Φs
  have hΨ : und Ψ = s ≫ f := und_post f Φs
  let pa := pathIso (lift (SSet.const Ψ) (𝟙 J.{u}) ≫ A₂.H) (g₂.app _ ((JInv.pre Y f).app _ Ψ)) Ψ
    (Hpt A₂.H _ 0 _ A₂.h₀) (Hpt A₂.H _ 1 _ A₂.h₁)
  let pb := pathIso (c₁ ≫ JInv.post f X ≫ g₂) (g₂.app _ ((JInv.pre Y f).app _ Ψ))
    (g₂.app _ ((JInv.pre Y f).app _ (vtxF (𝟙 Y))))
    (by
      change g₂.app _ ((JInv.post f X).app _ (c₁.app _ (jVertex 0))) = _
      rw [c₁0]
      congr 1)
    (by
      change g₂.app _ ((JInv.post f X).app _ (c₁.app _ (jVertex 1))) = _
      rw [c₁1]
      congr 1)
  let pc := pathIso (lift (SSet.const (vtxF (𝟙 Y))) (𝟙 J.{u}) ≫ A₂.H)
    (g₂.app _ ((JInv.pre Y f).app _ (vtxF (𝟙 Y)))) (vtxF (𝟙 Y))
    (Hpt A₂.H _ 0 _ A₂.h₀) (Hpt A₂.H _ 1 _ A₂.h₁)
  let ε' : hMap (s ≫ f) ≅ hMap (𝟙 Y) :=
    eqToIso (congrArg hMap hΨ).symm ≪≫ pa.symm ≪≫ pb ≪≫ pc ≪≫ eqToIso (congrArg hMap (und_vtxF (𝟙 Y)))
  exact (CategoryTheory.Equivalence.mk (hMap f) (hMap s) ((hMapId X).symm ≪≫ η'.symm ≪≫ hMapComp f s)
    ((hMapComp s f).symm ≪≫ ε' ≪≫ hMapId Y)).isEquivalence_functor

end Equiv

end StableAdams.PicardFundamentalGroup
