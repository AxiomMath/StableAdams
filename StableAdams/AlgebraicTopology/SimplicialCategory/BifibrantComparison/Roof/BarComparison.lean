module

public import StableAdams.AlgebraicTopology.BarConstruction.MixedVariance.SimplicialFamily
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The natural mixed-variance nerve comparison for roofs

For a simplicial category `C : Type u` with
`Category.{v}`, classes `TF, TC` and objects `X, Y`, the categories `S_X`, `T_Y` and the bifunctors
`K_q(U, V) = 𝓜(U, V)_q` of `StrictSequentialSpectrumModel.RoofConv`, made small in the larger universe `max u v` as in
`MixedVarianceBarComparison.ResBar`: `S = ULiftHom S_X`,
`T = ULiftHom T_Y`, `Kl q = K_q` lifted to `Type (max u v)` (`Kl`, `Kfam`, the simplicial family of
bifunctors over the fixed `S, T`, acting by the simplicial operators of `C`).

* `roofIso q : N Z_q(X, Y) ≅ N Z(Kl q)`: the roof category is literally the mixed-variance category
  `Z(K_q)` (`MonadicBarRectification.MixedZ.ZObj`) — a roof arrow `(a, b)` with `b f = f' a` is exactly an arrow with
  `K(1, b) f = K(a, 1) f'`, every vertical arrow keeping its direction; `NZiso`: these isomorphisms
  form an isomorphism of bisimplicial sets `N Z_•(X, Y) ≅ (q ↦ N Z(Kl q))`, natural in every
  simplicial operator in `q`;
* composing with the natural zigzag of `MixedVarianceBarComparison.MixedData` (`z₁, …, z₁₀`) applied to the family
  `Xfam = (q ↦ (S, T, Kl q))` gives the natural zigzag of bisimplicial sets between `N Z_•(X, Y)`
  and `q ↦ 𝖻(Sᵒᵖ × T, Kl q)`, every map levelwise weak, with weak diagonals; naturality in maps
  of coefficient bifunctors and in changes of `S, T` (endpoint maps inducing fraction-category
  functors) is the naturality of `z₁, …, z₁₀` on `MData`; constant-parameter maps are the operators
  `[q] → [0]`, so they commute with the zigzag;
* `z_compat`: after the `q` diagonal, the repeated identity-roof map `z` is, through `NZiso`,
  exactly the coefficient inclusion at the identity pair `(1_X, 1_Y)` (`diagSec 0`), and the strict
  common-section diagrams of `MixedVarianceBarComparison.MixedData.mixed_family_diagonal_sections` (constant
  homotopies) carry it along the zigzag to the bar coefficient inclusion (`diagSec 10`).
-/

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.RoofBar

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedZ
  StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (TF TC : MorphismProperty C)
  (X Y : C)

/-- `S = S_X`, small in `max u v`. -/
abbrev Sb : Type (max u v) := ULiftHom.{max u v} (SX TF X)

/-- `T = T_Y`, small in `max u v`. -/
abbrev Tb : Type (max u v) := ULiftHom.{max u v} (TY TC Y)

/-- `K_q`, lifted to `Type (max u v)` over the small models. -/
noncomputable def Kl (q : ℕ) : (Sb TF X)ᵒᵖ × Tb TC Y ⥤ Type (max u v) :=
  (ULiftHom.down.op.prod ULiftHom.down) ⋙ K TF TC X Y q ⋙ uliftFunctor.{u, v}

lemma Kl_map_apply {q : ℕ} {P P' : (Sb TF X)ᵒᵖ × Tb TC Y} (m : P ⟶ P')
    (x : (Kl TF TC X Y q).obj P) :
    ((Kl TF TC X Y q).map m x).down =
      (degF (C := C) q).map (m.1.unop.down.hom.left) ≫ x.down ≫
        (degF (C := C) q).map m.2.down.hom.right := rfl

/-- **The simplicial family of bifunctors** `q ↦ Kl q`, acting by the operators `θ^*`. -/
noncomputable def Kfam : SimplexCategoryᵒᵖ ⥤ ((Sb TF X)ᵒᵖ × Tb TC Y ⥤ Type (max u v)) where
  obj k := Kl TF TC X Y k.unop.len
  map {k k'} θ :=
    { app := fun P => TypeCat.ofHom fun x => ULift.up ((opF θ.unop).map x.down)
      naturality := fun P P' m => by
        ext x
        apply ULift.ext
        change (opF θ.unop).map ((degF (C := C) _).map _ ≫ x.down ≫ (degF (C := C) _).map _) =
          (degF (C := C) _).map _ ≫ (opF θ.unop).map x.down ≫ (degF (C := C) _).map _
        simp only [CategoryTheory.Functor.map_comp, opF_degF_map]
        erw [CategoryTheory.Functor.map_comp, opF_degF_map]
        try rfl }
  map_id k := by
    ext P x
    apply ULift.ext
    change (sHom (C := C) _ _).map (𝟙 _) x.down = x.down
    exact Functor.map_id_apply _ _ _
  map_comp {k k' k''} θ θ' := by
    ext P x
    apply ULift.ext
    change (sHom (C := C) _ _).map (θ'.unop ≫ θ.unop).op x.down =
      (sHom (C := C) _ _).map θ'.unop.op ((sHom (C := C) _ _).map θ.unop.op x.down)
    exact Functor.map_comp_apply _ _ _ _

/-- The family of mixed data `q ↦ (S, T, Kl q)`. -/
noncomputable abbrev Xfam : SimplexCategoryᵒᵖ ⥤ MData.{max u v} :=
  Kfam TF TC X Y ⋙ ofK (Sb TF X) (Tb TC Y)

/-! ### Roofs are the mixed-variance category -/

section Iso

variable {TF TC X Y} (q : ℕ)

/-- Roofs as objects of `Z(Kl q)`. -/
noncomputable def toZ : Roof TF TC X Y q ⥤ ZObj (Kl TF TC X Y q) where
  obj r := ⟨ULiftHom.objUp r.U, ULiftHom.objUp r.V, ULift.up r.f⟩
  map {r r'} m := ⟨ULift.up m.a, ULift.up m.b, by
    apply ULift.ext
    change (degF (C := C) q).map (𝟙 _) ≫ r.f ≫ (degF (C := C) q).map m.b.hom.right =
      (degF (C := C) q).map m.a.hom.left ≫ r'.f ≫ (degF (C := C) q).map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
    exact m.w.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Objects of `Z(Kl q)` as roofs. -/
noncomputable def ofZ : ZObj (Kl TF TC X Y q) ⥤ Roof TF TC X Y q where
  obj P := ⟨ULiftHom.objDown P.s, ULiftHom.objDown P.t, P.x.down⟩
  map {P Q} g := ⟨g.a.down, g.b.down, by
    have h := congrArg ULift.down (g : ZHom P Q).w
    change (degF (C := C) q).map (𝟙 _) ≫ P.x.down ≫ (degF (C := C) q).map g.b.down.hom.right =
      (degF (C := C) q).map g.a.down.hom.left ≫ Q.x.down ≫ (degF (C := C) q).map (𝟙 _) at h
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
    erw [Category.comp_id] at h
    exact h.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **`N Z_q(X, Y) ≅ N Z(K_q)`.** -/
noncomputable def roofIso : nerve (Roof TF TC X Y q) ≅ nerve (ZObj (Kl TF TC X Y q)) :=
  NatIso.ofComponents (fun n =>
    { hom := TypeCat.ofHom fun c => c ⋙ toZ q
      inv := TypeCat.ofHom fun c => c ⋙ ofZ q
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

end Iso

/-- **The isomorphism of bisimplicial sets** `N Z_•(X, Y) ≅ (q ↦ N Z(Kl q))`, natural in every
simplicial operator in `q`. -/
noncomputable def NZiso : NZ TF TC X Y ≅ Xfam TF TC X Y ⋙ n₁.{max u v} :=
  NatIso.ofComponents (fun k => roofIso k.unop.len) (fun _ => rfl)

/-! ### The identity pair and `z` -/

section Z

variable [TF.ContainsIdentities] [TC.ContainsIdentities]

/-- The identity pair `(1_X, 1_Y)` in the small models. -/
abbrev s₀ : Sb TF X := ULiftHom.objUp (SX.one X)
abbrev t₀ : Tb TC Y := ULiftHom.objUp (TY.one Y)

/-- `𝓜(X, Y) = (q ↦ K_q(1_X, 1_Y))`. -/
noncomputable def coefIncl : (sHom X Y ⋙ uliftFunctor.{u, v}) ⟶
    Kfam TF TC X Y ⋙ (evaluation _ _).obj (op (s₀ TF X), t₀ TC Y) where
  app k := TypeCat.ofHom fun x => x
  naturality _ _ _ := rfl

lemma coefIncl_isIso : IsIso (coefIncl TF TC X Y) := by
  refine ⟨⟨{ app := fun k => TypeCat.ofHom fun x => x, naturality := fun _ _ _ => rfl }, ?_, ?_⟩⟩
  · rfl
  · rfl

/-- **The repeated identity-roof map `z` is the coefficient inclusion at the identity pair.** -/
theorem z_compat :
    zMap TF TC X Y ≫ Bisimplicial.diag.map (NZiso TF TC X Y).hom =
      coefIncl TF TC X Y ≫ diagSec (Sb TF X) (Tb TC Y) (s₀ TF X) (t₀ TC Y) (Kfam TF TC X Y) 0 := by
  ext k x
  rfl

end Z

/-- The natural zigzag between `N Z_•(X, Y)` and
`q ↦ 𝖻(Sᵒᵖ × T, K_q)`: the isomorphism `NZiso` (natural in every simplicial operator in `q`)
followed by the maps of bisimplicial sets `Xfam ◁ zᵢ` (natural in all changes of coefficient
data, `zᵢ` being natural transformations on `MData`); every map is levelwise weak and has weak
diagonal; after the diagonal, `z` is the coefficient inclusion at the identity pair and the strict
common sections carry it through the zigzag to the bar coefficient inclusion. -/
theorem mixed_variance_roof_bar_comparison [TF.ContainsIdentities] [TC.ContainsIdentities] :
    -- the roof category is `Z(K_q)`, naturally in `q`
    (∀ ⦃k k' : SimplexCategoryᵒᵖ⦄ (θ : k ⟶ k'),
      (NZ TF TC X Y).map θ ≫ (NZiso TF TC X Y).hom.app k' =
        (NZiso TF TC X Y).hom.app k ≫ (Xfam TF TC X Y ⋙ n₁).map θ) ∧
    -- every map of the zigzag is levelwise weak
    (∀ k : SimplexCategoryᵒᵖ,
      SSetW.IsWeakEquivalence ((z₁.{max u v}.app ((Xfam TF TC X Y).obj k))) ∧
      SSetW.IsWeakEquivalence ((z₂.{max u v}.app ((Xfam TF TC X Y).obj k))) ∧
      SSetW.IsWeakEquivalence ((z₃.{max u v}.app ((Xfam TF TC X Y).obj k))) ∧
      SSetW.IsWeakEquivalence ((z₄.{max u v}.app ((Xfam TF TC X Y).obj k))) ∧
      SSetW.IsWeakEquivalence ((z₅.{max u v}.app ((Xfam TF TC X Y).obj k))) ∧
      SSetW.IsWeakEquivalence ((z₆.{max u v}.app ((Xfam TF TC X Y).obj k))) ∧
      SSetW.IsWeakEquivalence ((z₇.{max u v}.app ((Xfam TF TC X Y).obj k))) ∧
      SSetW.IsWeakEquivalence ((z₈.{max u v}.app ((Xfam TF TC X Y).obj k))) ∧
      SSetW.IsWeakEquivalence ((z₉.{max u v}.app ((Xfam TF TC X Y).obj k))) ∧
      SSetW.IsWeakEquivalence ((z₁₀.{max u v}.app ((Xfam TF TC X Y).obj k)))) ∧
    -- and has weak diagonal
    (SSetW.IsWeakEquivalence (Bisimplicial.diag.map (NZiso TF TC X Y).hom) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₁)) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₂)) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₃)) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₄)) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₅)) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₆)) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₇)) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₈)) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₉)) ∧
      SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₁₀))) ∧
    -- `z` is the coefficient inclusion at the identity pair, carried strictly along the zigzag
    (zMap TF TC X Y ≫ Bisimplicial.diag.map (NZiso TF TC X Y).hom =
      coefIncl TF TC X Y ≫ diagSec (Sb TF X) (Tb TC Y) (s₀ TF X) (t₀ TC Y) (Kfam TF TC X Y) 0) ∧
    (diagSec (Sb TF X) (Tb TC Y) (s₀ TF X) (t₀ TC Y) (Kfam TF TC X Y) 0 ≫
        Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₁) =
      diagSec (Sb TF X) (Tb TC Y) (s₀ TF X) (t₀ TC Y) (Kfam TF TC X Y) 1) ∧
    (diagSec (Sb TF X) (Tb TC Y) (s₀ TF X) (t₀ TC Y) (Kfam TF TC X Y) 9 ≫
        Bisimplicial.diag.map (Functor.whiskerLeft (Xfam TF TC X Y) z₁₀) =
      diagSec (Sb TF X) (Tb TC Y) (s₀ TF X) (t₀ TC Y) (Kfam TF TC X Y) 10) := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀⟩ := mixed_family_diag_weak (Xfam TF TC X Y)
  have hs := mixed_family_diagonal_sections (Sb TF X) (Tb TC Y) (s₀ TF X) (t₀ TC Y)
    (Kfam TF TC X Y)
  refine ⟨fun _ _ θ => (NZiso TF TC X Y).hom.naturality θ, fun k => ?_, ⟨SSetW.isWeakEquivalence_of_isIso _, d₁, d₂, d₃, d₄, d₅,
    d₆, d₇, d₈, d₉, d₁₀⟩, z_compat TF TC X Y, hs.1, hs.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, -⟩ :=
    mixed_zigzag_natural_weak ((Xfam TF TC X Y).obj k)
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.RoofBar
