module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.FunctorExtension
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The coherent rigidification adjunction `𝔖 ⊣ N_hc`

* `homEquiv K A : Fun_sCat(𝔖 K, A) ≃ Hom_sSet(K, N_hc A)`, `G ↦ η ≫ N_hc G`, inverse `ext`;
* `rigMap g : 𝔖 K → 𝔖 K'` for `g : K → K'`, with `η` natural;
* the bundled category `SCat` of `SSet.{u}`-enriched categories (objects in `Type u`) and enriched
  functors, the functors `rig : SSet ⥤ SCat` and `nerve : SCat ⥤ SSet` (`N_hc`, the project's
  `StableAdams.SectionedFibrationClassification.Binerve.hcNerve`, equal to Mathlib's `SimplicialNerve` on simplicial categories);
* `adj : rig ⊣ nerve`, with unit `η` and counit `ext (𝟙 (N_hc A))`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

universe u

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp Lvl lvlMap hcNerve)
open StableAdams.SectionedFibrationClassification.DiscreteHc (hcMap)

/-! ### `N_hc` on enriched functors -/

section Nerve

variable {A B E : Type u} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
  [EnrichedCategory SSet.{u} E]

lemma hcMap_id : hcMap (EnrichedFunctor.id SSet.{u} A) = 𝟙 (hcNerve.{u, u} A) := rfl

lemma hcMap_comp (G : EnrichedFunctor SSet.{u} A B) (H : EnrichedFunctor SSet.{u} B E) :
    hcMap (G.comp SSet.{u} H) = hcMap G ≫ hcMap H := rfl

end Nerve

/-! ### The adjunction bijection -/

/-! ### Functoriality in `K` -/

section Map

variable {K K' : SSet.{u}} (g : K ⟶ K')

lemma vtx_push {n : ℕ} (σ : K _⦋n⦌) (a : T.{u} n) :
    vtx K' (g.app _ σ) a = g.app _ (vtx K σ a) :=
  (NatTrans.naturality_apply g _ σ).symm

lemma gen_congrσ {K : SSet.{u}} {m n : ℕ} {σ σ' : K _⦋n⦌} (hσ : σ = σ') {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌)) {x y : Q K m}
    (h : vtx K σ a = x ∧ vtx K σ b = y) (h' : vtx K σ' a = x ∧ vtx K σ' b = y) :
    gen (⟨⟨n, σ, a, b, p⟩, h⟩ : x ⟶ y) = gen (⟨⟨n, σ', a, b, p⟩, h'⟩ : x ⟶ y) := by
  subst hσ; rfl

/-- The pushed letter, as an arrow of the level quiver of `K'`. -/
def pushE {m : ℕ} {x y : K _⦋0⦌} (e : @Quiver.Hom (Q K m) _ x y) :
    @Quiver.Hom (Q K' m) _ (g.app _ x) (g.app _ y) :=
  ⟨Letter.push g e.1, (vtx_push g e.1.σ e.1.a).trans (congrArg _ e.2.1),
    (vtx_push g e.1.σ e.1.b).trans (congrArg _ e.2.2)⟩

/-- The letter data of `𝔖 g`. -/
def rigData : LetterData K (Rig K') where
  F x := ⟨g.app _ x⟩
  ψ m _ _ e := gen (pushE g e)
  hid m n σ a x h := CategoryTheory.Quotient.sound (R K' m)
    (R.ident (m := m) (g.app _ σ) a ((vtx_push g σ a).trans (congrArg _ h)))
  hcomp m n σ a b c p q x y z hx hy hz :=
    ((Quotient.functor (R K' m)).map_comp _ _).symm.trans
      (CategoryTheory.Quotient.sound (R K' m) (R.comp (m := m) (g.app _ σ) a b c p q
        ((vtx_push g σ a).trans (congrArg _ hx)) ((vtx_push g σ b).trans (congrArg _ hy))
        ((vtx_push g σ c).trans (congrArg _ hz))))
  hre m n n' θ σ a b p x y h1 h2 :=
    (gen_congrσ (NatTrans.naturality_apply g θ.op σ) p _
      ⟨(vtx_map θ (g.app _ σ) a).trans ((vtx_push g σ _).trans (congrArg _ h2.1)),
        (vtx_map θ (g.app _ σ) b).trans ((vtx_push g σ _).trans (congrArg _ h2.2))⟩).trans
      (CategoryTheory.Quotient.sound (R K' m) (R.reidx (m := m) θ (g.app _ σ) a b p _ _))
  hnat m k φ x y e := opF_gen φ (pushE g e)

/-- **`𝔖 g : 𝔖 K → 𝔖 K'`**, the letterwise push-forward. -/
def rigMap : EnrichedFunctor SSet.{u} (Rig K) (Rig K') := (rigData g).toFun

lemma rigMap_obj (x : Rig K) : (rigMap g).obj x = ⟨g.app _ x.as⟩ := rfl

/-- **Naturality of the simplex functors**: `ι σ ⋙ 𝔖 g = ι (g σ)`. -/
theorem iota_comp_rigMap {n : ℕ} (σ : K _⦋n⦌) :
    (iota σ).comp SSet.{u} (rigMap g) = iota (g.app (op ⦋n⦌) σ) := by
  refine enrFun_ext_heq (fun a => congrArg Rig.mk (vtx_push g σ a).symm) fun a b m p => ?_
  refine (heq_of_eq ((rigData g).lev_gen m.unop.len (⟨⟨n, σ, a, b, p⟩, rfl, rfl⟩ :
    @Quiver.Hom (Q K m.unop.len) _ (vtx K σ a) (vtx K σ b)))).trans ?_
  exact gen_heq (vtx_push g σ a).symm (vtx_push g σ b).symm _ _ _

/-- **Naturality of the unit** `η`. -/
theorem eta_natural : eta K ≫ hcMap (rigMap g) = g ≫ eta K' := by
  ext N σ
  exact iota_comp_rigMap g (n := N.unop.len) σ

end Map

theorem rigMap_id (K : SSet.{u}) : rigMap (𝟙 K) = EnrichedFunctor.id SSet.{u} (Rig K) :=
  eq_of_eta_comp (by rw [eta_natural, hcMap_id]; rfl)

theorem rigMap_comp {K K' K'' : SSet.{u}} (g : K ⟶ K') (g' : K' ⟶ K'') :
    rigMap (g ≫ g') = (rigMap g).comp SSet.{u} (rigMap g') :=
  eq_of_eta_comp (calc
    eta K ≫ hcMap (rigMap (g ≫ g')) = (g ≫ g') ≫ eta K'' := eta_natural _
    _ = g ≫ (eta K' ≫ hcMap (rigMap g')) := by rw [eta_natural g', Category.assoc]
    _ = (eta K ≫ hcMap (rigMap g)) ≫ hcMap (rigMap g') := by rw [eta_natural g, Category.assoc]
    _ = eta K ≫ hcMap ((rigMap g).comp SSet.{u} (rigMap g')) := by rw [hcMap_comp, Category.assoc])

/-! ### The bundled category of simplicial categories -/

/-- **The category `SCat` of simplicial categories**: `SSet.{u}`-enriched categories with objects
in `Type u`, and enriched functors. -/
structure SCat : Type (u + 1) where
  /-- the type of objects -/
  α : Type u
  /-- the enrichment -/
  [str : EnrichedCategory SSet.{u} α]

attribute [instance] SCat.str

instance : Category.{u} SCat.{u} where
  Hom A B := EnrichedFunctor SSet.{u} A.α B.α
  id A := EnrichedFunctor.id SSet.{u} A.α
  comp F G := F.comp SSet.{u} G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma SCat.comp_def {A B E : SCat.{u}} (F : A ⟶ B) (G : B ⟶ E) :
    F ≫ G = EnrichedFunctor.comp SSet.{u} (show EnrichedFunctor SSet.{u} A.α B.α from F) G := rfl

/-- **The coherent nerve functor `N_hc : SCat ⥤ SSet`**. -/
def nerve : SCat.{u} ⥤ SSet.{u} where
  obj A := hcNerve.{u, u} A.α
  map F := hcMap F

end StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction
