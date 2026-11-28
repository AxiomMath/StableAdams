module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.InternalNerve
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The singular nerve and homotopies from continuous transformations

For a category `C` internal to CGWH spaces, the singular nerve `B_sing C` is the diagonal of the
bisimplicial set `(m, n) ↦ Sing_m(N_n C)` obtained by applying singular simplices levelwise to the
internal nerve. A continuous internal functor induces a map of singular nerves. A continuous
natural transformation `τ : F ⇒ G` between continuous internal functors (a continuous component map
`C₀ → D₁` satisfying source, target and naturality) gives a simplicial homotopy
`B_sing C ⊗ Δ[1] → B_sing D` from `B_sing F` to `B_sing G`: on an `n`-simplex `(σ, α)` it applies
to each point of `σ` the string functor `Fin (n+1) → Fin 2 × C → D` built from `α` and the
uncurried arrow `τ : F → G`. Invertibility of `τ` is not used.

(WH-free copy for k-spaces: weak Hausdorffness is not assumed.)
-/

open CategoryTheory Simplicial MonoidalCategory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

namespace KBar

universe u

namespace KArrowCat

variable (C : KArrowCat.{u})

/-- The bisimplicial set `(n, m) ↦ Sing_m(N_n C)`. -/
noncomputable def singBisimplicial : SimplexCategoryᵒᵖ ⥤ SSet.{u} := C.internalNerve ⋙ TopCat.toSSet

/-- **The singular nerve** `B_sing C = Δ^* Sing N C`, the diagonal of the singular bisimplicial set. -/
noncomputable def singNerve : SSet.{u} :=
  (𝟭 SimplexCategoryᵒᵖ).prod' (𝟭 SimplexCategoryᵒᵖ) ⋙ Functor.uncurry.obj C.singBisimplicial

lemma singNerve_obj (Δ : SimplexCategoryᵒᵖ) :
    C.singNerve.obj Δ = (TopCat.toSSet.obj (C.internalNerve.obj Δ)).obj Δ := rfl

/-- The basepoint `n`-simplex of the singular nerve at a chosen object: the constant singular
simplex at the constant string. -/
noncomputable def singBase (c₀ : C.Ob) (Δ : SimplexCategoryᵒᵖ) : C.singNerve.obj Δ :=
  (TopCat.toSSetObjEquiv (C.internalNerve.obj Δ) Δ).symm
    (ContinuousMap.const _ (C.constString c₀ Δ.unop.len))

end KArrowCat

namespace KArrowFunctor

/-- The identity continuous internal functor. -/
def id (A : KArrowCat.{u}) : KArrowFunctor A A where
  obMap a := a
  morMap f := f
  continuous_obMap := continuous_id
  continuous_morMap := continuous_id
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

variable {A B : KArrowCat.{u}} (Φ : KArrowFunctor A B)

/-- Composition of continuous internal functors. -/
def comp {E : KArrowCat.{u}} (Ψ : KArrowFunctor B E) : KArrowFunctor A E where
  obMap := Ψ.obMap ∘ Φ.obMap
  morMap := Ψ.morMap ∘ Φ.morMap
  continuous_obMap := Ψ.continuous_obMap.comp Φ.continuous_obMap
  continuous_morMap := Ψ.continuous_morMap.comp Φ.continuous_morMap
  src_morMap f := by simp [Ψ.src_morMap, Φ.src_morMap]
  tgt_morMap f := by simp [Ψ.tgt_morMap, Φ.tgt_morMap]
  morMap_ident a := by simp [Φ.morMap_ident, Ψ.morMap_ident]
  morMap_comp f g h := by simp only [Function.comp, Φ.morMap_comp, Ψ.morMap_comp]

/-- The map of singular nerves induced by a continuous internal functor. -/
noncomputable def singNerveMap : A.singNerve ⟶ B.singNerve :=
  Functor.whiskerLeft _ (Functor.uncurry.map (Functor.whiskerRight Φ.nerveMap TopCat.toSSet))

lemma singNerveMap_app (Δ : SimplexCategoryᵒᵖ) (σ : A.singNerve.obj Δ) :
    Φ.singNerveMap.app Δ σ = (TopCat.toSSet.map (Φ.nerveMap.app Δ)).app Δ σ := rfl

/-- `B_sing` preserves identities. -/
theorem singNerveMap_id : (KArrowFunctor.id A).singNerveMap = 𝟙 A.singNerve := by
  ext Δ σ
  change (TopCat.toSSet.map (𝟙 _)).app Δ σ = σ
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- `B_sing` preserves composition. -/
theorem singNerveMap_comp {E : KArrowCat.{u}} (Ψ : KArrowFunctor B E) :
    (Φ.comp Ψ).singNerveMap = Φ.singNerveMap ≫ Ψ.singNerveMap := by
  ext Δ σ
  have key : ∀ x : (TopCat.toSSet.obj (A.internalNerve.obj Δ)).obj Δ,
      (TopCat.toSSet.map ((Φ.comp Ψ).nerveMap.app Δ)).app Δ x =
        (TopCat.toSSet.map (Ψ.nerveMap.app Δ)).app Δ ((TopCat.toSSet.map (Φ.nerveMap.app Δ)).app Δ x) := by
    intro x
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp]
    rfl
  exact key σ

lemma toSSetObjEquiv_map_app {X Y : TopCat.{u}} (f : X ⟶ Y) (Δ : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj Δ) :
    TopCat.toSSetObjEquiv Y Δ ((TopCat.toSSet.map f).app Δ σ) = f.hom.comp (TopCat.toSSetObjEquiv X Δ σ) :=
  rfl

lemma levelMap_constString (c₀ : A.Ob) (n : ℕ) :
    Φ.levelMap n (A.constString c₀ n) = B.constString (Φ.obMap c₀) n :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
    apply ArrowCat.hom_ext
    refine Eq.trans ?_ (ArrowCat.eqToHom_comp_comp_eqToHom_val _ _ _).symm
    exact Φ.morMap_ident c₀

/-- Continuous internal functors preserve the basepoint simplices of chosen objects. -/
theorem singNerveMap_base (c₀ : A.Ob) (Δ : SimplexCategoryᵒᵖ) :
    Φ.singNerveMap.app Δ (A.singBase c₀ Δ) = B.singBase (Φ.obMap c₀) Δ := by
  apply (TopCat.toSSetObjEquiv (B.internalNerve.obj Δ) Δ).injective
  change (Φ.nerveMap.app Δ).hom.comp (TopCat.toSSetObjEquiv _ Δ (A.singBase c₀ Δ)) = _
  ext x
  exact Φ.levelMap_constString c₀ Δ.unop.len

variable {C D : KArrowCat.{u}}

/-- A continuous natural transformation between continuous internal functors: a continuous
component map `C₀ → D₁` with the source, target and naturality equations. -/
structure ContNatTrans (F G : KArrowFunctor C D) where
  app : C.Ob → D.Mor
  continuous_app : Continuous app
  src_app : ∀ c, D.src (app c) = F.obMap c
  tgt_app : ∀ c, D.tgt (app c) = G.obMap c
  naturality : ∀ f : C.Mor, D.comp (F.morMap f) (app (C.tgt f)) (by rw [F.tgt_morMap, src_app]) =
    D.comp (app (C.src f)) (G.morMap f) (by rw [tgt_app, G.src_morMap])

namespace ContNatTrans

variable {F G : KArrowFunctor C D} (τ : ContNatTrans F G)

/-- The underlying natural transformation. -/
def toNatTrans : F.toFunctor ⟶ G.toFunctor where
  app c := ⟨τ.app c, τ.src_app c, τ.tgt_app c⟩
  naturality c c' f := by
    obtain ⟨f, rfl, rfl⟩ := f
    exact ArrowCat.hom_ext (τ.naturality f)

/-- The string functor `Fin 2 × C → D` of the transformation: `F` on `0`, `G` on `1`, `τ` on `0 ≤ 1`. -/
def stringFunctor : Fin 2 × C.Obj ⥤ D.Obj := Functor.uncurry.obj (ComposableArrows.mk₁ τ.toNatTrans)

/-- The level map of the homotopy: a string in `C` and a monotone `α : [n] → [1]` give a string
in `D`. -/
def levelHomotopy {n : ℕ} (α : Fin (n + 1) ⥤ Fin 2) (s : C.Level n) : D.Level n :=
  α.prod' (s : ComposableArrows C.Obj n) ⋙ τ.stringFunctor

lemma continuous_mk₁_obj {n : ℕ} (i : Fin (n + 1)) (j : Fin 2) :
    Continuous fun s : C.Level n =>
      (((ComposableArrows.mk₁ τ.toNatTrans).obj j).obj ((s : ComposableArrows C.Obj n).obj i) : D.Ob) := by
  fin_cases j
  · exact F.continuous_obMap.comp (KArrowCat.continuous_obj i)
  · exact G.continuous_obMap.comp (KArrowCat.continuous_obj i)

lemma continuous_mk₁_map_app {n : ℕ} (i : Fin (n + 1)) {j₁ j₂ : Fin 2} (g : j₁ ⟶ j₂) :
    Continuous fun s : C.Level n =>
      ((((ComposableArrows.mk₁ τ.toNatTrans).map g).app ((s : ComposableArrows C.Obj n).obj i) : _ ⟶ _) :
        ArrowCat.Hom _ _ _).val := by
  have hg := leOfHom g
  fin_cases j₁ <;> fin_cases j₂
  · exact D.continuous_ident.comp (F.continuous_obMap.comp (KArrowCat.continuous_obj i))
  · exact τ.continuous_app.comp (KArrowCat.continuous_obj i)
  · exact absurd hg (by decide)
  · exact D.continuous_ident.comp (G.continuous_obMap.comp (KArrowCat.continuous_obj i))

lemma continuous_mk₁_obj_map {n : ℕ} (j : Fin 2) {i i' : Fin (n + 1)} (h : i ≤ i') :
    Continuous fun s : C.Level n =>
      ((((ComposableArrows.mk₁ τ.toNatTrans).obj j).map ((s : ComposableArrows C.Obj n).map (homOfLE h)) :
        _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have := KArrowCat.continuous_arr (A := C) ((i' : ℕ) - i) i i' h (by omega)
  fin_cases j
  · exact F.continuous_morMap.comp this
  · exact G.continuous_morMap.comp this

/-- The level maps of the homotopy are continuous. -/
theorem continuous_levelHomotopy {n : ℕ} (α : Fin (n + 1) ⥤ Fin 2) :
    Continuous (τ.levelHomotopy α) := by
  rw [KArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun i => τ.continuous_mk₁_obj i (α.obj i)).prodMk (continuous_pi fun i => ?_)
  exact KArrowCat.continuous_comp_fam (τ.continuous_mk₁_map_app _ _)
    (τ.continuous_mk₁_obj_map _ _) _

/-- The level map of the homotopy as a map of spaces, for `α : Δ ⟶ [1]`. -/
def levelHom {Δ : SimplexCategoryᵒᵖ} (α : Δ.unop ⟶ SimplexCategory.mk 1) :
    C.internalNerve.obj Δ ⟶ D.internalNerve.obj Δ :=
  TopCat.ofHom ⟨τ.levelHomotopy (SimplexCategory.toCat.map α).toFunctor, τ.continuous_levelHomotopy _⟩

/-- Combinatorial naturality of the level maps. -/
lemma levelHom_natural {Δ Δ' : SimplexCategoryᵒᵖ} (φ : Δ ⟶ Δ') (α : Δ.unop ⟶ SimplexCategory.mk 1) :
    C.internalNerve.map φ ≫ τ.levelHom (φ.unop ≫ α) = τ.levelHom α ≫ D.internalNerve.map φ := by
  ext s
  change τ.levelHomotopy (SimplexCategory.toCat.map (φ.unop ≫ α)).toFunctor
      ((SimplexCategory.toCat.map φ.unop).toFunctor ⋙ (s : ComposableArrows C.Obj _)) =
    (SimplexCategory.toCat.map φ.unop).toFunctor ⋙ τ.levelHomotopy (SimplexCategory.toCat.map α).toFunctor s
  rw [Functor.map_comp]
  rfl

/-- **The simplicial homotopy** `B_sing C ⊗ Δ[1] ⟶ B_sing D` of a continuous transformation. -/
noncomputable def homotopyMap : C.singNerve ⊗ Δ[1] ⟶ D.singNerve where
  app Δ := ↾fun p : (C.singNerve ⊗ Δ[1]).obj Δ =>
    (TopCat.toSSet.map (τ.levelHom (SSet.stdSimplex.objEquiv p.2))).app Δ p.1
  naturality Δ Δ' φ := by
    ext ⟨σ, α⟩
    have key : ∀ x : (TopCat.toSSet.obj (C.internalNerve.obj Δ)).obj Δ,
        (TopCat.toSSet.map (τ.levelHom (φ.unop ≫ SSet.stdSimplex.objEquiv α))).app Δ'
          ((TopCat.toSSet.map (C.internalNerve.map φ)).app Δ'
            ((TopCat.toSSet.obj (C.internalNerve.obj Δ)).map φ x)) =
        (TopCat.toSSet.map (D.internalNerve.map φ)).app Δ'
          ((TopCat.toSSet.obj (D.internalNerve.obj Δ)).map φ
            ((TopCat.toSSet.map (τ.levelHom (SSet.stdSimplex.objEquiv α))).app Δ x)) := by
      intro x
      rw [← NatTrans.naturality_apply (TopCat.toSSet.map (τ.levelHom (SSet.stdSimplex.objEquiv α))),
        ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← Functor.map_comp,
        levelHom_natural]
    exact key σ

lemma toCat_map_eq_const {m : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk 1) (j : Fin 2)
    (h : ∀ i, α.toOrderHom i = j) :
    (SimplexCategory.toCat.map α).toFunctor = (Functor.const (Fin (m + 1))).obj j :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim (α := ULift (PLift _)) _ _

lemma levelHomotopy_const_zero {n : ℕ} (s : C.Level n) :
    τ.levelHomotopy ((Functor.const (Fin (n + 1))).obj 0) s = F.levelMap n s :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j g => by
    simp only [levelHomotopy, stringFunctor, KArrowFunctor.levelMap, Functor.comp_map,
      Functor.prod'_map, Functor.uncurry_obj_map, Functor.const_obj_map]
    erw [CategoryTheory.Functor.map_id]
    simp only [NatTrans.id_app, Category.id_comp]
    erw [eqToHom_refl, Category.comp_id]
    exact (Category.id_comp _).symm

lemma levelHomotopy_const_one {n : ℕ} (s : C.Level n) :
    τ.levelHomotopy ((Functor.const (Fin (n + 1))).obj 1) s = G.levelMap n s :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j g => by
    simp only [levelHomotopy, stringFunctor, KArrowFunctor.levelMap, Functor.comp_map,
      Functor.prod'_map, Functor.uncurry_obj_map, Functor.const_obj_map]
    erw [CategoryTheory.Functor.map_id]
    simp only [NatTrans.id_app, Category.id_comp]
    erw [eqToHom_refl, Category.comp_id]
    exact (Category.id_comp _).symm

lemma levelHom_eq_nerveMap_of_const {m : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk 1) (j : Fin 2)
    (h : ∀ i, α.toOrderHom i = j) (Φ : KArrowFunctor C D)
    (hΦ : ∀ s : C.Level m, τ.levelHomotopy ((Functor.const (Fin (m + 1))).obj j) s = Φ.levelMap m s) :
    τ.levelHom (Δ := Opposite.op (SimplexCategory.mk m)) α = Φ.nerveMap.app _ := by
  ext s
  change τ.levelHomotopy (SimplexCategory.toCat.map α).toFunctor s = Φ.levelMap m s
  rw [toCat_map_eq_const α j h]
  exact hΦ s

/-- The homotopy starts at `B_sing F`. -/
theorem homotopyMap_ι₀ : SSet.ι₀ ≫ τ.homotopyMap = F.singNerveMap := by
  ext ⟨⟨m⟩⟩ σ
  change (TopCat.toSSet.map (τ.levelHom (SSet.stdSimplex.objEquiv (SSet.ι₀.app _ σ).2))).app _ σ =
    (TopCat.toSSet.map (F.nerveMap.app _)).app _ σ
  have heq := τ.levelHom_eq_nerveMap_of_const (SSet.stdSimplex.objEquiv (SSet.ι₀.app _ σ).2) 0
    (fun i => SSet.ι₀_app_snd_apply σ i) F τ.levelHomotopy_const_zero
  exact congrArg (fun φ => ConcreteCategory.hom ((TopCat.toSSet.map φ).app (Opposite.op ⦋m⦌)) σ) heq

/-- The homotopy ends at `B_sing G`. -/
theorem homotopyMap_ι₁ : SSet.ι₁ ≫ τ.homotopyMap = G.singNerveMap := by
  ext ⟨⟨m⟩⟩ σ
  change (TopCat.toSSet.map (τ.levelHom (SSet.stdSimplex.objEquiv (SSet.ι₁.app _ σ).2))).app _ σ =
    (TopCat.toSSet.map (G.nerveMap.app _)).app _ σ
  have heq := τ.levelHom_eq_nerveMap_of_const (SSet.stdSimplex.objEquiv (SSet.ι₁.app _ σ).2) 1
    (fun i => SSet.ι₁_app_snd_apply σ i) G τ.levelHomotopy_const_one
  exact congrArg (fun φ => ConcreteCategory.hom ((TopCat.toSSet.map φ).app (Opposite.op ⦋m⦌)) σ) heq

variable {τ} in
lemma mk₁_obj_const {c₀ : C.Ob} {d₀ : D.Ob} (hF : F.obMap c₀ = d₀) (hG : G.obMap c₀ = d₀) (k : Fin 2) :
    (((ComposableArrows.mk₁ τ.toNatTrans).obj k).obj c₀ : D.Ob) = d₀ := by
  fin_cases k
  · exact hF
  · exact hG

variable {τ} in
lemma mk₁_map_app_const {c₀ : C.Ob} {d₀ : D.Ob} (hF : F.obMap c₀ = d₀) (hG : G.obMap c₀ = d₀)
    (hτ : τ.app c₀ = D.ident d₀) {k₁ k₂ : Fin 2} (g : k₁ ⟶ k₂) :
    ((((ComposableArrows.mk₁ τ.toNatTrans).map g).app c₀ : _ ⟶ _) : ArrowCat.Hom _ _ _).val = D.ident d₀ := by
  have hg := leOfHom g
  fin_cases k₁ <;> fin_cases k₂
  · change D.ident (F.obMap c₀) = _
    rw [hF]
  · exact hτ
  · exact absurd hg (by decide)
  · change D.ident (G.obMap c₀) = _
    rw [hG]

variable {τ} in
lemma levelHomotopy_constString {c₀ : C.Ob} {d₀ : D.Ob} (hF : F.obMap c₀ = d₀) (hG : G.obMap c₀ = d₀)
    (hτ : τ.app c₀ = D.ident d₀) {n : ℕ} (α : Fin (n + 1) ⥤ Fin 2) :
    τ.levelHomotopy α (C.constString c₀ n) = D.constString d₀ n := by
  refine CategoryTheory.Functor.ext (fun i => mk₁_obj_const hF hG (α.obj i)) fun i j g => ?_
  apply ArrowCat.hom_ext
  refine Eq.trans ?_ (ArrowCat.eqToHom_comp_comp_eqToHom_val _ _ _).symm
  change D.comp ((((ComposableArrows.mk₁ τ.toNatTrans).map (α.map g)).app c₀ : _ ⟶ _) :
      ArrowCat.Hom _ _ _).val ((((ComposableArrows.mk₁ τ.toNatTrans).obj (α.obj j)).map (𝟙 c₀) :
        _ ⟶ _) : ArrowCat.Hom _ _ _).val _ = D.ident d₀
  refine (ArrowCat.comp_congr D.toArrowCat (mk₁_map_app_const hF hG hτ _)
    (by rw [CategoryTheory.Functor.map_id, ArrowCat.id_val, mk₁_obj_const hF hG]) _).trans ?_
  exact ArrowCat.comp_ident' D.toArrowCat _ _ _

/-- **The homotopy is pointed** when `F` and `G` preserve the chosen objects and `τ` is the
identity there: it is constant on the basepoint simplices. -/
theorem homotopyMap_base {c₀ : C.Ob} {d₀ : D.Ob} (hF : F.obMap c₀ = d₀) (hG : G.obMap c₀ = d₀)
    (hτ : τ.app c₀ = D.ident d₀) (Δ : SimplexCategoryᵒᵖ) (α : Δ[1].obj Δ) :
    τ.homotopyMap.app Δ (C.singBase c₀ Δ, α) = D.singBase d₀ Δ := by
  apply (TopCat.toSSetObjEquiv (D.internalNerve.obj Δ) Δ).injective
  change (τ.levelHom (SSet.stdSimplex.objEquiv α)).hom.comp (TopCat.toSSetObjEquiv _ Δ (C.singBase c₀ Δ)) = _
  ext x
  exact levelHomotopy_constString hF hG hτ _

/-- **Nerve homotopies from continuous transformations**: a continuous natural transformation
`τ : F ⇒ G` gives a simplicial homotopy `B_sing C ⊗ Δ[1] → B_sing D` from `B_sing F` to `B_sing G`.
Invertibility of `τ` is not used. -/
noncomputable def singHomotopy : SSet.Homotopy F.singNerveMap G.singNerveMap where
  h := τ.homotopyMap
  h₀ := τ.homotopyMap_ι₀
  h₁ := τ.homotopyMap_ι₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end ContNatTrans

end KArrowFunctor

end KBar

end StableAdams.SectionedFibrationClassification
