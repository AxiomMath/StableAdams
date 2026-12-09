module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.WeakInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Theorem A for nerves

* `natHtpy α`: a natural transformation `α : F ⟶ G` gives a simplicial homotopy
  `N C ⊗ Δ[1] ⟶ N D` from `N F` to `N G`; hence `nerveMap_weak_iff_of_natTrans`, and the nerve of
  an equivalence of categories is weak (`nerveMap_weak_of_equivalence`);
* `toPoint_weak_of_initial`, `toPoint_weak_of_terminal`: nerves with an initial or terminal object
  are weakly contractible;
* `barD G` (`n ↦ ∐_{a₀ → ⋯ → a_n} G(a₀)`) for a set-valued `G`, and the natural isomorphism with
  the nerve of the category of elements (`elToBar`, `isIso_elToBar`);
* `theoremA`: for a functor `Φ : P ⥤ Q` of small categories such that every comma nerve
  `N(q ↓ Φ)` is weakly contractible, `N Φ` is a weak equivalence. The proof uses the bisimplicial
  set `S(Φ)_{p,r} = {(q₀ → ⋯ → q_p, a₀ → ⋯ → a_r, q_p → Φ a₀)}`, its two projections, and the
  strictly commuting comparison `S(Φ) ⟶ S(𝟭_Q)`; no homotopy commutativity is needed.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

open StableAdams.GammaSpaceHomotopyTheory

/-! ### Homotopies and weak equivalences -/

theorem weak_of_homotopy {X Y : SSet.{w}} {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence g :=
  IsWeakHomotopyEquivalence.of_homotopic (KanQuillen.homotopic_of_homotopy H h₀ h₁) hf

section NatTrans

variable {C D : Type w} [SmallCategory C] [SmallCategory D]

/-- A natural transformation as a functor to arrows. -/
def arrowFun {F G : C ⥤ D} (α : F ⟶ G) : C ⥤ ComposableArrows D 1 where
  obj c := ComposableArrows.mk₁ (α.app c)
  map f := ComposableArrows.homMk₁ (F.map f) (G.map f) (α.naturality f).symm
  map_id _ := ComposableArrows.hom_ext₁ (F.map_id _) (G.map_id _)
  map_comp _ _ := ComposableArrows.hom_ext₁ (F.map_comp _ _) (G.map_comp _ _)

/-- **The simplicial homotopy of a natural transformation.** -/
def natHtpy {F G : C ⥤ D} (α : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app _ := TypeCat.ofHom fun z =>
    Functor.prod' z.1 (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor ⋙
      Functor.uncurry.obj (arrowFun α)
  naturality _ _ _ := rfl

lemma ι₀_natHtpy {F G : C ⥤ D} (α : F ⟶ G) : SSet.ι₀ ≫ natHtpy α = nerveMap F := by
  ext q c
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((arrowFun α).map (c.map h)).app 0 ≫ ((arrowFun α).obj (c.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma ι₁_natHtpy {F G : C ⥤ D} (α : F ⟶ G) : SSet.ι₁ ≫ natHtpy α = nerveMap G := by
  ext q c
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((arrowFun α).map (c.map h)).app 1 ≫ ((arrowFun α).obj (c.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

theorem nerveMap_weak_of_natTrans {F G : C ⥤ D} (α : F ⟶ G)
    (hF : SSetW.IsWeakEquivalence (nerveMap F)) : SSetW.IsWeakEquivalence (nerveMap G) :=
  weak_of_homotopy (natHtpy α) (ι₀_natHtpy α) (ι₁_natHtpy α) hF

theorem nerveMap_weak_iff_of_natTrans {F G : C ⥤ D} (α : F ⟶ G) :
    SSetW.IsWeakEquivalence (nerveMap F) ↔ SSetW.IsWeakEquivalence (nerveMap G) := by
  refine ⟨nerveMap_weak_of_natTrans α, fun hG => ?_⟩
  unfold SSetW.IsWeakEquivalence at hG ⊢
  exact (IsWeakHomotopyEquivalence.iff_of_homotopic
    (KanQuillen.homotopic_of_homotopy (natHtpy α) (ι₀_natHtpy α) (ι₁_natHtpy α))).2 hG

lemma nerveMap_id : nerveMap (𝟭 C) = 𝟙 (nerve C) := rfl

lemma nerveMap_comp {E : Type w} [SmallCategory E] (F : C ⥤ D) (G : D ⥤ E) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G := rfl

/-- **The nerve of an equivalence of categories is weak.** -/
theorem nerveMap_weak_of_equivalence (e : C ≌ D) : SSetW.IsWeakEquivalence (nerveMap e.functor) := by
  have h1 : SSetW.IsWeakEquivalence (nerveMap (e.functor ⋙ e.inverse)) :=
    nerveMap_weak_of_natTrans e.unitIso.hom (SSetW.isWeakEquivalence_id _)
  have h2 : SSetW.IsWeakEquivalence (nerveMap (e.inverse ⋙ e.functor)) :=
    nerveMap_weak_of_natTrans e.counitIso.inv (SSetW.isWeakEquivalence_id _)
  unfold SSetW.IsWeakEquivalence at h1 h2 ⊢
  rw [nerveMap_comp, CategoryTheory.Functor.map_comp, TopCat.hom_comp] at h1 h2
  exact IsWeakHomotopyEquivalence.of_comp_of_comp h1 h2

end NatTrans

/-! ### Weakly contractible nerves -/

/-- The map to the point. -/
abbrev toPt (X : SSet.{w}) : X ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from X

/-- `X` is weakly contractible. -/
def WContr (X : SSet.{w}) : Prop := SSetW.IsWeakEquivalence (toPt X)

section Contr

variable {C : Type w} [SmallCategory C]

theorem toPoint_weak_of_terminal {T : C} (hT : IsTerminal T) : WContr (nerve C) :=
  RelativeCategoryHammocks.DeltaComma.isWeakEquivalence_toPoint_of_contraction _
    (RelativeCategoryHammocks.DeltaComma.nerveContraction hT) (RelativeCategoryHammocks.DeltaComma.ι₀_nerveContraction hT)
    (RelativeCategoryHammocks.DeltaComma.ι₁_nerveContraction hT)

theorem toPoint_weak_of_initial {I₀ : C} (hI : IsInitial I₀) : WContr (nerve C) :=
  BarCof.isWeakEquivalence_of_deformation' _ (SSet.const (RelativeCategoryHammocks.DeltaComma.termVertex I₀))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (BarCof.initContraction hI)
    (by rw [BarCof.ι₀_initContraction]; rfl) (BarCof.ι₁_initContraction hI)

theorem wcontr_of_weak {X Y : SSet.{w}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f)
    (hY : WContr Y) : WContr X := by
  have : toPt X = f ≫ toPt Y := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold WContr; rw [this]; exact hf.comp hY

theorem wcontr_of_equivalence {D : Type w} [SmallCategory D] (e : C ≌ D) (hD : WContr (nerve D)) :
    WContr (nerve C) :=
  wcontr_of_weak _ (nerveMap_weak_of_equivalence e) hD

end Contr

/-! ### Disjoint unions of simplicial sets -/

section Sig

variable {J : Type w}

/-- The disjoint union `∐_j X j`, degreewise. -/
def sig (X : J → SSet.{w}) : SSet.{w} where
  obj m := Σ j, (X j).obj m
  map θ := TypeCat.ofHom fun x => ⟨x.1, (X x.1).map θ x.2⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_id_apply (X x.1) _ x.2))
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_comp_apply (X x.1) θ θ' x.2))

/-- The inclusion of a summand. -/
def sigι (X : J → SSet.{w}) (j : J) : X j ⟶ sig X where
  app _ := TypeCat.ofHom fun x => ⟨j, x⟩
  naturality _ _ _ := rfl

/-- `sig X` is the coproduct. -/
def sigIsColimit (X : J → SSet.{w}) : IsColimit (Cofan.mk (sig X) (sigι X)) :=
  Cofan.IsColimit.mk _
    (fun s =>
      { app := fun m => TypeCat.ofHom fun x => (s.inj x.1).app m x.2
        naturality := fun m m' φ => by
          refine ConcreteCategory.hom_ext _ _ fun x => ?_
          exact NatTrans.naturality_apply (s.inj x.1) φ x.2 })
    (fun s j => rfl)
    (fun s m hm => by
      ext k x
      exact congrArg (fun φ => φ.app k x.2) (hm x.1))

/-- The map of disjoint unions induced by a family of maps. -/
def sigMap {X Y : J → SSet.{w}} (f : ∀ j, X j ⟶ Y j) : sig X ⟶ sig Y where
  app m := TypeCat.ofHom fun x => ⟨x.1, (f x.1).app m x.2⟩
  naturality m m' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (f x.1).app m' ((X x.1).map φ x.2)⟩ : Σ j, (Y j).obj m') =
      ⟨x.1, (Y x.1).map φ ((f x.1).app m x.2)⟩
    exact Sigma.ext rfl (heq_of_eq (NatTrans.naturality_apply (f x.1) φ x.2))

attribute [local instance] KanQuillen.modelCategory

/-- **A disjoint union of weak equivalences is weak.** -/
theorem sigMap_weak {X Y : J → SSet.{w}} (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, SSetW.IsWeakEquivalence (f j)) : SSetW.IsWeakEquivalence (sigMap f) := by
  have hs := SimplicialModelFunctionComplex.isWeakEquivalence_sigmaMap f hf
  let eX := (sigIsColimit X).coconePointUniqueUpToIso (colimit.isColimit _)
  let eY := (sigIsColimit Y).coconePointUniqueUpToIso (colimit.isColimit _)
  have hsq : sigMap f ≫ eY.hom = eX.hom ≫ Limits.Sigma.map f := by
    apply (sigIsColimit X).hom_ext
    intro j
    rcases j with ⟨j⟩
    have h1 : sigι X j ≫ eX.hom = Sigma.ι X j :=
      (sigIsColimit X).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨j⟩
    have h2 : sigι Y j ≫ eY.hom = Sigma.ι Y j :=
      (sigIsColimit Y).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨j⟩
    have h3 : sigι X j ≫ sigMap f = f j ≫ sigι Y j := rfl
    change sigι X j ≫ sigMap f ≫ eY.hom = sigι X j ≫ eX.hom ≫ _
    rw [reassoc_of% h3, h2, reassoc_of% h1, Sigma.ι_map]
  rw [← KanQuillen.weakEquivalence_iff] at hs ⊢
  have : WeakEquivalence (sigMap f ≫ eY.hom) := by rw [hsq]; infer_instance
  exact weakEquivalence_of_postcomp _ eY.hom

/-- The constant simplicial set on a type. -/
abbrev cst (J : Type w) : SSet.{w} := (Functor.const SimplexCategoryᵒᵖ).obj J

lemma stdSimplex_zero_subsingleton (m : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{w}).obj m) :=
  ⟨fun a b => by
    apply SSet.stdSimplex.objEquiv.injective
    ext : 3
    exact Subsingleton.elim (α := Fin 1) _ _⟩

/-- The projection `∐_j Δ[0] ⟶ J`, an isomorphism. -/
def sigPt (J : Type w) : sig (fun _ : J => (Δ[0] : SSet.{w})) ⟶ cst J where
  app _ := TypeCat.ofHom fun x => x.1
  naturality _ _ _ := rfl

instance (J : Type w) : IsIso (sigPt J) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (sigPt J) fun m => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => ?_, fun j => ⟨⟨j, SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk (OrderHom.const _ 0))⟩, rfl⟩⟩
  have : x.1 = y.1 := h
  rcases x with ⟨j, x⟩
  rcases y with ⟨j', y⟩
  obtain rfl : j = j' := this
  have := stdSimplex_zero_subsingleton.{w} m
  rw [Subsingleton.elim x y]

/-- **The projection of a disjoint union of weakly contractible simplicial sets onto its
indexing set is weak.** -/
theorem sig_proj_weak (X : J → SSet.{w}) (hX : ∀ j, WContr (X j)) :
    SSetW.IsWeakEquivalence (sigMap (fun j => toPt (X j)) ≫ sigPt J) :=
  (sigMap_weak _ hX).comp (SSetW.isWeakEquivalence_of_isIso _)

end Sig

/-! ### Faithful extensionality -/

lemma functor_ext_of_faithful {C D E : Type*} [Category C] [Category D] [Category E]
    {F F' : C ⥤ D} (π : D ⥤ E) [π.Faithful] (hobj : ∀ X, F.obj X = F'.obj X)
    (h : F ⋙ π = F' ⋙ π) : F = F' :=
  CategoryTheory.Functor.ext hobj fun X Y f => π.map_injective (by
    rw [π.map_comp, π.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h f)

/-! ### The discrete bar and the category of elements -/

section BarD

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar

variable {P : Type w} [SmallCategory P]

/-- **The discrete bar** `n ↦ ∐_{a₀ → ⋯ → a_n} G(a₀)`; the first face applies `G`. -/
def barD (G : P ⥤ Type w) : SSet.{w} where
  obj n := Σ τ : ComposableArrows P n.unop.len, G.obj (τ.obj 0)
  map θ := TypeCat.ofHom fun x =>
    ⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1, G.map (head x.1 θ.unop) x.2⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, G.map (head x.1 (𝟙 (SimplexCategory.mk n.unop.len))) x.2⟩ :
      Σ τ : ComposableArrows P n.unop.len, G.obj (τ.obj 0)) = x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change G.map (head x.1 (𝟙 (SimplexCategory.mk n.unop.len))) x.2 = x.2
    rw [head_id]; exact Functor.map_id_apply G _ x.2
  map_comp {n n' n''} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨(SimplexCategory.toCat.map (θ'.unop ≫ θ.unop)).toFunctor ⋙ x.1,
        G.map (head x.1 (θ'.unop ≫ θ.unop)) x.2⟩ :
          Σ τ : ComposableArrows P n''.unop.len, G.obj (τ.obj 0)) =
      ⟨(SimplexCategory.toCat.map θ'.unop).toFunctor ⋙
          (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1,
        G.map (head ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1) θ'.unop)
          (G.map (head x.1 θ.unop) x.2)⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    change G.map (head x.1 (θ'.unop ≫ θ.unop)) x.2 =
      G.map (head ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1) θ'.unop)
        (G.map (head x.1 θ.unop) x.2)
    rw [head_comp]; exact Functor.map_comp_apply G _ _ x.2

/-- The discrete bar is functorial in the coefficients. -/
def barDMap {G G' : P ⥤ Type w} (α : G ⟶ G') : barD G ⟶ barD G' where
  app _ := TypeCat.ofHom fun x => ⟨x.1, α.app _ x.2⟩
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1,
        α.app _ (G.map (head x.1 θ.unop) x.2)⟩ :
          Σ τ : ComposableArrows P n'.unop.len, G'.obj (τ.obj 0)) =
      ⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1, G'.map (head x.1 θ.unop) (α.app _ x.2)⟩
    exact Sigma.ext rfl (heq_of_eq (NatTrans.naturality_apply α _ x.2))

/-- Reindexing the discrete bar along a functor. -/
def barDReindex {A : Type w} [SmallCategory A] (u : A ⥤ P) (G : P ⥤ Type w) :
    barD (u ⋙ G) ⟶ barD G where
  app _ := TypeCat.ofHom fun x => ⟨x.1 ⋙ u, x.2⟩
  naturality _ _ _ := rfl

/-- **The nerve of the category of elements maps to the discrete bar**: a chain of elements goes
to its underlying chain and its initial element. -/
def elToBar (G : P ⥤ Type w) : nerve G.Elements ⟶ barD G where
  app _ := TypeCat.ofHom fun c => ⟨c ⋙ Functor.Elements.π G, (c.obj 0).2⟩
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change (⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c ⋙ Functor.Elements.π G,
        (c.obj (θ.unop.toOrderHom 0)).2⟩ :
          Σ τ : ComposableArrows P n'.unop.len, G.obj (τ.obj 0)) =
      ⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c ⋙ Functor.Elements.π G,
        G.map (c.map (homOfLE (Fin.zero_le _))).1 (c.obj 0).2⟩
    exact Sigma.ext rfl (heq_of_eq (c.map (homOfLE (Fin.zero_le _))).2.symm)

/-- The inverse chain of elements. -/
def barToElChain (G : P ⥤ Type w) {n : ℕ} (τ : ComposableArrows P n) (x : G.obj (τ.obj 0)) :
    ComposableArrows G.Elements n where
  obj k := G.elementsMk (τ.obj k) (G.map (τ.map (homOfLE (Fin.zero_le k))) x)
  map {k l} h := ⟨τ.map h, by
    change G.map (τ.map h) (G.map (τ.map (homOfLE (Fin.zero_le k))) x) =
      G.map (τ.map (homOfLE (Fin.zero_le l))) x
    rw [← Functor.map_comp_apply, ← τ.map_comp]
    rfl⟩
  map_id k := Functor.Elements.hom_ext (τ.map_id k)
  map_comp f g := Functor.Elements.hom_ext (τ.map_comp f g)

instance isIso_elToBar (G : P ⥤ Type w) : IsIso (elToBar G) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (elToBar G) fun n => ?_
  rw [isIso_iff_bijective]
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => barToElChain G x.1 x.2, fun c => ?_,
    fun x => ?_⟩
  · refine functor_ext_of_faithful (Functor.Elements.π G) (fun k => ?_) rfl
    exact congrArg (G.elementsMk _) (c.map (homOfLE (Fin.zero_le k))).2
  · refine Sigma.ext rfl (heq_of_eq ?_)
    change G.map (x.1.map (homOfLE (Fin.zero_le 0))) x.2 = x.2
    rw [show homOfLE (Fin.zero_le (0 : Fin (n.unop.len + 1))) = 𝟙 _ from Subsingleton.elim _ _,
      x.1.map_id, Functor.map_id_apply]

lemma elToBar_reindex {A : Type w} [SmallCategory A] (u : A ⥤ P) (G : P ⥤ Type w) :
    elToBar (u ⋙ G) ≫ barDReindex u G = nerveMap (Functor.Elements.precomp u G) ≫
      elToBar G := rfl

end BarD

/-! ### Chains over an object -/

section Over

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar

variable {Q : Type w} [SmallCategory Q]

/-- The arrow `q_{θ(n')} ⟶ q_n` of a chain. -/
def tail {n n' : ℕ} (σ : ComposableArrows Q n) (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    σ.obj (θ.toOrderHom (Fin.last n')) ⟶ σ.obj (Fin.last n) :=
  σ.map (homOfLE (Fin.le_last _))

lemma tail_id {n : ℕ} (σ : ComposableArrows Q n) : tail σ (𝟙 (SimplexCategory.mk n)) = 𝟙 _ :=
  σ.map_id _

lemma tail_comp {n n' n'' : ℕ} (σ : ComposableArrows Q n)
    (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (θ' : SimplexCategory.mk n'' ⟶ SimplexCategory.mk n') :
    tail σ (θ' ≫ θ) = tail ((SimplexCategory.toCat.map θ).toFunctor ⋙ σ) θ' ≫ tail σ θ := by
  unfold tail
  change σ.map _ = σ.map _ ≫ σ.map _
  erw [← σ.map_comp]
  rfl

/-- **`Y_X`**: `n ↦ {(q₀ → ⋯ → q_n, q_n ⟶ X)}`. -/
def overBar (X : Q) : SSet.{w} where
  obj n := Σ σ : ComposableArrows Q n.unop.len, σ.obj (Fin.last _) ⟶ X
  map θ := TypeCat.ofHom fun x =>
    ⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1, tail x.1 θ.unop ≫ x.2⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, tail x.1 (𝟙 (SimplexCategory.mk n.unop.len)) ≫ x.2⟩ :
      Σ σ : ComposableArrows Q n.unop.len, σ.obj (Fin.last _) ⟶ X) = x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change tail x.1 (𝟙 (SimplexCategory.mk n.unop.len)) ≫ x.2 = x.2
    rw [tail_id]; exact Category.id_comp _
  map_comp {n n' n''} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨(SimplexCategory.toCat.map (θ'.unop ≫ θ.unop)).toFunctor ⋙ x.1,
        tail x.1 (θ'.unop ≫ θ.unop) ≫ x.2⟩ :
          Σ σ : ComposableArrows Q n''.unop.len, σ.obj (Fin.last _) ⟶ X) =
      ⟨(SimplexCategory.toCat.map θ'.unop).toFunctor ⋙
          (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1,
        tail ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1) θ'.unop ≫ tail x.1 θ.unop ≫ x.2⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    change tail x.1 (θ'.unop ≫ θ.unop) ≫ x.2 =
      tail ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1) θ'.unop ≫ tail x.1 θ.unop ≫ x.2
    rw [tail_comp]; exact Category.assoc _ _ _

/-- Chains in `Over X` give elements of `Y_X`. -/
def overToBar (X : Q) : nerve (Over X) ⟶ overBar X where
  app _ := TypeCat.ofHom fun c => ⟨c ⋙ Over.forget X, (c.obj (Fin.last _)).hom⟩
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change (⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c ⋙ Over.forget X,
        (c.obj (θ.unop.toOrderHom (Fin.last _))).hom⟩ :
          Σ σ : ComposableArrows Q n'.unop.len, σ.obj (Fin.last _) ⟶ X) =
      ⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c ⋙ Over.forget X,
        (c.map (homOfLE (Fin.le_last _))).left ≫ (c.obj (Fin.last _)).hom⟩
    exact Sigma.ext rfl (heq_of_eq (Over.w (c.map (homOfLE (Fin.le_last _)))).symm)

/-- The inverse chain in `Over X`. -/
def barToOverChain (X : Q) {n : ℕ} (σ : ComposableArrows Q n) (h : σ.obj (Fin.last n) ⟶ X) :
    ComposableArrows (Over X) n where
  obj k := Over.mk (σ.map (homOfLE (Fin.le_last k)) ≫ h)
  map {k l} f := Over.homMk (σ.map f) (by
    change σ.map f ≫ σ.map _ ≫ h = σ.map _ ≫ h
    rw [← Category.assoc, ← σ.map_comp]
    rfl)
  map_id k := by ext; exact σ.map_id k
  map_comp f g := by ext; exact σ.map_comp f g

instance isIso_overToBar (X : Q) : IsIso (overToBar X) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (overToBar X) fun n => ?_
  rw [isIso_iff_bijective]
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => barToOverChain X x.1 x.2, fun c => ?_,
    fun x => ?_⟩
  · refine functor_ext_of_faithful (Over.forget X) (fun k => ?_) rfl
    change Over.mk (((c.map (homOfLE (Fin.le_last k))).left) ≫ (c.obj (Fin.last _)).hom) = c.obj k
    rw [Over.w]
    rfl
  · refine Sigma.ext rfl (heq_of_eq ?_)
    change x.1.map (homOfLE (Fin.le_last _)) ≫ x.2 = x.2
    rw [show homOfLE (Fin.le_last (Fin.last n.unop.len)) = 𝟙 _ from Subsingleton.elim _ _,
      x.1.map_id, Category.id_comp]

/-- **`Y_X` is weakly contractible** (`Over X` has a terminal object). -/
theorem wcontr_overBar (X : Q) : WContr (overBar X) :=
  wcontr_of_weak (inv (overToBar X)) (SSetW.isWeakEquivalence_of_isIso _)
    (toPoint_weak_of_terminal (Over.mkIdTerminal (X := X)))

end Over

/-! ### Structured arrows as categories of elements -/

section Comma

variable {P Q : Type w} [SmallCategory P] [SmallCategory Q] (Φ : P ⥤ Q)

/-- The coefficient functor `a ↦ (d ⟶ Φ a)`. -/
abbrev coef (d : Q) : P ⥤ Type w := Φ ⋙ coyoneda.obj (op d)

/-- `(Φ ⋙ Hom(d, -)).Elements ≌ (d ↓ Φ)`. -/
def elementsEquiv (d : Q) : (coef Φ d).Elements ≌ StructuredArrow d Φ where
  functor :=
    { obj x := StructuredArrow.mk (x.2 : d ⟶ Φ.obj x.1)
      map f := StructuredArrow.homMk f.1 f.2 }
  inverse :=
    { obj X := (coef Φ d).elementsMk X.right X.hom
      map g := ⟨g.right, StructuredArrow.w g⟩ }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    apply Functor.Elements.hom_ext
    change (f ≫ 𝟙 _).1 = (𝟙 _ ≫ f).1
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
    ext; simp)
  functor_unitIso_comp _ := by
    ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _

/-- The elements of a corepresentable functor have an initial object. -/
def initialCoef (d : Q) : IsInitial ((coef (𝟭 Q) d).elementsMk d (𝟙 d)) :=
  IsInitial.ofUniqueHom (fun x => ⟨x.2, by change 𝟙 d ≫ x.2 = x.2; simp⟩) (fun x g => by
    apply Functor.Elements.hom_ext
    have := g.2
    change 𝟙 d ≫ g.1 = x.2 at this
    simpa using this)

theorem wcontr_barD_coef (d : Q) (h : WContr (nerve (StructuredArrow d Φ))) :
    WContr (barD (coef Φ d)) :=
  wcontr_of_weak (inv (elToBar (coef Φ d))) (SSetW.isWeakEquivalence_of_isIso _)
    (wcontr_of_equivalence (elementsEquiv Φ d) h)

theorem wcontr_barD_coef_id (d : Q) : WContr (barD (coef (𝟭 Q) d)) :=
  wcontr_of_weak (inv (elToBar (coef (𝟭 Q) d))) (SSetW.isWeakEquivalence_of_isIso _)
    (toPoint_weak_of_initial (initialCoef d))

end Comma

/-! ### The bisimplicial set `S(Φ)` -/

section S

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable {P Q : Type w} [SmallCategory P] [SmallCategory Q] (Φ : P ⥤ Q)

/-- The outer level `p` of `S(Φ)`: `∐_{q₀ → ⋯ → q_p} 𝖡(P, Hom(q_p, Φ -))`. -/
abbrev SObj (p : ℕ) : SSet.{w} :=
  sig (fun σ : ComposableArrows Q p => barD (coef Φ (σ.obj (Fin.last p))))

/-- The outer operators: restrict the `Q`-chain and precompose the connecting arrow. -/
def SMap {p p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p) : SObj Φ p ⟶ SObj Φ p' where
  app _ := TypeCat.ofHom fun x =>
    ⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ x.1, ⟨x.2.1, tail x.1 θ ≫ x.2.2⟩⟩
  naturality m m' ψ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ x.1,
        ⟨(SimplexCategory.toCat.map ψ.unop).toFunctor ⋙ x.2.1,
          tail x.1 θ ≫ x.2.2 ≫ Φ.map (head x.2.1 ψ.unop)⟩⟩ : (SObj Φ p').obj m') =
      ⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ x.1,
        ⟨(SimplexCategory.toCat.map ψ.unop).toFunctor ⋙ x.2.1,
          (tail x.1 θ ≫ x.2.2) ≫ Φ.map (head x.2.1 ψ.unop)⟩⟩
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm)))

/-- **`S(Φ)_{p,r} = {(q₀ → ⋯ → q_p, a₀ → ⋯ → a_r, q_p ⟶ Φ a₀)}`.** -/
def S : BisSet.{w} where
  obj p := SObj Φ p.unop.len
  map θ := SMap Φ θ.unop
  map_id p := by
    ext m x
    change (⟨x.1, ⟨x.2.1, tail x.1 (𝟙 (SimplexCategory.mk p.unop.len)) ≫ x.2.2⟩⟩ :
      (SObj Φ p.unop.len).obj m) = x
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    change tail x.1 (𝟙 (SimplexCategory.mk p.unop.len)) ≫ x.2.2 = x.2.2
    rw [tail_id]; exact Category.id_comp _
  map_comp {p p' p''} θ θ' := by
    ext m x
    change (⟨(SimplexCategory.toCat.map (θ'.unop ≫ θ.unop)).toFunctor ⋙ x.1,
        ⟨x.2.1, tail x.1 (θ'.unop ≫ θ.unop) ≫ x.2.2⟩⟩ : (SObj Φ p''.unop.len).obj m) =
      ⟨(SimplexCategory.toCat.map θ'.unop).toFunctor ⋙
          (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1,
        ⟨x.2.1, tail ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1) θ'.unop ≫
          tail x.1 θ.unop ≫ x.2.2⟩⟩
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    change tail x.1 (θ'.unop ≫ θ.unop) ≫ x.2.2 =
      tail ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1) θ'.unop ≫ tail x.1 θ.unop ≫ x.2.2
    rw [tail_comp]; exact Category.assoc _ _ _

/-- The constant-in-the-inner-direction bisimplicial set of a simplicial set. -/
abbrev cOut (X : SSet.{w}) : BisSet.{w} := X ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The constant-in-the-outer-direction bisimplicial set. -/
abbrev cIn (X : SSet.{w}) : BisSet.{w} := (Functor.const SimplexCategoryᵒᵖ).obj X

/-- The projection to the `Q`-chains. -/
def πQ : S Φ ⟶ cOut (nerve Q) where
  app p := sigMap (fun σ => toPt _) ≫ sigPt _
  naturality _ _ _ := rfl

/-- The projection to the `P`-chains. -/
def πP : S Φ ⟶ cIn (nerve P) where
  app p := (⟨fun _ => TypeCat.ofHom fun x => x.2.1, fun _ _ _ => rfl⟩ :
    SObj Φ p.unop.len ⟶ nerve P)
  naturality _ _ _ := rfl

/-- The comparison `S(Φ) ⟶ S(𝟭_Q)`, applying `Φ` to the `P`-chain. -/
def sCmp : S Φ ⟶ S (𝟭 Q) where
  app p := (⟨fun _ => TypeCat.ofHom fun x => ⟨x.1, ⟨x.2.1 ⋙ Φ, x.2.2⟩⟩, fun _ _ _ => rfl⟩ :
    SObj Φ p.unop.len ⟶ SObj (𝟭 Q) p.unop.len)
  naturality _ _ _ := rfl

lemma sCmp_πQ : sCmp Φ ≫ πQ (𝟭 Q) = πQ Φ := rfl

lemma sCmp_πP : sCmp Φ ≫ πP (𝟭 Q) = πP Φ ≫ (Functor.const _).map (nerveMap Φ) := rfl

theorem πQ_app_weak (h : ∀ d, WContr (barD (coef Φ d))) (p : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence ((πQ Φ).app p) :=
  sig_proj_weak _ fun σ => h _

/-- The swap `S(Φ)_{•,r} ≅ ∐_{a₀ → ⋯ → a_r} Y_{Φ a₀}`. -/
def swap (r : SimplexCategoryᵒᵖ) :
    ((S Φ).flip).obj r ⟶ sig (fun τ : ComposableArrows P r.unop.len => overBar (Φ.obj (τ.obj 0))) where
  app _ := TypeCat.ofHom fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  naturality _ _ _ := rfl

instance (r : SimplexCategoryᵒᵖ) : IsIso (swap Φ r) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (swap Φ r) fun n => ?_
  rw [isIso_iff_bijective]
  exact Function.bijective_iff_has_inverse.2 ⟨fun y => ⟨y.2.1, ⟨y.1, y.2.2⟩⟩, fun _ => rfl,
    fun _ => rfl⟩

theorem πP_app_weak (r : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence (((flipFunctor _ _ _).map (πP Φ)).app r) := by
  have e : ((flipFunctor _ _ _).map (πP Φ)).app r =
      swap Φ r ≫ sigMap (fun τ => toPt _) ≫ sigPt _ := rfl
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    (sig_proj_weak _ fun τ => wcontr_overBar _)

/-- The diagonal of a constant bisimplicial set. -/
def diagCIn (X : SSet.{w}) : diag.obj (cIn X) ≅ X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun θ => by
    ext x
    rfl)

/-- **Theorem A for nerves**: if every comma nerve `N(q ↓ Φ)` is weakly contractible,
then `N Φ : N P ⟶ N Q` is a weak equivalence. -/
theorem theoremA (h : ∀ q : Q, WContr (nerve (StructuredArrow q Φ))) :
    SSetW.IsWeakEquivalence (nerveMap Φ) := by
  have hQΦ : SSetW.IsWeakEquivalence (diag.map (πQ Φ)) :=
    Diagonal.diag_weakEquivalence_of_levelwise _
      (πQ_app_weak Φ fun d => wcontr_barD_coef Φ d (h d))
  have hQ1 : SSetW.IsWeakEquivalence (diag.map (πQ (𝟭 Q))) :=
    Diagonal.diag_weakEquivalence_of_levelwise _ (πQ_app_weak (𝟭 Q) wcontr_barD_coef_id)
  have hs : SSetW.IsWeakEquivalence (diag.map (sCmp Φ)) := by
    refine SSetW.IsWeakEquivalence.of_comp_left hQ1 ?_
    rw [← Functor.map_comp, sCmp_πQ]
    exact hQΦ
  have hPΦ : SSetW.IsWeakEquivalence (diag.map (πP Φ)) :=
    Diagonal.diag_weakEquivalence_of_levelwise_inner _ (πP_app_weak Φ)
  have hP1 : SSetW.IsWeakEquivalence (diag.map (πP (𝟭 Q))) :=
    Diagonal.diag_weakEquivalence_of_levelwise_inner _ (πP_app_weak (𝟭 Q))
  have hc : SSetW.IsWeakEquivalence (diag.map ((Functor.const _).map (nerveMap Φ))) := by
    refine SSetW.IsWeakEquivalence.of_comp_right hPΦ ?_
    rw [← Functor.map_comp, ← sCmp_πP, Functor.map_comp]
    exact hs.comp hP1
  have e : nerveMap Φ = (diagCIn (nerve P)).inv ≫
      diag.map ((Functor.const _).map (nerveMap Φ)) ≫ (diagCIn (nerve Q)).hom := by
    ext n x
    rfl
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hc.comp (SSetW.isWeakEquivalence_of_isIso _))

end S

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA
