module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.WeakHomotopyEquivalence
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FilteredColimit
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.FilteredColimit
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits of weak equivalences

* `bijective_of_isColimit_types`: a map of filtered colimits of types induced by an objectwise
  bijective family is bijective;
* `kanW_colimMap`: for filtered diagrams of Kan complexes, an objectwise `KanW` map induces a
  `KanW` map of colimits (components and every positive homotopy group at every vertex).
-/

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open SSet KanCx

/-- A map between filtered colimits of types induced by an objectwise bijective natural family is
bijective. -/
lemma bijective_of_isColimit_types {J : Type*} [Category J] [IsFiltered J]
    {D₁ D₂ : J ⥤ Type w} {c₁ : Cocone D₁} {c₂ : Cocone D₂} (h₁ : IsColimit c₁)
    (h₂ : IsColimit c₂) (γ : ∀ j, D₁.obj j → D₂.obj j) (hγ : ∀ j, Function.Bijective (γ j))
    (hnat : ∀ {j k : J} (u : j ⟶ k) (a : D₁.obj j), γ k (D₁.map u a) = D₂.map u (γ j a))
    (m : c₁.pt → c₂.pt) (hm : ∀ j (a : D₁.obj j), m (c₁.ι.app j a) = c₂.ι.app j (γ j a)) :
    Function.Bijective m := by
  constructor
  · intro x x' hxx'
    obtain ⟨j, a, a', rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ h₁ x x'
    rw [hm, hm] at hxx'
    obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' h₂ _ _).1 hxx'
    rw [← hnat, ← hnat] at hu
    have := (hγ k).1 hu
    have e : ∀ b : D₁.obj j, c₁.ι.app k (D₁.map u b) = c₁.ι.app j b := fun b =>
      congrArg (fun φ => φ b) (congrArg ConcreteCategory.hom (c₁.w u))
    rw [← e a, ← e a', this]
  · intro y
    obtain ⟨j, b, rfl⟩ := Types.jointly_surjective_of_isColimit h₂ y
    obtain ⟨a, rfl⟩ := (hγ j).2 b
    exact ⟨_, hm j a⟩

section KanColimit

variable {J : Type u} [SmallCategory J] [IsFiltered J] {P R : J ⥤ SSet.{u}}
  [∀ j, KanComplex (P.obj j)] [∀ j, KanComplex (R.obj j)]

lemma app_comp_apply' {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    (a : X.obj n) : (f ≫ g).app n a = g.app n (f.app n a) := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]

lemma bijective_mapπ_iff_of_eq' {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] {n : ℕ}
    (f : X ⟶ Y) {x : X _⦋0⦌} {y y' : Y _⦋0⦌} (h : f.app _ x = y) (h' : f.app _ x = y') :
    Function.Bijective (mapπ (n := n) f h) ↔ Function.Bijective (mapπ (n := n) f h') := by
  subst h; subst h'; rfl

/-- **Filtered colimits of `KanW` maps of Kan complexes are `KanW`.** -/
theorem kanW_colimMap (β : P ⟶ R) (hβ : ∀ j, KanW (β.app j)) : KanW (colimMap β) := by
  refine ⟨?_, fun n x => ?_⟩
  · refine bijective_of_isColimit_types (isColimit_π₀Cocone P) (isColimit_π₀Cocone R)
      (fun j => mapπ₀ (β.app j)) (fun j => (hβ j).1) ?_ (mapπ₀ (colimMap β)) ?_
    · intro j k u (a : (P.obj j).π₀)
      change mapπ₀ (β.app k) (mapπ₀ (P.map u) a) = mapπ₀ (R.map u) (mapπ₀ (β.app j) a)
      rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, β.naturality]
    · intro j (a : (P.obj j).π₀)
      change mapπ₀ (colimMap β) (mapπ₀ (colimit.ι P j) a) =
        mapπ₀ (colimit.ι R j) (mapπ₀ (β.app j) a)
      rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, ι_colimMap]
  · obtain ⟨j₀, x₀, rfl⟩ := exists_rep P _ x
    have h0 : (colimMap β).app _ ((colimit.ι P j₀).app _ x₀) =
        (colimit.ι R j₀).app _ ((β.app j₀).app _ x₀) := by
      rw [← app_comp_apply', ι_colimMap, app_comp_apply']
    rw [bijective_mapπ_iff_of_eq' _ rfl h0]
    have hk : ∀ k : Under j₀, (β.app k.right).app _ (xU j₀ x₀ k) =
        xU j₀ ((β.app j₀).app _ x₀) k := fun k => by
      change (β.app k.right).app _ ((P.map k.hom).app _ x₀) =
        (R.map k.hom).app _ ((β.app j₀).app _ x₀)
      rw [← app_comp_apply', ← app_comp_apply', β.naturality]
    refine bijective_of_isColimit_types (isColimit_πUnderCocone (F := P) (n + 1) j₀ x₀)
      (isColimit_πUnderCocone (F := R) (n + 1) j₀ ((β.app j₀).app _ x₀))
      (fun k => mapπ (β.app k.right) (hk k))
      (fun k => (bijective_mapπ_iff_of_eq' _ rfl (hk k)).1 ((hβ k.right).2 n _)) ?_ _ ?_
    · intro k k' g a
      obtain ⟨p, rfl⟩ := π.mk_surjective a
      change π.mk (push _ _ (push _ _ p)) = π.mk (push _ _ (push _ _ p))
      congr 1
      ext : 1
      change (p.map ≫ P.map g.right) ≫ β.app k'.right = (p.map ≫ β.app k.right) ≫ R.map g.right
      exact (Category.assoc _ _ _).trans ((congrArg (p.map ≫ ·) (β.naturality g.right)).trans
        (Category.assoc _ _ _).symm)
    · intro k a
      obtain ⟨p, rfl⟩ := π.mk_surjective a
      change π.mk (push _ _ (push _ _ p)) = π.mk (push _ _ (push _ _ p))
      congr 1
      ext : 1
      change (p.map ≫ colimit.ι P k.right) ≫ colimMap β =
        (p.map ≫ β.app k.right) ≫ colimit.ι R k.right
      exact (Category.assoc _ _ _).trans ((congrArg (p.map ≫ ·) (ι_colimMap β k.right)).trans
        (Category.assoc _ _ _).symm)

end KanColimit

/-! ### `Sing |-|` commutes with filtered colimits of monomorphisms -/

section Sing

variable {J : Type u} [SmallCategory J] [IsFiltered J]

/-- `Q = Sing ∘ |-|`. -/
noncomputable abbrev QSing : SSet.{u} ⥤ SSet.{u} := SSet.toTop ⋙ TopCat.toSSet

lemma kanW_iff_isWeakEquivalence {K L : SSet.{u}} [KanComplex K] [KanComplex L] (f : K ⟶ L) :
    KanW f ↔ SSetW.IsWeakEquivalence f := by
  rw [← SimplicialModelFunctionComplex.riouW_iff_kanW, SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence]

/-- A map is a weak equivalence iff `Sing |f|` is. -/
lemma isWeakEquivalence_of_QSing {K L : SSet.{u}} (f : K ⟶ L)
    (h : SSetW.IsWeakEquivalence (QSing.map f)) : SSetW.IsWeakEquivalence f := by
  have hk := (kanW_iff_isWeakEquivalence (QSing.map f)).2 h
  exact (kanW_sing_iff (SSet.toTop.map f)).1 hk

lemma isWeakEquivalence_QSing {K L : SSet.{u}} (f : K ⟶ L) (h : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (QSing.map f) :=
  (kanW_iff_isWeakEquivalence (QSing.map f)).1 ((kanW_sing_iff (SSet.toTop.map f)).2 h)

/-- The legs of a filtered colimit of monomorphisms are monomorphisms. -/
lemma mono_colimit_ι (F : J ⥤ SSet.{u}) (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f)) (j : J) :
    Mono (colimit.ι F j) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro a b h
  obtain ⟨k, u, hu⟩ := exists_eq_of_ι F a b h
  have := (NatTrans.mono_iff_mono_app _).1 (hF u) n
  exact (CategoryTheory.mono_iff_injective _).1 this hu

lemma toSSet_map_injective {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : Function.Injective f)
    (n : SimplexCategoryᵒᵖ) : Function.Injective ((TopCat.toSSet.map f).app n) := by
  intro a b h
  apply (X.toSSetObjEquiv n).injective
  ext t
  apply hf
  exact congrArg (fun z => Y.toSSetObjEquiv n z t) h

/-- **`Sing |-|` commutes with filtered colimits of monomorphisms.** -/
theorem isIso_colimit_post_QSing (F : J ⥤ SSet.{u}) (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f)) :
    IsIso (colimit.post F QSing) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  have hE := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n)
    (colimit.isColimit (F ⋙ QSing))
  have hpost : ∀ (j : J) (a : ((F ⋙ QSing).obj j).obj n),
      (colimit.post F QSing).app n ((colimit.ι (F ⋙ QSing) j).app n a) =
        (QSing.map (colimit.ι F j)).app n a := fun j a => by
    rw [← app_comp_apply', colimit.ι_post]
  constructor
  · intro x x' hxx'
    obtain ⟨j, a, a', rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hE x x'
    change (colimit.post F QSing).app n ((colimit.ι (F ⋙ QSing) j).app n a) =
      (colimit.post F QSing).app n ((colimit.ι (F ⋙ QSing) j).app n a') at hxx'
    rw [hpost, hpost] at hxx'
    have := mono_colimit_ι F hF j
    have hinj : Function.Injective (SSet.toTop.map (colimit.ι F j)) :=
      (ClosedMono.isClosedEmbedding_toTop_map (colimit.ι F j)).injective
    rw [toSSet_map_injective _ hinj n hxx']
  · intro σ
    let g := (TopCat.toSSetObjEquiv _ n) σ
    obtain ⟨A, hA, g', hg'⟩ := CompactFactor.compact_factor g
    obtain ⟨j, h, hh⟩ := KanCx.exists_factor F (A : SSet.{u}) A.ι
    let σ' : ((F ⋙ QSing).obj j).obj n :=
      (TopCat.toSSetObjEquiv _ n).symm ((SSet.toTop.map h).hom.comp g')
    refine ⟨(colimit.ι (F ⋙ QSing) j).app n σ', ?_⟩
    rw [hpost]
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t
    change (SSet.toTop.map (colimit.ι F j)) ((SSet.toTop.map h) (g' t)) = g t
    rw [← hg' t, ← hh, Functor.map_comp]
    rfl

/-- **Filtered colimits of monomorphisms preserve weak equivalences.** For filtered diagrams
`F, G : J ⥤ SSet` with monomorphic transition maps and an objectwise weak equivalence
`α : F ⟶ G`, the induced map of colimits is a weak equivalence. No Kan hypothesis. -/
theorem isWeakEquivalence_colimMap_of_mono {F G : J ⥤ SSet.{u}}
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f)) (hG : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (G.map f))
    (α : F ⟶ G) (hα : ∀ j, SSetW.IsWeakEquivalence (α.app j)) :
    SSetW.IsWeakEquivalence (colimMap α) := by
  apply isWeakEquivalence_of_QSing
  have : ∀ j, KanComplex ((F ⋙ QSing).obj j) := fun j =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj _))
  have : ∀ j, KanComplex ((G ⋙ QSing).obj j) := fun j =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj _))
  have : KanComplex (colimit (F ⋙ QSing)) := kanComplex_colimit _
  have : KanComplex (colimit (G ⋙ QSing)) := kanComplex_colimit _
  have h1 : KanW (colimMap (Functor.whiskerRight α QSing)) :=
    kanW_colimMap (Functor.whiskerRight α QSing) fun j => (kanW_iff_isWeakEquivalence _).2 (isWeakEquivalence_QSing _ (hα j))
  have h1' := (kanW_iff_isWeakEquivalence _).1 h1
  have := isIso_colimit_post_QSing F hF
  have := isIso_colimit_post_QSing G hG
  have e : QSing.map (colimMap α) = inv (colimit.post F QSing) ≫
      colimMap (Functor.whiskerRight α QSing) ≫ colimit.post G QSing := by
    rw [IsIso.eq_inv_comp]
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc, colimit.ι_post, ← Functor.map_comp, ι_colimMap, ι_colimMap_assoc,
      colimit.ι_post, Functor.whiskerRight_app, Functor.map_comp]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (h1'.comp (SSetW.isWeakEquivalence_of_isIso _))

end Sing

/-! ### Filtered unions of simplicial subobjects -/

section Union

set_option linter.unusedSectionVars false

variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]

/-- The diagram `i ↦ A i` of a monotone family of subcomplexes. -/
@[simps]
def unionDiagram {X : SSet.{u}} (A : I → X.Subcomplex) (hA : Monotone A) : I ⥤ SSet.{u} where
  obj i := A i
  map h := Subcomplex.homOfLE (hA h.le)

/-- The union `⋃ A i` as a cocone. -/
@[simps]
def unionCocone {X : SSet.{u}} (A : I → X.Subcomplex) (hA : Monotone A) :
    Cocone (unionDiagram A hA) where
  pt := (⨆ i, A i : X.Subcomplex)
  ι := { app := fun i => Subcomplex.homOfLE (le_iSup A i) }

/-- **The union is the actual degreewise colimit.** -/
noncomputable def isColimitUnionCocone {X : SSet.{u}} (A : I → X.Subcomplex) (hA : Monotone A) :
    IsColimit (unionCocone A hA) := by
  refine evaluationJointlyReflectsColimits _ fun n => ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) (fun i a b hab => ?_)
  · obtain ⟨x, hx⟩ := x
    have hx' : x ∈ ⋃ i, (A i).obj n := by rwa [← Subfunctor.iSup_obj]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx'
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  · have hinj : Function.Injective ((Subcomplex.homOfLE (le_iSup A i)).app n) :=
      (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
        (Subcomplex.mono_homOfLE (le_iSup A i)) n)
    have hab' : a = b := hinj hab
    exact ⟨i, 𝟙 i, by rw [hab']⟩

lemma mono_unionDiagram_map {X : SSet.{u}} (A : I → X.Subcomplex) (hA : Monotone A)
    ⦃i j : I⦄ (h : i ⟶ j) : Mono ((unionDiagram A hA).map h) :=
  Subcomplex.mono_homOfLE (hA h.le)

/-- The map of unions induced by a compatible family `f i : A i ⟶ B i`. -/
noncomputable def unionMap {X Y : SSet.{u}} (A : I → X.Subcomplex) (hA : Monotone A)
    (B : I → Y.Subcomplex) (hB : Monotone B) (f : ∀ i, (A i : SSet.{u}) ⟶ (B i : SSet.{u}))
    (hf : ∀ ⦃i j : I⦄ (h : i ≤ j), Subcomplex.homOfLE (hA h) ≫ f j = f i ≫ Subcomplex.homOfLE (hB h)) :
    ((⨆ i, A i : X.Subcomplex) : SSet.{u}) ⟶ ((⨆ i, B i : Y.Subcomplex) : SSet.{u}) :=
  (isColimitUnionCocone A hA).desc ⟨_,
    { app := fun i => f i ≫ Subcomplex.homOfLE (le_iSup B i)
      naturality := fun i j h => by
        have aux : Subcomplex.homOfLE (hA h.le) ≫ f j ≫ Subcomplex.homOfLE (le_iSup B j) =
            f i ≫ Subcomplex.homOfLE (le_iSup B i) := by
          rw [reassoc_of% (hf h.le), Subcomplex.homOfLE_comp]
        exact aux.trans (Category.comp_id _).symm }⟩

lemma homOfLE_unionMap {X Y : SSet.{u}} (A : I → X.Subcomplex) (hA : Monotone A)
    (B : I → Y.Subcomplex) (hB : Monotone B) (f : ∀ i, (A i : SSet.{u}) ⟶ (B i : SSet.{u}))
    (hf : ∀ ⦃i j : I⦄ (h : i ≤ j), Subcomplex.homOfLE (hA h) ≫ f j = f i ≫ Subcomplex.homOfLE (hB h))
    (i : I) : Subcomplex.homOfLE (le_iSup A i) ≫ unionMap A hA B hB f hf =
      f i ≫ Subcomplex.homOfLE (le_iSup B i) :=
  (isColimitUnionCocone A hA).fac _ i

/-- **Filtered unions preserve weak equivalences**. For directed families of simplicial subobjects
`A i ⊆ X`, `B i ⊆ Y` indexed by a small directed poset and a compatible family of weak
equivalences `f i : A i ⟶ B i`, the induced map `⋃ A i ⟶ ⋃ B i` of actual degreewise colimits
is a weak equivalence. Neither the objects nor the inclusions are assumed Kan. -/
theorem isWeakEquivalence_unionMap {X Y : SSet.{u}} (A : I → X.Subcomplex) (hA : Monotone A)
    (B : I → Y.Subcomplex) (hB : Monotone B) (f : ∀ i, (A i : SSet.{u}) ⟶ (B i : SSet.{u}))
    (hf : ∀ ⦃i j : I⦄ (h : i ≤ j), Subcomplex.homOfLE (hA h) ≫ f j = f i ≫ Subcomplex.homOfLE (hB h))
    (hw : ∀ i, SSetW.IsWeakEquivalence (f i)) :
    SSetW.IsWeakEquivalence (unionMap A hA B hB f hf) := by
  let α : unionDiagram A hA ⟶ unionDiagram B hB :=
    { app := f
      naturality := fun i j h => hf h.le }
  have hα := isWeakEquivalence_colimMap_of_mono (mono_unionDiagram_map A hA)
    (mono_unionDiagram_map B hB) α hw
  let eA := (isColimitUnionCocone A hA).coconePointUniqueUpToIso (colimit.isColimit _)
  let eB := (isColimitUnionCocone B hB).coconePointUniqueUpToIso (colimit.isColimit _)
  have e : unionMap A hA B hB f hf = eA.hom ≫ colimMap α ≫ eB.inv := by
    apply (isColimitUnionCocone A hA).hom_ext
    intro i
    have h1 : (unionCocone A hA).ι.app i ≫ eA.hom = colimit.ι _ i :=
      IsColimit.comp_coconePointUniqueUpToIso_hom _ _ i
    have h2 : colimit.ι (unionDiagram B hB) i ≫ eB.inv = (unionCocone B hB).ι.app i :=
      IsColimit.comp_coconePointUniqueUpToIso_inv _ _ i
    have key : (unionCocone A hA).ι.app i ≫ eA.hom ≫ colimMap α ≫ eB.inv =
        α.app i ≫ (unionCocone B hB).ι.app i :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ colimMap α ≫ eB.inv) h1)).trans
        ((ι_colimMap_assoc α i eB.inv).trans (congrArg (α.app i ≫ ·) h2))
    exact (homOfLE_unionMap A hA B hB f hf i).trans key.symm
  have hA' : SSetW.IsWeakEquivalence eA.hom := SSetW.isWeakEquivalence_of_isIso eA.hom
  have hB' : SSetW.IsWeakEquivalence eB.inv := SSetW.isWeakEquivalence_of_isIso eB.inv
  rw [e]
  exact hA'.comp (hα.comp hB')

end Union

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
