module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Pullbacks
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeZero
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EtaleLocalHomeomorph
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.Pointed
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.Faithful
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.SimplyConnected
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous maps of étale covers are algebraic (given the clopen comparison)

`PtClopenAlgebraic t`: every clopen subset of `Pt t` is cut out by a clopen subset of the scheme,
through `ptEval`. This is the form in which the analytic/Zariski component comparison
(`AnalyticPathComponents`) is used here.

Let `f₁ : X₁ ⟶ S`, `f₂ : X₂ ⟶ S` and `s : S ⟶ Spec ℂ`. Assume `f₂` is finite étale, `f₂ ≫ s` is
separated and `f₁ ≫ s` is locally of finite type. Let `σ : Pt X₁ → Pt X₂` be continuous over `Pt S`.

* `graphPt σ`: the graph of `σ` as a section of `Pt (X₁ ×_S X₂) → Pt X₁`. Its range is clopen
  (`isClopen_range_graphPt`): open as a section of a local homeomorphism, closed since `Pt X₂` is
  Hausdorff;
* **`exists_hom_of_continuous`**: given `PtClopenAlgebraic` for `X₁ ×_S X₂`, there is
  `u : X₁ ⟶ X₂` over `S` with `a ≫ u = σ a` for every complex point `a`. The clopen subscheme
  `V'` cut out by the graph maps to `X₁` by an étale monomorphism (its diagonal is an open and
  closed immersion containing all closed points). It is therefore an open immersion, and it is
  surjective (clopen image containing all closed points), hence an isomorphism. Uniqueness is
  `eq_of_comp_point_eq`.

**`ptClopenAlgebraic_of_pathComponents`**: for a Noetherian `Z`,
`AnalyticPathComponents Z` implies `PtClopenAlgebraic Z.hom`. A clopen set of points is a union of
path components, hence of Zariski components, and unions of connected components of a Noetherian
space are clopen (`isClopen_preimage_mk`). **`existsUnique_hom_of_continuous_of_pathComponents`**
is the resulting full faithfulness with that premise, and
**`existsUnique_overHom_of_continuous`** is its form for `ptFunctor` on `Over Spec ℂ`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Clopen subsets of complex points are algebraic.** -/
def PtClopenAlgebraic {V : Scheme.{0}} (t : V ⟶ SpecC) : Prop :=
  ∀ C : Set (Pt t), IsClopen C → ∃ U : V.Opens, IsClosed (U : Set V) ∧ C = {y | ptEval t y ∈ U}

section full

variable {X₁ X₂ S : Scheme.{0}} (s : S ⟶ SpecC) (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)
  (σ : Pt (f₁ ≫ s) → Pt (f₂ ≫ s)) (hσ : ∀ a, (σ a).1 ≫ f₂ = a.1 ≫ f₁)

/-- The structure map of `X₁ ×_S X₂`. -/
abbrev vStr : pullback f₁ f₂ ⟶ SpecC := pullback.fst f₁ f₂ ≫ f₁ ≫ s

/-- **The graph of `σ`**, as complex points of `X₁ ×_S X₂`. -/
def graphPt (a : Pt (f₁ ≫ s)) : Pt (vStr s f₁ f₂) :=
  (fibPtHomeomorph s f₁ f₂).symm ⟨(a, σ a), (hσ a).symm⟩

include hσ in
lemma graphPt_fst (a : Pt (f₁ ≫ s)) : (graphPt s f₁ f₂ σ hσ a).1 ≫ pullback.fst f₁ f₂ = a.1 :=
  pullback.lift_fst _ _ _

include hσ in
lemma graphPt_snd (a : Pt (f₁ ≫ s)) : (graphPt s f₁ f₂ σ hσ a).1 ≫ pullback.snd f₁ f₂ = (σ a).1 :=
  pullback.lift_snd _ _ _

/-- The first projection on points. -/
abbrev pr₁ : Pt (vStr s f₁ f₂) → Pt (f₁ ≫ s) := Pt.map _ (pullback.fst f₁ f₂) rfl

/-- The second projection on points. -/
abbrev pr₂ : Pt (vStr s f₁ f₂) → Pt (f₂ ≫ s) := Pt.map _ (pullback.snd f₁ f₂) (snd_str s f₁ f₂)

lemma range_graphPt : Set.range (graphPt s f₁ f₂ σ hσ) =
    {y | pr₂ s f₁ f₂ y = σ (pr₁ s f₁ f₂ y)} := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    have h1 : pr₁ s f₁ f₂ (graphPt s f₁ f₂ σ hσ a) = a := Subtype.ext (graphPt_fst s f₁ f₂ σ hσ a)
    change pr₂ s f₁ f₂ (graphPt s f₁ f₂ σ hσ a) = σ (pr₁ s f₁ f₂ (graphPt s f₁ f₂ σ hσ a))
    rw [h1]
    exact Subtype.ext (graphPt_snd s f₁ f₂ σ hσ a)
  · intro hy
    refine ⟨pr₁ s f₁ f₂ y, Subtype.ext (pullback.hom_ext ?_ ?_)⟩
    · exact graphPt_fst s f₁ f₂ σ hσ _
    · rw [graphPt_snd]
      exact congrArg Subtype.val hy.symm

variable [Etale f₂] [IsSeparated (f₂ ≫ s)]

include hσ in
lemma isClopen_range_graphPt (hσc : Continuous σ) : IsClopen (Set.range (graphPt s f₁ f₂ σ hσ)) := by
  have hc1 : Continuous (pr₁ s f₁ f₂) := continuous_Pt_map _ _ _ _
  have hc2 : Continuous (pr₂ s f₁ f₂) := continuous_Pt_map _ _ _ _
  have hg : Continuous (graphPt s f₁ f₂ σ hσ) :=
    (fibPtHomeomorph s f₁ f₂).symm.continuous.comp
      ((continuous_id.prodMk hσc).subtype_mk _)
  have hloc : IsLocalHomeomorph (pr₁ s f₁ f₂) :=
    isLocalHomeomorph_Pt_map_of_etale _ _ (pullback.fst f₁ f₂) rfl
  have : T2Space (Pt (f₂ ≫ s)) := t2Space_Pt (f₂ ≫ s)
  refine ⟨?_, ?_⟩
  · rw [range_graphPt]
    exact isClosed_eq hc2 (hσc.comp hc1)
  · rw [← Set.image_univ]
    exact isOpenMap_of_section hloc hg (fun a => Subtype.ext (graphPt_fst s f₁ f₂ σ hσ a)) _
      isOpen_univ

end full

section main

variable {X₁ X₂ S : Scheme.{0}} (s : S ⟶ SpecC) (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)
  [IsFinite f₂] [Etale f₂] [IsSeparated (f₂ ≫ s)] [LocallyOfFiniteType (f₁ ≫ s)]

/-- **Continuous maps of étale covers are algebraic**, given the clopen comparison for the fibre
product. -/
theorem exists_hom_of_continuous (σ : Pt (f₁ ≫ s) → Pt (f₂ ≫ s)) (hσc : Continuous σ)
    (hσ : ∀ a, (σ a).1 ≫ f₂ = a.1 ≫ f₁) (hH : PtClopenAlgebraic (vStr s f₁ f₂)) :
    ∃ u : X₁ ⟶ X₂, u ≫ f₂ = f₁ ∧ ∀ a : Pt (f₁ ≫ s), a.1 ≫ u = (σ a).1 := by
  obtain ⟨U, hUc, hU⟩ := hH _ (isClopen_range_graphPt s f₁ f₂ σ hσ hσc)
  have hmem : ∀ y : Pt (vStr s f₁ f₂), ptEval _ y ∈ U →
      y ∈ Set.range (graphPt s f₁ f₂ σ hσ) := fun y hy => by
    rw [hU]
    exact hy
  have hgU : ∀ a, ptEval _ (graphPt s f₁ f₂ σ hσ a) ∈ U := fun a => by
    have : graphPt s f₁ f₂ σ hσ a ∈ Set.range (graphPt s f₁ f₂ σ hσ) := ⟨a, rfl⟩
    rw [hU] at this
    exact this
  let ι := U.ι
  let q : U.toScheme ⟶ X₁ := ι ≫ pullback.fst f₁ f₂
  have hrange : ∀ y : Pt (vStr s f₁ f₂), ptEval _ y ∈ U → Set.range y.1 ⊆ Set.range ι := by
    rintro y hy _ ⟨c, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : c = default := Subsingleton.elim _ _
    rw [this]
    exact hy
  -- the lifted graph points
  let l : Pt (f₁ ≫ s) → (SpecC ⟶ U.toScheme) := fun a =>
    IsOpenImmersion.lift ι (graphPt s f₁ f₂ σ hσ a).1 (hrange _ (hgU a))
  have hlι : ∀ a, l a ≫ ι = (graphPt s f₁ f₂ σ hσ a).1 := fun a => IsOpenImmersion.lift_fac _ _ _
  have hlq : ∀ a, l a ≫ q = a.1 := fun a => by
    rw [← Category.assoc, hlι]
    exact graphPt_fst s f₁ f₂ σ hσ a
  -- `q` is a monomorphism
  have hmono : Mono q := by
    rw [← pullback.isIso_diagonal_iff]
    let t := pullback.fst q q ≫ q ≫ f₁ ≫ s
    have : JacobsonSpace ↥(pullback q q : Scheme.{0}) := LocallyOfFiniteType.jacobsonSpace t
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨?_⟩⟩
    let D := pullback.diagonal q
    have hop : IsOpen (Set.range D) := D.isOpenEmbedding.isOpen_range
    have hpt : closedPoints ↥(pullback q q : Scheme.{0}) ⊆ Set.range D := fun z hz => by
      let c := pointOfClosedPoint t z hz
      have hc : c ≫ t = 𝟙 _ := pointOfClosedPoint_comp t z hz
      let a := c ≫ pullback.fst q q
      let b := c ≫ pullback.snd q q
      have hab : a ≫ q = b ≫ q := by
        simp only [a, b, Category.assoc, pullback.condition]
      have hya : (a ≫ ι) ≫ vStr s f₁ f₂ = 𝟙 _ := by
        simpa only [a, q, t, Category.assoc] using hc
      have hyb : (b ≫ ι) ≫ vStr s f₁ f₂ = 𝟙 _ := by
        have : (b ≫ ι) ≫ vStr s f₁ f₂ = (a ≫ ι) ≫ vStr s f₁ f₂ := by
          simp only [vStr, Category.assoc]
          rw [← Category.assoc ι, ← Category.assoc b, ← Category.assoc a]
          exact congrArg (· ≫ f₁ ≫ s) hab.symm
        rw [this, hya]
      let ya : Pt (vStr s f₁ f₂) := ⟨a ≫ ι, hya⟩
      let yb : Pt (vStr s f₁ f₂) := ⟨b ≫ ι, hyb⟩
      have hU' : ∀ d : SpecC ⟶ U.toScheme, (d ≫ ι) default ∈ U := fun d => by
        have : (d ≫ ι) default ∈ Set.range ι := ⟨d default, rfl⟩
        rwa [Scheme.Opens.range_ι] at this
      obtain ⟨a', ha'⟩ := hmem ya (hU' a)
      obtain ⟨b', hb'⟩ := hmem yb (hU' b)
      have h1 : a' = b' := by
        apply Subtype.ext
        rw [← graphPt_fst s f₁ f₂ σ hσ a', ← graphPt_fst s f₁ f₂ σ hσ b', ha', hb']
        change (a ≫ ι) ≫ pullback.fst f₁ f₂ = (b ≫ ι) ≫ pullback.fst f₁ f₂
        simpa only [q, Category.assoc] using hab
      have hab' : a = b := by
        have : ya = yb := by rw [← ha', ← hb', h1]
        exact (cancel_mono ι).1 (congrArg Subtype.val this)
      have hcD : a ≫ D = c := by
        apply pullback.hom_ext
        · simp only [D, a, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        · simp only [D, Category.assoc, pullback.diagonal_snd, Category.comp_id]
          exact hab'
      refine ⟨a default, ?_⟩
      change (a ≫ D) default = z
      rw [hcD]
      exact pointOfClosedPoint_apply t z hz _
    intro x
    by_contra hx
    obtain ⟨y, hyC, hyc⟩ := nonempty_inter_closedPoints (Z := (Set.range D)ᶜ) ⟨x, hx⟩
      hop.isClosed_compl.isLocallyClosed
    exact hyC (hpt hyc)
  have hoi : IsOpenImmersion q := IsOpenImmersion.of_flat_of_mono q
  -- `q` is surjective
  have hsurj : Surjective q := by
    have : JacobsonSpace X₁ := LocallyOfFiniteType.jacobsonSpace (f₁ ≫ s)
    refine ⟨?_⟩
    have hop : IsOpen (Set.range q) := q.isOpenEmbedding.isOpen_range
    have hcl : IsClosed (Set.range q) := by
      have h : Set.range q = pullback.fst f₁ f₂ '' Set.range ι := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨ι y, ⟨y, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨y, rfl⟩
      rw [h, Scheme.Opens.range_ι]
      exact (pullback.fst f₁ f₂).isClosedMap _ hUc
    have hpt : closedPoints X₁ ⊆ Set.range q := fun x hx => by
      let a : Pt (f₁ ≫ s) := ⟨pointOfClosedPoint (f₁ ≫ s) x hx, pointOfClosedPoint_comp _ x hx⟩
      refine ⟨l a default, ?_⟩
      change (l a ≫ q) default = x
      rw [hlq]
      exact pointOfClosedPoint_apply (f₁ ≫ s) x hx _
    intro x
    by_contra hx
    obtain ⟨y, hyC, hyc⟩ := nonempty_inter_closedPoints (Z := (Set.range q)ᶜ) ⟨x, hx⟩
      hop.isClosed_compl.isLocallyClosed
    exact hyC (hpt hyc)
  have hiso : IsIso q := (isIso_iff_isOpenImmersion_and_surjective q).2 ⟨hoi, hsurj⟩
  refine ⟨inv q ≫ ι ≫ pullback.snd f₁ f₂, ?_, fun a => ?_⟩
  · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc ι]
    exact IsIso.inv_hom_id_assoc q f₁
  · have h1 : a.1 ≫ inv q = l a := by
      rw [← hlq a, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, h1, ← Category.assoc, hlι]
    exact graphPt_snd s f₁ f₂ σ hσ a

/-- **Full faithfulness of complex points on finite étale covers** (given the clopen
comparison): a continuous map over `Pt S` comes from a unique morphism over `S`. -/
theorem existsUnique_hom_of_continuous (σ : Pt (f₁ ≫ s) → Pt (f₂ ≫ s)) (hσc : Continuous σ)
    (hσ : ∀ a, (σ a).1 ≫ f₂ = a.1 ≫ f₁) (hH : PtClopenAlgebraic (vStr s f₁ f₂)) :
    ∃! u : X₁ ⟶ X₂, u ≫ f₂ = f₁ ∧ ∀ a : Pt (f₁ ≫ s), a.1 ≫ u = (σ a).1 := by
  obtain ⟨u, hu, hua⟩ := exists_hom_of_continuous s f₁ f₂ σ hσc hσ hH
  refine ⟨u, ⟨hu, hua⟩, fun v ⟨hv, hva⟩ => ?_⟩
  refine eq_of_comp_point_eq (f₁ ≫ s) f₂ (hv.trans hu.symm) fun p hp => ?_
  rw [hva ⟨p, hp⟩, hua ⟨p, hp⟩]

end main

section clopen

open TopologicalSpace

/-- In a Noetherian space connected components are open. -/
lemma isOpen_connectedComponent_of_noetherian {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (x : X) : IsOpen (connectedComponent x) := by
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := X)
  have h : (connectedComponent x)ᶜ =
      ⋃ Z ∈ {Z ∈ irreducibleComponents X | Disjoint Z (connectedComponent x)}, Z := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
        mem_irreducibleComponent⟩
      rw [Set.disjoint_iff]
      rintro z ⟨hz, hzx⟩
      apply hy
      have h1 := (isIrreducible_irreducibleComponent (x := y)).isConnected.isPreconnected.subset_connectedComponent
        hz
      rw [← connectedComponent_eq hzx] at h1
      exact h1 mem_irreducibleComponent
    · rintro ⟨Z, ⟨-, hZ⟩, hyZ⟩ hyx
      exact Set.disjoint_left.1 hZ hyZ hyx
  rw [← isClosed_compl_iff, h]
  exact (hfin.subset (Set.sep_subset _ _)).isClosed_biUnion fun Z hZ =>
    isClosed_of_mem_irreducibleComponents Z hZ.1

/-- In a Noetherian space every union of connected components is clopen. -/
lemma isClopen_preimage_mk {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (S : Set (ConnectedComponents X)) : IsClopen (ConnectedComponents.mk ⁻¹' S) := by
  have hopen : ∀ T : Set (ConnectedComponents X), IsOpen (ConnectedComponents.mk ⁻¹' T) := by
    intro T
    have h : ConnectedComponents.mk ⁻¹' T = ⋃ x ∈ ConnectedComponents.mk ⁻¹' T,
        connectedComponent x := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
      constructor
      · intro hy
        exact ⟨y, hy, mem_connectedComponent⟩
      · rintro ⟨x, hx, hyx⟩
        rwa [ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hyx).symm]
    rw [h]
    exact isOpen_biUnion fun x _ => isOpen_connectedComponent_of_noetherian x
  refine ⟨?_, hopen S⟩
  rw [← isOpen_compl_iff, ← Set.preimage_compl]
  exact hopen _

/-- **The clopen comparison from the path-component comparison** (Noetherian schemes). -/
theorem ptClopenAlgebraic_of_pathComponents (Z : Over SpecC) [NoetherianSpace Z.left]
    (h : AnalyticPathComponents Z) : PtClopenAlgebraic Z.hom := by
  intro C hC
  let S : Set (_root_.ConnectedComponents Z.left) :=
    (fun y => _root_.ConnectedComponents.mk (ptEval Z.hom y)) '' C
  have hS := isClopen_preimage_mk S
  refine ⟨⟨_, hS.isOpen⟩, hS.isClosed, ?_⟩
  ext y
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    have hj : Joined x y := (h.2 x y).2 hxy
    obtain ⟨γ⟩ := hj
    have hsub : Set.range γ ⊆ C :=
      (isConnected_range γ.continuous).isPreconnected.subset_isClopen hC
        ⟨x, ⟨0, γ.source⟩, hx⟩
    exact hsub ⟨1, γ.target⟩

end clopen

section pathComponents

variable {X₁ X₂ S : Scheme.{0}} (s : S ⟶ SpecC) (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)
  [IsFinite f₂] [Etale f₂] [IsSeparated (f₂ ≫ s)] [LocallyOfFiniteType (f₁ ≫ s)]
  [TopologicalSpace.NoetherianSpace ↥(pullback f₁ f₂ : Scheme.{0})]

/-- **Full faithfulness of complex points on finite étale covers**, given the
path-component comparison for the Noetherian fibre product. -/
theorem existsUnique_hom_of_continuous_of_pathComponents
    (hpc : AnalyticPathComponents (Over.mk (vStr s f₁ f₂)))
    (σ : Pt (f₁ ≫ s) → Pt (f₂ ≫ s)) (hσc : Continuous σ) (hσ : ∀ a, (σ a).1 ≫ f₂ = a.1 ≫ f₁) :
    ∃! u : X₁ ⟶ X₂, u ≫ f₂ = f₁ ∧ ∀ a : Pt (f₁ ≫ s), a.1 ≫ u = (σ a).1 := by
  have : TopologicalSpace.NoetherianSpace (Over.mk (vStr s f₁ f₂)).left :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace ↥(pullback f₁ f₂ : Scheme.{0}))
  exact existsUnique_hom_of_continuous s f₁ f₂ σ hσc hσ
    (ptClopenAlgebraic_of_pathComponents _ hpc)

end pathComponents

section overForm

variable {Z W₁ W₂ : Over SpecC} (g₁ : W₁ ⟶ Z) (g₂ : W₂ ⟶ Z)
  [IsFinite g₂.left] [Etale g₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₁.hom]
  [TopologicalSpace.NoetherianSpace ↥(pullback g₁.left g₂.left : Scheme.{0})]

/-- **Full faithfulness of `ptFunctor` on finite étale covers over `Spec ℂ`**, given the
path-component comparison for `W₁ ×_Z W₂`. -/
theorem existsUnique_overHom_of_continuous
    (hpc : AnalyticPathComponents (Over.mk (vStr Z.hom g₁.left g₂.left)))
    (σ : ptFunctor.obj W₁ → ptFunctor.obj W₂) (hσc : Continuous σ)
    (hσ : ∀ a, ptFunctor.map g₂ (σ a) = ptFunctor.map g₁ a) :
    ∃! u : W₁ ⟶ W₂, u ≫ g₂ = g₁ ∧ ∀ a, ptFunctor.map u a = σ a := by
  have h₁ : g₁.left ≫ Z.hom = W₁.hom := Over.w g₁
  have h₂ : g₂.left ≫ Z.hom = W₂.hom := Over.w g₂
  have : IsSeparated (g₂.left ≫ Z.hom) := by rw [h₂]; infer_instance
  have : LocallyOfFiniteType (g₁.left ≫ Z.hom) := by rw [h₁]; infer_instance
  let i₁ : Pt (g₁.left ≫ Z.hom) → Pt W₁.hom := Pt.map _ (𝟙 _) (by rw [Category.id_comp, h₁])
  let j₂ : Pt W₂.hom → Pt (g₂.left ≫ Z.hom) := Pt.map _ (𝟙 _) (by rw [Category.id_comp, h₂])
  let σ' : Pt (g₁.left ≫ Z.hom) → Pt (g₂.left ≫ Z.hom) := fun a => j₂ (σ (i₁ a))
  have hσ'c : Continuous σ' :=
    (continuous_Pt_map _ _ _ _).comp (hσc.comp (continuous_Pt_map _ _ _ _))
  have hσ' : ∀ a, (σ' a).1 ≫ g₂.left = a.1 ≫ g₁.left := fun a => by
    have := congrArg Subtype.val (hσ (i₁ a))
    change ((σ (i₁ a)).1 ≫ 𝟙 _) ≫ g₂.left = a.1 ≫ g₁.left
    rw [Category.comp_id]
    exact this.trans (by change (a.1 ≫ 𝟙 _) ≫ g₁.left = _; rw [Category.comp_id])
  obtain ⟨u, ⟨hu, hua⟩, huniq⟩ :=
    existsUnique_hom_of_continuous_of_pathComponents Z.hom g₁.left g₂.left hpc σ' hσ'c hσ'
  refine ⟨Over.homMk u (by rw [← h₂, ← Category.assoc, hu, h₁]), ⟨?_, fun a => ?_⟩,
    fun v ⟨hv, hva⟩ => ?_⟩
  · ext1
    exact hu
  · apply Subtype.ext
    have := hua ⟨a.1, by rw [h₁]; exact a.2⟩
    change a.1 ≫ u = (σ a).1
    rw [this]
    change (σ (i₁ _)).1 ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl
  · ext1
    refine huniq v.left ⟨by simpa only [Over.comp_left] using congrArg Over.Hom.left hv,
      fun a => ?_⟩
    have := congrArg Subtype.val (hva (i₁ a))
    change (a.1 ≫ 𝟙 _) ≫ v.left = (σ (i₁ a)).1 at this
    rw [Category.comp_id] at this
    rw [this]
    change _ = (σ (i₁ a)).1 ≫ 𝟙 _
    rw [Category.comp_id]

end overForm

end Artin

end StableAdams.EtaleHomotopyType
