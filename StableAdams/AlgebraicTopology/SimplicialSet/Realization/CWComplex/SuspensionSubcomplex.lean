module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.IteratedSuspension
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import StableAdams.Topology.CWComplex.Classical.CGWHProduct
import StableAdams.Topology.CWComplex.Classical.CollapseQuotient
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.CellularMap
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Subcomplex inclusions after reduced suspension

A realized monomorphism is the
inclusion of a CW subcomplex; the same holds after reduced suspension.

* `suspSub E`: for a subcomplex `E` of `X` containing the basepoint `0`-cell, the image
  `[I × E] ⊆ Σ X` is a CW subcomplex of `Σ X`, spanned by the collapsed point and the suspended
  cells `int(I) × e` of the cells `e` of `E`;
* `susp_injective_range`: the suspension of an injective based map with image `E` is injective
  with image `suspSub E`; iterated suspensions of subcomplex inclusions are subcomplex inclusions
  (`iterSusp_isSubcomplexInclusion`), in particular for realized monomorphisms
  (`iterSusp_realMono`), whose images are the realized subcomplexes `realSubcomplex (range f)`.
-/

open Topology Set Metric unitInterval CategoryTheory

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp

open Topology.RelCWComplex StableAdams.ArithmeticFractureSquare.CWCylinder StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWCollapse

section Generic

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- **Equality in `Σ X`**: `[p] = [q]` iff `p = q` or both lie in the collapsed set. -/
lemma Susp.mk_eq_iff (p q : KSpace (I × X)) :
    Susp.mk x₀ p = Susp.mk x₀ q ↔
      p = q ∨ (InColl x₀ (show I × X from p) ∧ InColl x₀ (show I × X from q)) := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel x y hxy => exact Or.inr hxy
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · exact Quot.sound ⟨h1, h2⟩

/-- The suspension of an injective based map is injective. -/
lemma Susp.map_injective {X' : Type u} [TopologicalSpace X'] {x₀' : X'} (f : C(X', X))
    (hf : f x₀' = x₀) (hinj : Function.Injective f) : Function.Injective (Susp.map f hf) := by
  have hcoll : ∀ p : I × X', InColl x₀ (p.1, f p.2) ↔ InColl x₀' p := fun p => by
    simp only [InColl]
    rw [← hf, hinj.eq_iff]
  intro a b hab
  obtain ⟨p, rfl⟩ := Susp.mk_surjective x₀' a
  obtain ⟨q, rfl⟩ := Susp.mk_surjective x₀' b
  rcases (Susp.mk_eq_iff _ _).1 hab with h | ⟨h1, h2⟩
  · have h' : ((show I × X' from p).1, f (show I × X' from p).2) =
        ((show I × X' from q).1, f (show I × X' from q).2) := h
    have e1 := congrArg Prod.fst h'
    have e2 := hinj (congrArg Prod.snd h')
    exact congrArg (Susp.mk x₀') (Prod.ext e1 e2)
  · exact (Susp.mk_eq_iff _ _).2 (Or.inr ⟨(hcoll _).1 h1, (hcoll _).1 h2⟩)

/-- The image of `Σ f` is `[I × range f]`. -/
lemma Susp.range_map {X' : Type u} [TopologicalSpace X'] {x₀' : X'} (f : C(X', X))
    (hf : f x₀' = x₀) :
    range (Susp.map f hf) = (fun p : I × X => Susp.mk x₀ p) '' (univ ×ˢ range f) := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := Susp.mk_surjective x₀' a
    exact ⟨((show I × X' from p).1, f (show I × X' from p).2), ⟨mem_univ _, mem_range_self _⟩, rfl⟩
  · rintro ⟨⟨t, x⟩, ⟨-, x', rfl⟩, rfl⟩
    exact ⟨Susp.mk x₀' (show KSpace (I × X') from (t, x')), rfl⟩

/-- Kification of a closed embedding is a closed map. -/
lemma kMap1_isClosedMap {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (e : C(Y, Z))
    (he : IsClosedEmbedding e) : IsClosedMap (ProperModelDerivedPullback.kMap1 e) := by
  intro A hA
  apply StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.isClosed_kSpace
  intro S g
  have hK : IsClosed (g ⁻¹' range e) := he.isClosed_range.preimage g.continuous
  haveI : CompactSpace (g ⁻¹' range e) := isCompact_iff_compactSpace.1 hK.isCompact
  let S' : CompHaus.{u} := CompHaus.of (g ⁻¹' range e)
  let φ : C(S', Y) := ⟨fun s => he.isEmbedding.toHomeomorph.symm ⟨g s.1, s.2⟩,
    he.isEmbedding.toHomeomorph.symm.continuous.comp
      ((g.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hφ : @Continuous S' (KSpace Y) _ _ φ := StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.continuous_toKSpace_compHaus' S' φ
  have hφe : ∀ s : S', e (φ s) = g s.1 := fun s => by
    have := he.isEmbedding.toHomeomorph.apply_symm_apply ⟨g s.1, s.2⟩
    exact congrArg Subtype.val this
  have hcl : IsClosed (φ ⁻¹' A) := hA.preimage hφ
  have hcpt : IsCompact (Subtype.val '' (φ ⁻¹' A) : Set S) :=
    hcl.isCompact.image continuous_subtype_val
  convert hcpt.isClosed using 1
  ext s
  constructor
  · rintro ⟨a, ha, has⟩
    have hs : s ∈ g ⁻¹' range e := ⟨a, has⟩
    refine ⟨⟨s, hs⟩, ?_, rfl⟩
    change φ ⟨s, hs⟩ ∈ A
    have : φ ⟨s, hs⟩ = a := he.injective ((hφe _).trans has.symm)
    rw [this]; exact ha
  · rintro ⟨s', hs', rfl⟩
    exact ⟨φ s', hs', hφe s'⟩

lemma isClosed_inColl [T2Space X] (x₀ : X) :
    IsClosed {p : KSpace (I × X) | InColl x₀ (show I × X from p)} := by
  have h : IsClosed {p : I × X | InColl x₀ p} :=
    ((isClosed_singleton.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_fst)).union
      (isClosed_singleton.preimage continuous_snd)
  exact h.preimage (continuous_ofKSpace (I × X))

/-- **The suspension of a based closed embedding is a closed embedding.** -/
theorem Susp.map_isClosedEmbedding [T2Space X] {X' : Type u} [TopologicalSpace X'] {x₀' : X'}
    (f : C(X', X)) (hf : f x₀' = x₀) (he : IsClosedEmbedding f) :
    IsClosedEmbedding (Susp.map f hf) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (Susp.map f hf).continuous
    (Susp.map_injective f hf he.injective) ?_
  intro S hS
  have hcoll : ∀ p : I × X', InColl x₀ (p.1, f p.2) ↔ InColl x₀' p := fun p => by
    simp only [InColl]
    rw [← hf, he.injective.eq_iff]
  let F : C(I × X', I × X) := ContinuousMap.prodMap (ContinuousMap.id I) f
  have hF : IsClosedEmbedding F := IsClosedEmbedding.id.prodMap he
  rw [← (Susp.isQuotientMap_mk x₀).isClosed_preimage]
  have e : Susp.mk x₀ ⁻¹' (Susp.map f hf '' S) =
      ProperModelDerivedPullback.kMap1 F '' (Susp.mk x₀' ⁻¹' S) ∪
        {p | Susp.pt x₀' ∈ S ∧ InColl x₀ (show I × X from p)} := by
    ext p
    constructor
    · rintro ⟨s, hs, hsp⟩
      obtain ⟨q, rfl⟩ := Susp.mk_surjective x₀' s
      rcases (Susp.mk_eq_iff _ _).1 hsp with h | ⟨h1, h2⟩
      · exact Or.inl ⟨q, hs, h⟩
      · refine Or.inr ⟨?_, h2⟩
        rw [← Susp.mk_eq_pt ((hcoll _).1 h1)]
        exact hs
    · rintro (⟨q, hq, rfl⟩ | ⟨hpt, hp⟩)
      · exact ⟨Susp.mk x₀' q, hq, rfl⟩
      · refine ⟨Susp.pt x₀', hpt, ?_⟩
        rw [Susp.map_pt, Susp.mk_eq_pt hp]
  rw [e]
  refine (kMap1_isClosedMap F hF _ (hS.preimage (Susp.continuous_mk x₀'))).union ?_
  by_cases hpt : Susp.pt x₀' ∈ S
  · simpa only [hpt, true_and] using isClosed_inColl x₀
  · simp only [hpt, false_and, ofPred_false, isClosed_empty]

end Generic

section OneStep

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- The edge cell `e × (0,1)` of the cylinder over a `d`-cell `e`. -/
abbrev edgeCell {d : ℕ} (j : cell (univ : Set X) d) : ProdCell (univ : Set X) (d + 1) := Sum.inr j

variable (x₀ : X) (c₀ : cell (univ : Set X) 0) (hc₀ : closedCell 0 c₀ = {x₀})

lemma closedCell_inl_inr {d : ℕ} (j : cell (univ : Set X) d)
    (hc : (edgeCell j) ∉
      (collSub x₀ c₀ hc₀).I (d + 1)) :
    letI := suspCW x₀ c₀ hc₀
    closedCell (C := (univ : Set (Susp x₀))) (d + 1) (Sum.inl ⟨edgeCell j, hc⟩) =
      (fun p : I × X => Susp.mk x₀ p) '' (univ ×ˢ closedCell (C := (univ : Set X)) d j) := by
  letI := suspCW x₀ c₀ hc₀
  refine (closedCell_inl (isCollapse_suspMap x₀ c₀ hc₀) (collSub_nonempty x₀ c₀ hc₀)
    ⟨edgeCell j, hc⟩).trans ?_
  change suspMap x₀ '' (Subtype.val ⁻¹' closedCell (C := Cyl X) (d + 1) (edgeCell j)) = _
  rw [closedCell_prod_inr]
  ext q
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(c.1.2, c.1.1), ⟨hc.2, hc.1⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨(p.2, p.1), mem_univ _, mem_univ _⟩, ⟨hp.2, hp.1⟩, rfl⟩

lemma openCell_inl_inr {d : ℕ} (j : cell (univ : Set X) d)
    (hc : (edgeCell j) ∉
      (collSub x₀ c₀ hc₀).I (d + 1)) :
    letI := suspCW x₀ c₀ hc₀
    openCell (C := (univ : Set (Susp x₀))) (d + 1) (Sum.inl ⟨edgeCell j, hc⟩) =
      (fun p : I × X => Susp.mk x₀ p) '' (openI ×ˢ openCell (C := (univ : Set X)) d j) := by
  letI := suspCW x₀ c₀ hc₀
  refine (openCell_inl (isCollapse_suspMap x₀ c₀ hc₀) (collSub_nonempty x₀ c₀ hc₀)
    ⟨edgeCell j, hc⟩).trans ?_
  change suspMap x₀ '' (Subtype.val ⁻¹' openCell (C := Cyl X) (d + 1) (edgeCell j)) = _
  rw [openCell_prod_inr]
  ext q
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(c.1.2, c.1.1), ⟨hc.2, hc.1⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨(p.2, p.1), mem_univ _, mem_univ _⟩, ⟨hp.2, hp.1⟩, rfl⟩

lemma openCell_suspPtCell :
    letI := suspCW x₀ c₀ hc₀
    openCell (C := (univ : Set (Susp x₀))) 0 (suspPtCell x₀ c₀ hc₀) = {Susp.pt x₀} := by
  rw [← pt_suspMap x₀ c₀ hc₀]
  exact openCell_inr (isCollapse_suspMap x₀ c₀ hc₀) (collSub_nonempty x₀ c₀ hc₀)

variable (E : CWComplex.Subcomplex (univ : Set X)) (hE : c₀ ∈ E.I 0)

include hc₀ hE in
lemma x₀_mem_sub : x₀ ∈ (E : Set X) := by
  have h := CWComplex.Subcomplex.openCell_subset_of_mem E hE
  rw [openCell_c₀ x₀ c₀ hc₀] at h
  exact h rfl

/-- The cells of the suspended subcomplex: the collapsed point and the suspended cells of `E`. -/
def suspSubI (n : ℕ) : letI := suspCW x₀ c₀ hc₀; Set (cell (univ : Set (Susp x₀)) n) :=
  Set.ofPred fun c =>
    Sum.elim (fun c' : {c : ProdCell (univ : Set X) n // c ∉ (collSub x₀ c₀ hc₀).I n} =>
      (base c'.1).2 ∈ E.I (base c'.1).1) (fun _ => True)
        (show QCell (collSub x₀ c₀ hc₀) n from c)

/-- **The suspension of a subcomplex `E ∋ x₀` is a CW subcomplex of `Σ X`**, with carrier
`[I × E]`. -/
def suspSub : letI := suspCW x₀ c₀ hc₀; haveI := t2Space_susp x₀ c₀ hc₀;
    CWComplex.Subcomplex (univ : Set (Susp x₀)) :=
  letI := suspCW x₀ c₀ hc₀
  haveI := t2Space_susp x₀ c₀ hc₀
  CWComplex.Subcomplex.mk' _ ((fun p : I × X => Susp.mk x₀ p) '' (univ ×ˢ (E : Set X)))
    (suspSubI x₀ c₀ hc₀ E)
    (by
      rintro n ⟨c, hcI⟩
      change QCell (collSub x₀ c₀ hc₀) n at c
      rcases c with ⟨c, hc⟩ | ⟨⟨⟨h⟩⟩⟩
      · rcases n with _ | d
        · rcases c with ⟨j, b⟩ | e
          · exact absurd (Or.inl rfl) hc
          · exact PEmpty.elim e
        · rcases c with ⟨j, b⟩ | j
          · exact absurd (Or.inl rfl) hc
          · change closedCell (C := (univ : Set (Susp x₀))) (d + 1)
              (Sum.inl ⟨Sum.inr j, hc⟩) ⊆ _
            rw [closedCell_inl_inr x₀ c₀ hc₀ j hc]
            exact image_mono (prod_mono subset_rfl
              (CWComplex.Subcomplex.closedCell_subset_of_mem E hcI))
      · subst h
        change closedCell (C := (univ : Set (Susp x₀))) 0 (suspPtCell x₀ c₀ hc₀) ⊆ _
        rw [closedCell_suspPtCell]
        rintro _ rfl
        exact ⟨(0, x₀), ⟨mem_univ _, x₀_mem_sub x₀ c₀ hc₀ E hE⟩, rfl⟩)
    (by
      apply Subset.antisymm
      · simp only [iUnion_subset_iff]
        rintro n ⟨c, hcI⟩
        change QCell (collSub x₀ c₀ hc₀) n at c
        rcases c with ⟨c, hc⟩ | ⟨⟨⟨h⟩⟩⟩
        · rcases n with _ | d
          · rcases c with ⟨j, b⟩ | e
            · exact absurd (Or.inl rfl) hc
            · exact PEmpty.elim e
          · rcases c with ⟨j, b⟩ | j
            · exact absurd (Or.inl rfl) hc
            · change openCell (C := (univ : Set (Susp x₀))) (d + 1)
                (Sum.inl ⟨Sum.inr j, hc⟩) ⊆ _
              rw [openCell_inl_inr x₀ c₀ hc₀ j hc]
              exact image_mono (prod_mono (subset_univ _)
                (CWComplex.Subcomplex.openCell_subset_of_mem E hcI))
        · subst h
          change openCell (C := (univ : Set (Susp x₀))) 0 (suspPtCell x₀ c₀ hc₀) ⊆ _
          rw [openCell_suspPtCell]
          rintro _ rfl
          exact ⟨(0, x₀), ⟨mem_univ _, x₀_mem_sub x₀ c₀ hc₀ E hE⟩, rfl⟩
      · rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
        simp only [mem_iUnion]
        by_cases hcoll : InColl x₀ (t, x)
        · refine ⟨0, ⟨suspPtCell x₀ c₀ hc₀, trivial⟩, ?_⟩
          rw [openCell_suspPtCell, Susp.mk_eq_pt hcoll]
          rfl
        · simp only [InColl, not_or] at hcoll
          obtain ⟨⟨ht0, ht1⟩, hxx⟩ := hcoll
          obtain ⟨⟨d, j⟩, hj, hxj⟩ := (mem_subcomplex_iff E x).1 hx
          have hne : (⟨d, j⟩ : Σ m, cell (univ : Set X) m) ≠ ⟨0, c₀⟩ := by
            intro h
            obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
            obtain rfl := eq_of_heq h
            rw [openCell_c₀ x₀ _ hc₀] at hxj
            exact hxx hxj
          have hc : (edgeCell j) ∉ (collSub x₀ c₀ hc₀).I (d + 1) :=
            fun h => h.elim (fun h' => absurd h' (by simp [kind])) hne
          refine ⟨d + 1, ⟨Sum.inl ⟨edgeCell j, hc⟩, hj⟩, ?_⟩
          rw [openCell_inl_inr x₀ c₀ hc₀ j hc]
          refine ⟨(t, x), ⟨?_, hxj⟩, rfl⟩
          refine ⟨lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm),
            lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩)

lemma coe_suspSub :
    letI := suspCW x₀ c₀ hc₀
    haveI := t2Space_susp x₀ c₀ hc₀
    ((suspSub x₀ c₀ hc₀ E hE : CWComplex.Subcomplex _) : Set (Susp x₀)) =
      (fun p : I × X => Susp.mk x₀ p) '' (univ ×ˢ (E : Set X)) := rfl

/-- The collapsed point is a cell of the suspended subcomplex. -/
lemma suspPtCell_mem_suspSub :
    letI := suspCW x₀ c₀ hc₀
    haveI := t2Space_susp x₀ c₀ hc₀
    suspPtCell x₀ c₀ hc₀ ∈ (suspSub x₀ c₀ hc₀ E hE).I 0 := trivial

end OneStep

/-! ### Suspensions of subcomplex inclusions -/

/-- The suspended subcomplex, for a pointed CW complex. -/
def PtCW.suspSub (P : PtCW.{u}) (E : CWComplex.Subcomplex (univ : Set P.X)) (hE : P.c₀ ∈ E.I 0) :
    CWComplex.Subcomplex (univ : Set P.susp.X) :=
  Susp.suspSub P.x₀ P.c₀ P.hc₀ E hE

/-- **The suspension of an injective based map onto a subcomplex `E ∋ x₀` is injective, with image
the subcomplex `suspSub E`.** -/
theorem susp_injective_range {P P' : PtCW.{u}} (g : P'.Hom P) (hinj : Function.Injective g.f)
    (E : CWComplex.Subcomplex (univ : Set P.X)) (hE : P.c₀ ∈ E.I 0)
    (hrange : range g.f = (E : Set P.X)) :
    Function.Injective g.susp.f ∧
      range g.susp.f = (P.suspSub E hE : Set P.susp.X) := by
  refine ⟨Susp.map_injective g.f g.map_pt hinj, ?_⟩
  change range (Susp.map g.f g.map_pt) = _
  rw [Susp.range_map, hrange]
  rfl

/-- A based closed embedding onto a subcomplex containing the basepoint cell. -/
structure IsSubcomplexInclusion {P' P : PtCW.{u}} (g : P'.Hom P) : Prop where
  closedEmbedding : IsClosedEmbedding g.f
  injective : Function.Injective g.f
  sub : ∃ E : CWComplex.Subcomplex (univ : Set P.X), P.c₀ ∈ E.I 0 ∧ range g.f = (E : Set P.X)

/-- The suspension of a subcomplex inclusion is a subcomplex inclusion. -/
theorem IsSubcomplexInclusion.susp {P' P : PtCW.{u}} {g : P'.Hom P}
    (hg : IsSubcomplexInclusion g) : IsSubcomplexInclusion g.susp := by
  obtain ⟨E, hE, hr⟩ := hg.sub
  obtain ⟨h1, h2⟩ := susp_injective_range g hg.injective E hE hr
  exact ⟨Susp.map_isClosedEmbedding g.f g.map_pt hg.closedEmbedding, h1,
    ⟨P.suspSub E hE, suspPtCell_mem_suspSub P.x₀ P.c₀ P.hc₀ E hE, h2⟩⟩

/-- **Iterated suspensions of subcomplex inclusions are subcomplex inclusions.** -/
theorem iterSusp_isSubcomplexInclusion {P' P : PtCW.{u}} {g : P'.Hom P}
    (hg : IsSubcomplexInclusion g) : ∀ k, IsSubcomplexInclusion (g.iterSusp k)
  | 0 => hg
  | k + 1 => (iterSusp_isSubcomplexInclusion hg k).susp

/-- **A realized monomorphism is a subcomplex inclusion (onto `realSubcomplex (range f)`), and so
are all its iterated reduced suspensions.** -/
theorem iterSusp_realMono {K L : PtSSet.{u}} (f : K ⟶ L) [Mono (PtSSet.toSSet.map f)] (k : ℕ) :
    IsSubcomplexInclusion ((realHom f).iterSusp k) := by
  refine iterSusp_isSubcomplexInclusion ⟨?_, ?_, ?_⟩ k
  · exact (TwoSidedNerveBarComparison.Cellular.mono_realization_subcomplex (PtSSet.toSSet.map f)).1
  · exact (TwoSidedNerveBarComparison.Cellular.mono_realization_subcomplex (PtSSet.toSSet.map f)).1.injective
  · refine ⟨DegreewiseHammockComparison.realSubcomplex (SSet.Subcomplex.range (PtSSet.toSSet.map f)), ?_,
      (TwoSidedNerveBarComparison.Cellular.mono_realization_subcomplex (PtSSet.toSSet.map f)).2⟩
    exact ⟨(K.obj (Opposite.op (SimplexCategory.mk 0))).point, (f.app _).map_point⟩

end StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp
