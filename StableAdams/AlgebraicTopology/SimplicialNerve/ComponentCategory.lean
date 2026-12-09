module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Triangle
public import StableAdams.AlgebraicTopology.SimplicialCategory.DwyerKanEquivalence
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightPinchCone
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightInnerFibration
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.EnrichedHomComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherent component category and equivalence-edge adapter

For a locally Kan simplicial category `C` (`C : Type u`, `Category.{u} C`, `SimplicialCategory C`),
`N_hc C = SimplicialNerve C` (`Binerve.hcNerve_eq`, a quasicategory by `simplicialNerve_quasicategory`):

* `vt_vo`: every vertex `x` of `N_hc C` is the coherent vertex `vt (vo x)` of its object;
* `kan_joined_of_pi0`: in a Kan complex, equal components are joined by an actual edge;
* `isEquivEdge_of_isIso_mk0`: a vertex `v ∈ C(a, b)₀` invertible in `π₀ C` gives an equivalence edge
  `E v` of `N_hc C` (the two inverse triangles of `StandardLocalizationComparison.CohNerve.tri_of_edge`, whose mixed interval
  edge goes from the identity vertex to the composite vertex);
* `mapR_hcMap_weak`: for an enriched functor `F` weak on hom complexes, the actual map of right
  mapping spaces `Map^R(N_hc F)` (join convention, `OrdJoin.mapR`) is weak at every pair of vertices,
  through the specified natural comparison `κ` (`Univ.CoherentCmpU.kappa_natural`) and the
  join/cone identification `RPinch.rIso`;
* `hcMap_essSurj`: essential surjectivity of `π₀ F` gives essential surjectivity of `h₂ (N_hc F)`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory EnrichedCategory SimplicialCategory
  CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK SSet

/-! ### Kan complexes: components and edges -/

/-- In a Kan complex, `Joined` is transitive. -/
lemma joined_trans {K : SSet.{u}} [KanComplex K] {p q r : K _⦋0⦌} (h₁ : StandardLocalizationComparison.CohNerve.Joined p q) (h₂ : StandardLocalizationComparison.CohNerve.Joined q r) :
    StandardLocalizationComparison.CohNerve.Joined p r := by
  obtain ⟨e₁, h₁₁, h₁₀⟩ := h₁
  obtain ⟨e₂, h₂₁, h₂₀⟩ := h₂
  let E₁ : K.Edge p q := ⟨e₁, h₁₁, h₁₀⟩
  let E₂ : K.Edge q r := ⟨e₂, h₂₁, h₂₀⟩
  obtain ⟨E₃, -⟩ := QCat.cls_surjective (QCat.cls E₁ ≫ QCat.cls E₂)
  exact ⟨E₃.edge, E₃.src_eq, E₃.tgt_eq⟩

/-- **In a Kan complex, equal components are joined by an actual edge.** -/
lemma kan_joined_of_pi0 {K : SSet.{u}} [KanComplex K] {p q : K _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    StandardLocalizationComparison.CohNerve.Joined p q := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b h =>
    obtain ⟨e⟩ := h
    exact ⟨e.edge, e.src_eq, e.tgt_eq⟩
  | refl => exact StandardLocalizationComparison.CohNerve.Joined.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact joined_trans ih ih'

/-! ### Vertices of the coherent nerve -/

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- **Every vertex of `N_hc C` is the coherent vertex of its object.** -/
lemma vt_vo (x : (SimplicialNerve C) _⦋0⦌) : vt (CoherentMapRes.vo (O := C) x) = x := by
  refine nhc0_ext _ _ ?_
  funext i
  obtain ⟨⟨i⟩⟩ := i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
  rfl

lemma vo_vt (a : C) : CoherentMapRes.vo (O := C) (vt a) = a := rfl

variable {D : Type u} [Category.{u} D] [SimplicialCategory D]

/-- The coherent nerve map `N_hc F` (the actual postcomposition map). -/
abbrev hcF (F : EnrichedFunctor SSet.{u} C D) : SimplicialNerve C ⟶ SimplicialNerve D :=
  DiscreteHc.hcMap.{u, u} F

lemma hcF_vt (F : EnrichedFunctor SSet.{u} C D) (a : C) : (hcF F).app _ (vt a) = vt (F.obj a) :=
  nhc0_ext _ _ rfl

/-- An equivalence edge gives an isomorphism of `h₂`. -/
lemma iso_of_isEquivEdge {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (e : X.Edge x y)
    (he : QCat.IsEquivEdge e) :
    Nonempty ((Truncated.HomotopyCategory₂.mk x : QCat.h2 X) ≅ Truncated.HomotopyCategory₂.mk y) :=
  ⟨@asIso _ _ _ _ (QCat.cls e) he⟩

/-! ### Component isomorphisms give equivalence edges -/

section Edges

variable [hK : ∀ a b : C, KanComplex (sHom a b : SSet.{u})]

instance nerve_quasicategory : (SimplicialNerve C).Quasicategory :=
  CoherentHorn.simplicialNerve_quasicategory C hK

/-- **Component inverses give equivalence edges**: if `v ∈ C(a, b)₀` is invertible in `π₀ C`, its
coherent edge is an equivalence edge of `N_hc C`. The two inverse triangles are the actual
`tri_of_edge` triangles in the inclusion-ordered `T[2]`, whose `{0,2} ⊂ {0,1,2}` edge runs from the
identity vertex to the composite vertex. -/
theorem isEquivEdge_of_isIso_mk0 {a b : C} (v : (sHom a b : SSet.{u}) _⦋0⦌) (hv : IsIso (mk0 v)) :
    QCat.IsEquivEdge (E ((homEquiv' a b).symm v)) := by
  obtain ⟨v', hv'⟩ := mk0_surjective (inv (mk0 v))
  have h1 : SSet.π₀.mk (vcomp v v') = SSet.π₀.mk (vid a) := by
    have := IsIso.hom_inv_id (mk0 v)
    rw [← hv'] at this
    exact this
  have h2 : SSet.π₀.mk (vcomp v' v) = SSet.π₀.mk (vid b) := by
    have := IsIso.inv_hom_id (mk0 v)
    rw [← hv'] at this
    exact this
  exact isEquivEdge_of_joined v v' (kan_joined_of_pi0 h1) (kan_joined_of_pi0 h2)

end Edges

/-! ### Right mapping spaces -/

/-- The join/cone identification `Map^R ≅ RMap` is natural in simplicial maps. -/
lemma rightToR_natural {N N' : SSet.{u}} (p : N ⟶ N') (x y : N _⦋0⦌) :
    (RPinch.rIso y x).hom ≫ CoherentMapRes.rmapPost p x y =
      OrdJoin.mapR p x y ≫ (RPinch.rIso (p.app _ y) (p.app _ x)).hom := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_)
  change p.app _ (SSet.yonedaEquiv (RPinch.jTop _ ≫ f.1.1)) =
    SSet.yonedaEquiv (RPinch.jTop _ ≫ ((OrdJoin.mapR p x y).app U f).1.1)
  rw [OrdJoin.mapR_val]
  rfl

variable (F : EnrichedFunctor SSet.{u} C D)

/-- **`N_hc F` is weak on all actual right mapping spaces** (both conventions) when `F` is weak on
hom complexes, through the specified natural comparison `κ`. -/
theorem mapR_hcMap_weak [∀ a b : C, KanComplex (sHom a b : SSet.{u})]
    [∀ a b : D, KanComplex (sHom a b : SSet.{u})]
    (hw : ∀ a b : C, SSetW.IsWeakEquivalence (F.map a b)) (x y : (SimplicialNerve C) _⦋0⦌) :
    SSetW.IsWeakEquivalence (CoherentMapRes.rmapPost (hcF F) x y) ∧
      SSetW.IsWeakEquivalence (OrdJoin.mapR (hcF F) x y) := by
  have hκ : F.map (CoherentMapRes.vo x) (CoherentMapRes.vo y) ≫
      Univ.CoherentCmpU.kappa (O := D) (CoherentMapRes.Hv F x) (CoherentMapRes.Hv F y) =
      Univ.CoherentCmpU.kappa (O := C) x y ≫ CoherentMapRes.rmapPost (hcF F) x y :=
    Univ.CoherentCmpU.kappa_natural (O := C) x y F
  have k1 : SSetW.IsWeakEquivalence (Univ.CoherentCmpU.kappa (O := C) x y) :=
    Univ.CoherentCmpU.kappa_weq (O := C) x y
  have k2 : SSetW.IsWeakEquivalence (Univ.CoherentCmpU.kappa (O := D)
      (CoherentMapRes.Hv F x) (CoherentMapRes.Hv F y)) :=
    Univ.CoherentCmpU.kappa_weq (O := D) _ _
  have hc : SSetW.IsWeakEquivalence (Univ.CoherentCmpU.kappa (O := C) x y ≫
      CoherentMapRes.rmapPost (hcF F) x y) := by
    rw [← hκ]
    exact (hw _ _).comp k2
  have hr := SSetW.IsWeakEquivalence.of_comp_right k1 hc
  refine ⟨hr, ?_⟩
  have e : OrdJoin.mapR (hcF F) x y = ((RPinch.rIso y x).hom ≫ CoherentMapRes.rmapPost (hcF F) x y) ≫
      (RPinch.rIso ((hcF F).app _ y) ((hcF F).app _ x)).inv := by
    rw [rightToR_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact ((SSetW.isWeakEquivalence_of_isIso (RPinch.rIso y x).hom).comp hr).comp
    (SSetW.isWeakEquivalence_of_isIso (RPinch.rIso ((hcF F).app _ y) ((hcF F).app _ x)).inv)

/-- **Essential surjectivity transfers**: if `π₀ F` is essentially surjective, so is `h₂ (N_hc F)`. -/
theorem hcMap_essSurj [∀ a b : D, KanComplex (sHom a b : SSet.{u})] (hes : (pi0Map F).EssSurj)
    (y : (SimplicialNerve D) _⦋0⦌) : ∃ x : (SimplicialNerve C) _⦋0⦌,
      Nonempty ((Truncated.HomotopyCategory₂.mk ((hcF F).app _ x) : QCat.h2 (SimplicialNerve D)) ≅
        Truncated.HomotopyCategory₂.mk y) := by
  obtain ⟨a, ⟨φ⟩⟩ := hes.mem_essImage (toPi0 (CoherentMapRes.vo (O := D) y))
  obtain ⟨v, hv⟩ := mk0_surjective (a := F.obj (show C from a)) (b := CoherentMapRes.vo (O := D) y) φ.hom
  have hI : IsIso (mk0 v) := by rw [hv]; exact Iso.isIso_hom φ
  refine ⟨vt (show C from a), ?_⟩
  have I := iso_of_isEquivEdge _ (isEquivEdge_of_isIso_mk0 v hI)
  rw [← hcF_vt F (show C from a), vt_vo y] at I
  exact I

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition
