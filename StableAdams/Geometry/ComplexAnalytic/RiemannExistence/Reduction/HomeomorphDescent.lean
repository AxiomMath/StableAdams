module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.OpenRestriction
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EtaleLocalHomeomorph
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.FiniteEtaleCoveringMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Descent of analytic homeomorphisms through finite surjective maps

This is the analytic half of the finite-surjective descent step of Riemann existence. The
algebraic effectivity of descent data is not used here.

* `surjective_Pt_map_of_isFinite`: complex points of a finite surjective morphism of complex schemes
  form a surjective map. The fibre over a point is a nonempty finite scheme over `Spec ℂ`; a closed point
  of it is a `ℂ`-point (`pointOfClosedPoint`, `ℂ` algebraically closed).
* `isProperMap_Pt_map_of_isFinite`: over an affine base of finite type, `Pt.map` of a finite morphism is
  proper (closed with finite fibres).
* `PtFib g π`: the topological fibre product `{(w, x) | g w = π x} ⊆ Pt W × Pt X`;
  `isClosedMap_ptFibFst`: its first projection is closed, and surjective when `π` is.
* **`descend_ptHomeo`**: for `π : X ⟶ Z` finite surjective, `g : W ⟶ Z` finite étale, `Z` affine of finite
  type, and a covering `f : E → Pt Z`, take a continuous `A : PtFib g π → E` over `Pt Z` such that
  * `A (w, x)` does not depend on `x` (the descent compatibility), and
  * for each `x`, `w ↦ A (w, x)` is a bijection from `g`-points over `π x` to `f⁻¹ (π x)`.

  Then there is a homeomorphism `e : Pt W ≃ₜ E` with `f (e w) = Pt g w` and `e w = A (w, x)`.
  `PtFib g π → Pt W` is a closed surjection, hence a quotient map, so `e` is continuous. It is a bijection
  over `Pt Z` between local homeomorphisms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

section surj

variable {X Y : Scheme.{0}} (s : X ⟶ SpecC) (t : Y ⟶ SpecC) (f : X ⟶ Y) (hf : f ≫ t = s)

/-- **Complex points of a finite surjective morphism form a surjective map.** -/
theorem surjective_Pt_map_of_isFinite [IsFinite f] [Surjective f] :
    Function.Surjective (Pt.map s f hf) := by
  intro y
  obtain ⟨x₀, hx₀⟩ := f.surjective (y.1 default)
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x₀ default (hx₀.trans rfl)
  have : IsFinite (pullback.snd f y.1) := inferInstance
  have : IsAffine (pullback f y.1) := isAffine_of_isAffineHom (pullback.snd f y.1)
  obtain ⟨c, -, hc⟩ := (isClosed_univ : IsClosed (Set.univ : Set ↥(pullback f y.1))).exists_closed_singleton
    ⟨z, Set.mem_univ _⟩
  let σ := pointOfClosedPoint (pullback.snd f y.1) c hc
  have hσ : σ ≫ pullback.snd f y.1 = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  refine ⟨⟨σ ≫ pullback.fst f y.1, ?_⟩, Subtype.ext ?_⟩
  · rw [← hf, Category.assoc, pullback.condition_assoc, ← Category.assoc, hσ, Category.id_comp, y.2]
  · change (σ ≫ pullback.fst f y.1) ≫ f = y.1
    rw [Category.assoc, pullback.condition, ← Category.assoc, hσ, Category.id_comp]

/-- **Finite morphisms to affine complex schemes of finite type are proper on analytic points.** -/
theorem isProperMap_Pt_map_of_isFinite [IsAffine Y] [IsFinite f] [LocallyOfFiniteType t] :
    IsProperMap (Pt.map s f hf) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_Pt_map _ _ _ _,
    isClosedMap_Pt_map_of_isFinite s t f hf,
    fun y => (finite_fibre_Pt_map_of_isFinite s t f hf y).isCompact⟩

end surj

section descent

variable {Z X W : Over SpecC} (π : X ⟶ Z) (g : W ⟶ Z)

/-- **The topological fibre product** `{(w, x) | g w = π x}`. -/
abbrev PtFib : Type := {p : Pt W.hom × Pt X.hom // ptFunctor.map g p.1 = ptFunctor.map π p.2}

/-- The first projection. -/
def ptFibFst (p : PtFib π g) : Pt W.hom := p.1.1

lemma continuous_ptFibFst : Continuous (ptFibFst π g) := continuous_fst.comp continuous_subtype_val

variable [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left]

omit [LocallyOfFiniteType Z.hom] [IsFinite π.left] in
lemma t2Space_ptZ : T2Space (ptFunctor.obj Z) := t2Space_Pt Z.hom

omit [LocallyOfFiniteType Z.hom] [IsFinite π.left] in
lemma isClosed_ptFib : IsClosed {p : Pt W.hom × Pt X.hom | ptFunctor.map g p.1 = ptFunctor.map π p.2} := by
  have := t2Space_ptZ (Z := Z)
  exact isClosed_eq ((ptFunctor.map g).hom.continuous.comp continuous_fst)
    ((ptFunctor.map π).hom.continuous.comp continuous_snd)

lemma isClosedMap_ptFibFst : IsClosedMap (ptFibFst π g) := by
  intro C hC
  have hCc : IsClosed (Subtype.val '' C : Set (Pt W.hom × Pt X.hom)) :=
    (isClosed_ptFib π g).isClosedEmbedding_subtypeVal.isClosedMap C hC
  have hprop : IsProperMap (Prod.map (id : Pt W.hom → Pt W.hom) (ptFunctor.map π)) :=
    isProperMap_id.prodMap (isProperMap_Pt_map_of_isFinite X.hom Z.hom π.left (Over.w π))
  have hD := hprop.isClosedMap _ hCc
  have heq : ptFibFst π g '' C =
      (fun w => (w, ptFunctor.map g w)) ⁻¹' (Prod.map id (ptFunctor.map π) '' (Subtype.val '' C)) := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, ⟨p, hp, rfl⟩, Prod.ext rfl p.2.symm⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, hq⟩
      have h1 : p.1.1 = w := congrArg Prod.fst hq
      exact ⟨p, hp, h1⟩
  rw [heq]
  exact hD.preimage (continuous_id.prodMk (ptFunctor.map g).hom.continuous)

variable [Surjective π.left]

omit [IsAffine Z.left] [LocallyOfFiniteType Z.hom] in
lemma surjective_ptFibFst : Function.Surjective (ptFibFst π g) := by
  intro w
  obtain ⟨x, hx⟩ := surjective_Pt_map_of_isFinite X.hom Z.hom π.left (Over.w π) (ptFunctor.map g w)
  exact ⟨⟨(w, x), hx.symm⟩, rfl⟩

lemma isQuotientMap_ptFibFst : IsQuotientMap (ptFibFst π g) :=
  (isClosedMap_ptFibFst π g).isQuotientMap (continuous_ptFibFst π g) (surjective_ptFibFst π g)

/-- A chosen point of `X` over the image of `w`. -/
def liftX (w : Pt W.hom) : PtFib π g := (surjective_ptFibFst π g w).choose

omit [IsAffine Z.left] [LocallyOfFiniteType Z.hom] in
lemma liftX_fst (w : Pt W.hom) : (liftX π g w).1.1 = w := (surjective_ptFibFst π g w).choose_spec

variable [Etale g.left] {E : Type} [TopologicalSpace E] {f : E → Pt Z.hom} (hf : IsCoveringMap f)
  (A : PtFib π g → E) (hAc : Continuous A) (hAf : ∀ p, f (A p) = ptFunctor.map g p.1.1)
  (hAind : ∀ p p' : PtFib π g, p.1.1 = p'.1.1 → A p = A p')
  (hAbij : ∀ (x : Pt X.hom) (e : E), f e = ptFunctor.map π x →
    ∃! w : Pt W.hom, ∃ h : ptFunctor.map g w = ptFunctor.map π x, A ⟨(w, x), h⟩ = e)

/-- The descended map `Pt W → E`. -/
def descMap (w : Pt W.hom) : E := A (liftX π g w)

omit [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [Etale g.left] [TopologicalSpace E] in
include hAind in
lemma descMap_eq (p : PtFib π g) : descMap π g A p.1.1 = A p :=
  hAind _ _ (liftX_fst π g _)

omit [Etale g.left] in
include hAc hAind in
lemma continuous_descMap : Continuous (descMap π g A) := by
  rw [(isQuotientMap_ptFibFst π g).continuous_iff]
  have : descMap π g A ∘ ptFibFst π g = A := funext fun p => descMap_eq π g A hAind p
  rw [this]
  exact hAc

omit [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [Etale g.left] [TopologicalSpace E] in
include hAind hAbij hAf in
lemma bijective_descMap : Function.Bijective (descMap π g A) := by
  constructor
  · intro w w' h
    obtain ⟨x, hx⟩ := surjective_Pt_map_of_isFinite X.hom Z.hom π.left (Over.w π) (ptFunctor.map g w)
    have hw : ptFunctor.map g w = ptFunctor.map π x := hx.symm
    have hfw : f (descMap π g A w) = ptFunctor.map π x := by
      rw [show descMap π g A w = A ⟨(w, x), hw⟩ from descMap_eq π g A hAind ⟨(w, x), hw⟩]
      exact (hAf _).trans hw
    have hw' : ptFunctor.map g w' = ptFunctor.map π x := by
      have := hAf (liftX π g w')
      rw [liftX_fst] at this
      rw [← this]
      change f (descMap π g A w') = _
      rw [← h]
      exact hfw
    obtain ⟨u, -, huniq⟩ := hAbij x _ hfw
    have e1 := huniq w ⟨hw, (descMap_eq π g A hAind ⟨(w, x), hw⟩).symm⟩
    have e2 := huniq w' ⟨hw', (descMap_eq π g A hAind ⟨(w', x), hw'⟩).symm.trans h.symm⟩
    exact e1.trans e2.symm
  · intro e
    obtain ⟨x, hx⟩ := surjective_Pt_map_of_isFinite X.hom Z.hom π.left (Over.w π) (f e)
    obtain ⟨w, ⟨hw, hA⟩, -⟩ := hAbij x e hx.symm
    exact ⟨w, (descMap_eq π g A hAind ⟨(w, x), hw⟩).trans hA⟩

/-- **The descended homeomorphism** `Pt W ≃ₜ E` over `Pt Z`. -/
def descHomeo : Pt W.hom ≃ₜ E :=
  homeoOfOver (p := ptFunctor.map g) (isLocalHomeomorph_ptFunctor_map g) hf.isLocalHomeomorph
    (descMap π g A) (continuous_descMap π g A hAc hAind) (bijective_descMap π g A hAf hAind hAbij)
    fun w => by
      rw [← liftX_fst π g w]
      change f (descMap π g A (liftX π g w).1.1) = _
      rw [descMap_eq π g A hAind, hAf]

lemma descHomeo_apply (p : PtFib π g) :
    descHomeo π g hf A hAc hAf hAind hAbij p.1.1 = A p := descMap_eq π g A hAind p

include hf hAc hAf hAind hAbij in
/-- **Descent of an analytic homeomorphism through a finite surjective map.** -/
theorem descend_ptHomeo :
    ∃ e : ptFunctor.obj W ≃ₜ E, (∀ w, f (e w) = ptFunctor.map g w) ∧ ∀ p : PtFib π g, e p.1.1 = A p := by
  refine ⟨descHomeo π g hf A hAc hAf hAind hAbij, fun w => ?_, descHomeo_apply π g hf A hAc hAf hAind hAbij⟩
  rw [← liftX_fst π g w]
  change f (descHomeo π g hf A hAc hAf hAind hAbij (liftX π g w).1.1) = _
  rw [descHomeo_apply, hAf]

end descent

end Artin

end StableAdams.EtaleHomotopyType
