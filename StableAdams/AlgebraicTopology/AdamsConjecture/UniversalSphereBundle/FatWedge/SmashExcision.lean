module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.PuncturedFiber
public import TauCeti.AlgebraicTopology.Singular.Excision
import all Mathlib.Algebra.RingQuot
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all Mathlib.RingTheory.OreLocalization.Basic
import all Mathlib.Topology.Defs.Filter
import all TauCeti.AlgebraicTopology.Singular.Excision
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.SmashComparison
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.QuotientSphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual smash map is a relative homology isomorphism `(∏_t V_t, punct) → (𝕊, 𝕊 ∖ 0)`

For a block `A` of the actual rigid bundle with a positive-rank index, `Y = (∏_{t ∈ PosIdx} ℂ^{i_t})⁺`:

* `sphNZ_iff`, **`mem_punct_iff`**: the punctured fibre `punct = ⋃_t {x_t ≠ 0}` is exactly the preimage of
  `Y ∖ {0}` under the actual fibre smash;
* `smashPair : (∏_t V_t, punct) ⟶ (Y, Y ∖ {0})`, the map of pairs of the actual smash;
* **`smashOpenHomeo`**: the smash restricts to a homeomorphism `smash⁻¹(Y ∖ ∞) ≃ₜ Y ∖ ∞` (a closed continuous bijection,
  compact source), carrying `punct` exactly onto `Y ∖ {0, ∞}`;
* **`isIso_smashPair`**: by excision of the fat wedge in the source and of `∞` in the target (from Tau Ceti), and
  naturality of excision, `smashPair` induces isomorphisms on relative singular homology in every degree, with any
  coefficients in an abelian category with coproducts;
* **`isIso_inftyPair`**: `(Y, ∞) → (Y, Y ∖ {0})` is a relative homology isomorphism (`Y ∖ {0}` deforms onto `∞` by the
  outward homotopy; five lemma), via `isIso_homologyMap_of_homotopy`.
-/

open CategoryTheory Limits Topology OnePoint StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

universe v u

theorem sphNZ_iff {i : ℕ} (h : 0 < i) (y : SphT i) :
    sphNZ i y ↔ sphToCS h y ≠ (((0 : Fin i → ℂ)) : OnePoint (Fin i → ℂ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact Iff.rfl

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- The point `0` of the smash target. -/
abbrev zeroY : SmashY I A := ((0 : ∀ t : PosIdx I A, Fin (I t.1) → ℂ) : OnePoint _)

theorem mem_punct_of_infty {x : FibX n I A} {u : PosIdx I A} (hu : sphToCS u.2.2 (x u.1).1 = ∞) :
    x ∈ punct I A := by
  refine Set.mem_iUnion.2 ⟨u, fun s hs => ?_⟩
  rw [Finset.mem_singleton.1 hs, sphNZ_iff u.2.2, hu]
  exact infty_ne_coe _

/-- **The punctured fibre is the preimage of `Y ∖ {0}` under the actual smash.** -/
theorem mem_punct_iff (x : FibX n I A) : x ∈ punct I A ↔ fibreSmash I A x ≠ zeroY I A := by
  by_cases hfw : ∃ u : PosIdx I A, sphToCS u.2.2 (x u.1).1 = ∞
  · have hinf : fibreSmash I A x = ∞ := ptSmash_of_infty hfw
    obtain ⟨u, hu⟩ := hfw
    exact ⟨fun _ => by rw [hinf]; exact infty_ne_coe _, fun _ => mem_punct_of_infty I A hu⟩
  · simp only [not_exists] at hfw
    obtain ⟨v, hv⟩ := exists_coe_of_ne hfw
    have hs : fibreSmash I A x = (v : OnePoint _) := by
      unfold fibreSmash
      rw [hv, ptSmash_coe]
    rw [hs]
    constructor
    · intro hx h0
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
      have hNZ := ht t.1 (Finset.mem_singleton_self _)
      rw [sphNZ_iff t.2.2] at hNZ
      apply hNZ
      rw [congrFun hv t, coe_injective h0]
      rfl
    · intro h0
      have hv0 : v ≠ 0 := fun e => h0 (by rw [e])
      obtain ⟨t, ht⟩ := Function.ne_iff.1 hv0
      refine Set.mem_iUnion.2 ⟨t, fun s hs => ?_⟩
      rw [Finset.mem_singleton.1 hs, sphNZ_iff t.2.2, congrFun hv t]
      exact fun e => ht (coe_injective e)

/-- The actual smash as a morphism of topological spaces. -/
abbrev smashHom : TopCat.of (FibX n I A) ⟶ TopCat.of (SmashY I A) :=
  TopCat.ofHom ⟨fibreSmash I A, continuous_fibreSmash I A⟩

theorem mapsTo_smash_punct : Set.MapsTo (smashHom I A) (punct I A) ({zeroY I A}ᶜ) :=
  fun x hx => (mem_punct_iff I A x).1 hx

/-- **The map of pairs of the actual smash** `(∏_t V_t, punct) ⟶ (Y, Y ∖ {0})`. -/
abbrev smashPair : TopPair.ofSubset (X := TopCat.of (FibX n I A)) (punct I A) ⟶
    TopPair.ofSubset (X := TopCat.of (SmashY I A)) ({zeroY I A}ᶜ) :=
  TopPair.ofSubsetMap (smashHom I A) (mapsTo_smash_punct I A)

/-- The open part of the source: the complement of the fat wedge, as a preimage. -/
abbrev openX : Set (FibX n I A) := fibreSmash I A ⁻¹' ({∞}ᶜ : Set (SmashY I A))

theorem bijective_restrictPreimage [Nonempty (PosIdx I A)] :
    Function.Bijective (({∞}ᶜ : Set (SmashY I A)).restrictPreimage (fibreSmash I A)) := by
  constructor
  · intro x y hxy
    have h : fibreSmash I A x.1 = fibreSmash I A y.1 := congrArg Subtype.val hxy
    rcases (ker_fibreSmash I A x.1 y.1).1 h with h | ⟨hx, _⟩
    · exact Subtype.ext h
    · rw [fatWedge_eq_preimage] at hx
      exact absurd hx x.2
  · intro z
    obtain ⟨x, hx⟩ := fibreSmash_surjective I A z.1
    exact ⟨⟨x, by simp only [Set.mem_preimage, hx]; exact z.2⟩, Subtype.ext hx⟩

/-- **The smash on the complement of the fat wedge is a homeomorphism onto `Y ∖ ∞`.** -/
def smashOpenHomeo [Nonempty (PosIdx I A)] : openX I A ≃ₜ ({∞}ᶜ : Set (SmashY I A)) :=
  (Equiv.ofBijective _ (bijective_restrictPreimage I A)).toHomeomorphOfContinuousClosed
    ((continuous_fibreSmash I A).restrictPreimage)
    (((continuous_fibreSmash I A).isClosedMap).restrictPreimage _)

theorem smashOpenHomeo_apply [Nonempty (PosIdx I A)] (x : openX I A) :
    (smashOpenHomeo I A x).1 = fibreSmash I A x.1 := rfl

theorem interior_union_X :
    interior (openX I A) ∪ interior (punct I A) = Set.univ := by
  have h1 : IsOpen (openX I A) := isOpen_compl_singleton.preimage (continuous_fibreSmash I A)
  have h2 : IsOpen (punct I A) := isOpen_iUnion fun t => isOpen_thick I A {t.1}
  rw [h1.interior_eq, h2.interior_eq]
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases hx : fibreSmash I A x = ∞
  · refine Or.inr ?_
    rw [mem_punct_iff, hx]
    exact infty_ne_coe _
  · exact Or.inl hx

theorem interior_union_Y :
    interior ({∞}ᶜ : Set (SmashY I A)) ∪ interior ({zeroY I A}ᶜ) = Set.univ := by
  rw [isOpen_compl_singleton.interior_eq, isOpen_compl_singleton.interior_eq]
  refine Set.eq_univ_of_forall fun y => ?_
  by_cases hy : y = ∞
  · exact Or.inr (by rw [hy]; exact infty_ne_coe _)
  · exact Or.inl hy

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem mapsTo_smash_openX : Set.MapsTo (smashHom I A) (openX I A) ({∞}ᶜ : Set (SmashY I A)) := fun _ hx => hx

theorem smashOpenHomeo_punct [Nonempty (PosIdx I A)] (x : openX I A) :
    x ∈ (Subtype.val ⁻¹' punct I A : Set (openX I A)) ↔
      smashOpenHomeo I A x ∈ (Subtype.val ⁻¹' ({zeroY I A}ᶜ : Set (SmashY I A)) : Set ({∞}ᶜ : Set (SmashY I A))) := by
  change x.1 ∈ punct I A ↔ (smashOpenHomeo I A x).1 ∈ ({zeroY I A}ᶜ : Set (SmashY I A))
  rw [smashOpenHomeo_apply, mem_punct_iff]
  rfl

/-- The isomorphism of excised pairs induced by the actual smash. -/
def smashInterIso [Nonempty (PosIdx I A)] :
    TopPair.interPair (X := TopCat.of (FibX n I A)) (openX I A) (punct I A) ≅
      TopPair.interPair (X := TopCat.of (SmashY I A)) ({∞}ᶜ : Set (SmashY I A)) ({zeroY I A}ᶜ) :=
  TopPair.ofSubsetIso (X := TopCat.of (openX I A)) (Y := TopCat.of ({∞}ᶜ : Set (SmashY I A)))
    (smashOpenHomeo I A) (smashOpenHomeo_punct I A)

theorem interPairMap_smash_eq [Nonempty (PosIdx I A)] :
    TopPair.interPairMap (smashHom I A) (mapsTo_smash_openX I A) (mapsTo_smash_punct I A) = (smashInterIso I A).hom := by
  ext : 2 <;> exact rfl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem isIso_interPairMap_smash [Nonempty (PosIdx I A)] (k : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.interPairMap (smashHom I A) (mapsTo_smash_openX I A) (mapsTo_smash_punct I A)) R k) := by
  rw [interPairMap_smash_eq]
  change IsIso ((TopPair.singularHomologyFunctor R k).map (smashInterIso I A).hom)
  infer_instance

theorem smash_excision_square (k : ℕ) :
    TopPair.singularHomologyMap
        (TopPair.interPairMap (smashHom I A) (mapsTo_smash_openX I A) (mapsTo_smash_punct I A)) R k ≫
      TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of (SmashY I A)) ({∞}ᶜ : Set (SmashY I A))
        ({zeroY I A}ᶜ)) R k =
    TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of (FibX n I A)) (openX I A) (punct I A)) R k ≫
      TopPair.singularHomologyMap (smashPair I A) R k := by
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
    TopPair.interPairMap_comp_excisionMap]

/-- **The actual smash is a relative homology isomorphism** `H(∏_t V_t, punct) ≅ H(Y, Y ∖ {0})`. -/
theorem isIso_smashPair [Nonempty (PosIdx I A)] (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (smashPair I A) R k) := by
  have e1 := TopPair.isIso_singularHomologyMap_excisionMap R (X := TopCat.of (FibX n I A)) (openX I A) (punct I A)
    (interior_union_X I A) k
  have e2 := TopPair.isIso_singularHomologyMap_excisionMap R (X := TopCat.of (SmashY I A)) ({∞}ᶜ : Set (SmashY I A))
    ({zeroY I A}ᶜ) (interior_union_Y I A) k
  have e3 := isIso_interPairMap_smash I A R k
  have : IsIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of (FibX n I A)) (openX I A)
      (punct I A)) R k ≫ TopPair.singularHomologyMap (smashPair I A) R k) := by
    rw [← smash_excision_square]
    infer_instance
  exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of (FibX n I A))
    (openX I A) (punct I A)) R k) (TopPair.singularHomologyMap (smashPair I A) R k)

/-- Homotopy inverse continuous maps induce isomorphisms on singular homology. -/
theorem isIso_homologyMap_of_homotopy {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (H₁ : TopCat.Homotopy (f ≫ g) (𝟙 X)) (H₂ : TopCat.Homotopy (g ≫ f) (𝟙 Y)) (k : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map f) R k) := by
  refine ⟨SSet.homologyMap (TopCat.toSSet.map g) R k, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, ← CategoryTheory.Functor.map_comp, ← SSet.homologyMap_id,
      ← CategoryTheory.Functor.map_id]
    exact SSet.Homotopy.congr_homologyMap (TopCat.Homotopy.toSSet H₁) R k
  · rw [← SSet.homologyMap_comp, ← CategoryTheory.Functor.map_comp, ← SSet.homologyMap_id,
      ← CategoryTheory.Functor.map_id]
    exact SSet.Homotopy.congr_homologyMap (TopCat.Homotopy.toSSet H₂) R k

theorem infty_mem_compl_zero : Set.MapsTo (𝟙 (TopCat.of (SmashY I A))) ({∞} : Set (SmashY I A)) ({zeroY I A}ᶜ) :=
  fun y hy => by
    rw [Set.mem_singleton_iff.1 hy]
    exact infty_ne_coe _

/-- The inclusion of pairs `(Y, ∞) ⟶ (Y, Y ∖ {0})`. -/
abbrev inftyPair : TopPair.ofSubset (X := TopCat.of (SmashY I A)) ({∞} : Set (SmashY I A)) ⟶
    TopPair.ofSubset (X := TopCat.of (SmashY I A)) ({zeroY I A}ᶜ) :=
  TopPair.ofSubsetMap (𝟙 _) (infty_mem_compl_zero I A)

/-- The outward deformation of `Y ∖ {0}`. -/
def punctOut : C(unitInterval × ({zeroY I A}ᶜ : Set (SmashY I A)), ({zeroY I A}ᶜ : Set (SmashY I A))) where
  toFun p := ⟨outward (p.1, p.2.1), outward_ne_zero p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.2 fun p => ?_
    exact (continuousAt_outward (s := p.1) p.2.2).comp
      (f := fun q : unitInterval × ({zeroY I A}ᶜ : Set (SmashY I A)) => (q.1, q.2.1))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt

/-- The constant retraction `Y ∖ {0} → {∞}`. -/
def toInftyPt : TopCat.of ({zeroY I A}ᶜ : Set (SmashY I A)) ⟶ TopCat.of ({∞} : Set (SmashY I A)) :=
  TopCat.ofHom (ContinuousMap.const _ ⟨∞, rfl⟩)

theorem isIso_homologyMap_inftyPair_snd (k : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd (inftyPair I A))) R k) := by
  refine isIso_homologyMap_of_homotopy R _ (toInftyPt I A) ?_ ?_ k
  · refine (ContinuousMap.Homotopy.refl (ContinuousMap.id ({∞} : Set (SmashY I A)))).cast ?_ rfl
    ext y
    exact Set.mem_singleton_iff.1 y.2
  · refine ContinuousMap.Homotopy.symm
      { toContinuousMap := punctOut I A
        map_zero_left := fun y => Subtype.ext (outward_zero y.1)
        map_one_left := fun y => Subtype.ext (outward_one y.1) }

theorem isIso_homologyMap_inftyPair_fst (k : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst (inftyPair I A))) R k) := by
  change IsIso (SSet.homologyMap (TopCat.toSSet.map (𝟙 _)) R k)
  rw [CategoryTheory.Functor.map_id, SSet.homologyMap_id]
  infer_instance

/-- **`(Y, ∞) → (Y, Y ∖ {0})` is a relative homology isomorphism** (five lemma). -/
theorem isIso_inftyPair (k : ℕ) : IsIso (TopPair.singularHomologyMap (inftyPair I A) R k) :=
  TopPair.isIso_singularHomologyMap_of_isIso (R := R) (inftyPair I A) k
    (isIso_homologyMap_inftyPair_fst I A R k) (isIso_homologyMap_inftyPair_snd I A R k)
    (fun m _ => isIso_homologyMap_inftyPair_fst I A R m) (fun m _ => isIso_homologyMap_inftyPair_snd I A R m)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
