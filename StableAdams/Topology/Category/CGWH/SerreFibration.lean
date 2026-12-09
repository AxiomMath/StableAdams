module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import StableAdams.Topology.Homotopy.SerreFibration.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.RealizedHorn
import StableAdams.Topology.Homotopy.Cube.SimplexCube
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Kan fibrations of singular complexes come from Serre fibrations

* `hasRLPSet_range`: lifting against an embedding gives lifting against the inclusion of its
  range.
* `isSerre_of_rlp`: if `Sing p` is a Kan fibration then `p` is a Serre fibration (cube-tested,
  `StableAdams.GammaSpaceHomotopyTheory.Serre.IsSerre`): `Sing p` lifts
  against the anodyne extension `Δ[m] ◁ Λ[1, 0] ⟶ Δ[m] ⊗ Δ[1]`, whose realization is, through the
  product comparison `cgwhProductHomeo` and the homeomorphisms `|Δ[m]| ≅ Iᵐ`, `|Δ[1]| ≅ I`, the
  inclusion `Iᵐ × {0} ⊆ Iᵐ × I`.
-/

open CategoryTheory Limits Topology MorphismProperty HomotopicalAlgebra Simplicial
  MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TopModel

open StableAdams.GammaSpaceHomotopyTheory.Serre

/-- Lifting against an embedding gives lifting against the inclusion of its range. -/
lemma hasRLPSet_range {A X E B : TopCat.{u}} (j : A ⟶ X) (hj : IsEmbedding j) (p : E ⟶ B)
    [HasLiftingProperty j p] : HasRLPSet (Set.range j) p.hom := by
  intro g h hgh
  let θ := hj.toHomeomorph
  have hθ : ∀ a, ((θ a : Set.range j) : X) = j a := fun a => rfl
  have sq : CommSq (TopCat.ofHom (g.comp (θ : C(A, Set.range j)))) j p (TopCat.ofHom h) := ⟨by
    ext a
    change p (g (θ a)) = h (j a)
    rw [← hθ, hgh]⟩
  refine ⟨sq.lift.hom, fun s => ?_, ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, θ a = s := θ.surjective s
    have := ConcreteCategory.congr_hom sq.fac_left a
    change sq.lift (j a) = g (θ a) at this
    rw [← ha, ← this, hθ]
  · have := sq.fac_right
    ext x
    exact ConcreteCategory.congr_hom this x

/-- The identity of a compactly generated space is a homeomorphism from its kification. -/
noncomputable def kSpaceHomeo (Y : Type u) [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Y] :
    KSpace Y ≃ₜ Y where
  toEquiv := Equiv.refl _
  continuous_toFun := continuous_ofKSpace Y
  continuous_invFun := continuous_toKSpace (Z := Y) (Y := Y) id continuous_id

lemma mem_range_whiskerLeft_horn (m : ℕ) (y : |(Δ[m] : SSet.{u}) ⊗ Δ[1]|) :
    y ∈ Set.range (SSet.toTop.map ((Δ[m] : SSet.{u}) ◁ Λ[1, 0].ι)) ↔
      (ProdSimplex.cgwhProductHomeo (Δ[m] : SSet.{u}) Δ[1] y : |(Δ[m] : SSet.{u})| × |Δ[1]|).2 ∈
        Set.range (SSet.toTop.map (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι) := by
  have nat := fun z => ProdSimplex.cgwhProductHomeo_naturality (K := (Δ[m] : SSet.{u}))
    (M := (Λ[1, 0] : SSet.{u})) (𝟙 _) (Λ[1, 0].ι) z
  simp only [MonoidalCategory.id_tensorHom, CategoryTheory.Functor.map_id] at nat
  constructor
  · rintro ⟨z, rfl⟩
    rw [nat]
    exact ⟨_, rfl⟩
  · rintro ⟨a, ha⟩
    let c := ProdSimplex.cgwhProductHomeo (Δ[m] : SSet.{u}) (Λ[1, 0] : SSet.{u})
    let z := c.symm ((ProdSimplex.cgwhProductHomeo (Δ[m] : SSet.{u}) Δ[1] y :
      |(Δ[m] : SSet.{u})| × |Δ[1]|).1, a)
    refine ⟨z, (ProdSimplex.cgwhProductHomeo (Δ[m] : SSet.{u}) Δ[1]).injective ?_⟩
    have h1 := nat z
    have h2 : (c z : |(Δ[m] : SSet.{u})| × |(Λ[1, 0] : SSet.{u})|) =
        ((ProdSimplex.cgwhProductHomeo (Δ[m] : SSet.{u}) Δ[1] y :
          |(Δ[m] : SSet.{u})| × |Δ[1]|).1, a) := c.apply_symm_apply _
    rw [h2] at h1
    rw [h1]
    exact Prod.ext rfl ha

/-- **Kan fibrations on singular complexes come from Serre fibrations.** -/
theorem isSerre_of_rlp {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : SSet.modelCategoryQuillen.J.rlp (TopCat.toSSet.map p)) : IsSerre p.hom := by
  intro m g H _ hH0
  -- the anodyne extension `Δ[m] ◁ Λ[1, 0]`
  let j := (Δ[m] : SSet.{u}) ◁ Λ[1, 0].ι
  have hj : SSet.anodyneExtensions j :=
    SSet.anodyneExtensions.whiskerLeft (SSet.anodyneExtensions.horn_ι (n := 1) 0) _
  have : Mono j := (KanQuillen.anodyneExtensions_le_monomorphisms _ hj)
  have : HasLiftingProperty j (TopCat.toSSet.map p) := hj _
    (by rw [SSet.modelCategoryQuillen.fibrations_eq]; exact hp)
  have : HasLiftingProperty (SSet.toTop.map j) p := (sSetTopAdj.hasLiftingProperty_iff _ _).2 this
  have hR := hasRLPSet_range (SSet.toTop.map j)
    (ClosedMono.isClosedEmbedding_toTop_map j).isEmbedding p
  -- the homeomorphism of pairs
  obtain ⟨ψ, -⟩ := SimplexCube.exists_simplexCubeHomeo (n := m)
  let φm := RealizationPiZero.stdSimplexHomeo.{u} m
  let φ1 := RealizationPiZero.stdSimplexHomeo.{u} 1
  let σ := stdSimplexHomeomorphUnitInterval
  have : CompactSpace |(Δ[m] : SSet.{u})| := FiniteRealization.compactSpace_of_finite _
  have : CompactSpace |(Δ[1] : SSet.{u})| := FiniteRealization.compactSpace_of_finite _
  let κ := kSpaceHomeo (|(Δ[m] : SSet.{u})| × |(Δ[1] : SSet.{u})|)
  let c := ProdSimplex.cgwhProductHomeo (Δ[m] : SSet.{u}) Δ[1]
  let e : Cube m × unitInterval ≃ₜ |(Δ[m] : SSet.{u}) ⊗ Δ[1]| :=
    ((ψ.symm.trans φm).prodCongr (σ.symm.trans φ1)).trans (κ.symm.trans c.symm)
  have he : ∀ x, e x ∈ Set.range (SSet.toTop.map j) ↔ x ∈ Set.ofPred (fun x : Cube m × unitInterval => x.2 = 0) := by
    rintro ⟨x, t⟩
    rw [mem_range_whiskerLeft_horn]
    have : (c (e (x, t)) : |(Δ[m] : SSet.{u})| × |Δ[1]|).2 = φ1 (σ.symm t) := by
      change (c (c.symm (κ.symm _)) : |(Δ[m] : SSet.{u})| × |Δ[1]|).2 = _
      rw [c.apply_symm_apply]
      rfl
    rw [this, range_toTop_horn]
    change _ ↔ t = 0
    constructor
    · rintro ⟨w, ⟨k, hk, hk0⟩, hw⟩
      have hw' : w = σ.symm t := φ1.injective hw
      have hk1 : k = 1 := by
        rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with h | h <;> [exact absurd h hk; exact h]
      subst hk1
      have : (σ (σ.symm t) : ℝ) = (σ.symm t : stdSimplex ℝ (Fin 2)) 1 := rfl
      rw [σ.apply_symm_apply, ← hw', hk0] at this
      exact Subtype.ext this
    · intro ht
      subst ht
      refine ⟨σ.symm 0, ⟨1, by decide, ?_⟩, rfl⟩
      have : (σ (σ.symm 0) : ℝ) = (σ.symm 0 : stdSimplex ℝ (Fin 2)) 1 := rfl
      rw [σ.apply_symm_apply] at this
      rw [← this]
      rfl
  have hS := HasRLPSet.of_homeomorph e he hR
  obtain ⟨L, hL0, hL⟩ := hS ⟨fun s => g s.1.1, g.continuous.comp
    (continuous_fst.comp continuous_subtype_val)⟩ H (fun s => by
      obtain ⟨⟨x, t⟩, ht⟩ := s
      change t = 0 at ht
      subst ht
      exact hH0 x)
  refine ⟨L, fun x => hL0 ⟨(x, 0), rfl⟩, hL⟩

end StableAdams.GammaSpaceHomotopyTheory.TopModel
