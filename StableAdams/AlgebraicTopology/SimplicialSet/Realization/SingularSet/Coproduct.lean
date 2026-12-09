module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

@[expose] public section

/-!
# The singular complex preserves coproducts

For a family `Q : ι → TopCat.{0}` and the actual topological disjoint union `Σ i, Q i`:

* **`sigmaIncl i : Q i ⟶ Σ Q`**, and **`singCofan Q`**: the cofan `Sing Q i ⟶ Sing (Σ Q)` of their singular maps;
* **`singCofanIsColimit Q`**: it is a colimit cofan in `SSet` — every topological simplex is connected, so every
  singular simplex of `Σ Q` lies in exactly one summand (`exists_sigma_lift`), levelwise in `Type` via
  `CofanTypes.isColimit_mk`, then by `evaluationJointlyReflectsColimits`;
* **`singSigmaIso Q : ∐ Sing Q i ≅ Sing (Σ Q)`**, with **`ι_singSigmaIso`**: it is the canonical map on summands.
-/

open CategoryTheory Limits Simplicial Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

variable {ι : Type} (Q : ι → TopCat.{0})

/-- The topological disjoint union. -/
abbrev sigmaTop : TopCat.{0} := TopCat.of (Σ i, Q i)

/-- The summand inclusion, as a continuous map. -/
def sigmaMkC (i : ι) : C(Q i, Σ k, Q k) := ⟨@Sigma.mk ι (fun k => Q k) i, continuous_sigmaMk⟩

/-- The summand inclusion. -/
def sigmaIncl (i : ι) : Q i ⟶ sigmaTop Q := TopCat.ofHom (sigmaMkC Q i)

/-- **A continuous map from a preconnected nonempty space into `Σ Q` lies in one summand.** -/
theorem exists_sigma_lift {S : Type} [TopologicalSpace S] [PreconnectedSpace S] [Nonempty S]
    (σ : C(S, Σ i, Q i)) : ∃ (i : ι) (τ : C(S, Q i)), (sigmaMkC Q i).comp τ = σ := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let i := (σ s₀).1
  have hcl : IsClopen (σ ⁻¹' Set.range (@Sigma.mk ι (fun k => Q k) i)) :=
    (isClopen_range_sigmaMk (X := fun k => Q k) (i := i)).preimage σ.continuous
  have hall : ∀ s, σ s ∈ Set.range (@Sigma.mk ι (fun k => Q k) i) := by
    have h := (isClopen_iff.1 hcl).resolve_left (by
      intro he
      have : s₀ ∈ σ ⁻¹' Set.range (@Sigma.mk ι (fun k => Q k) i) := ⟨(σ s₀).2, rfl⟩
      rw [he] at this
      exact this)
    intro s
    have : s ∈ σ ⁻¹' Set.range (@Sigma.mk ι (fun k => Q k) i) := by rw [h]; trivial
    exact this
  let τ : S → Q i := fun s => (hall s).choose
  have hτ : ∀ s, (@Sigma.mk ι (fun k => Q k) i (τ s)) = σ s := fun s => (hall s).choose_spec
  have hc : Continuous τ := by
    rw [(IsEmbedding.sigmaMk (σ := fun k => Q k) (i := i)).continuous_iff]
    have : (@Sigma.mk ι (fun k => Q k) i ∘ τ : S → Σ k, Q k) = σ := funext hτ
    rw [this]
    exact σ.continuous
  exact ⟨i, ⟨τ, hc⟩, ContinuousMap.ext hτ⟩

/-- The cofan of singular maps. -/
abbrev singCofan : Cofan (fun i => TopCat.toSSet.obj (Q i)) :=
  Cofan.mk (TopCat.toSSet.obj (sigmaTop Q)) (fun i => TopCat.toSSet.map (sigmaIncl Q i))

/-- Levelwise: the evaluated cofan is a colimit in `Type`. -/
def levelIsColimit (n : SimplexCategoryᵒᵖ) :
    IsColimit (Cofan.mk ((TopCat.toSSet.obj (sigmaTop Q)).obj n)
      (fun i => (TopCat.toSSet.map (sigmaIncl Q i)).app n)) := by
  let e := fun (X : TopCat.{0}) => TopCat.toSSetObjEquiv X n
  have hmap : ∀ (i : ι) (x : (TopCat.toSSet.obj (Q i)).obj n),
      e (sigmaTop Q) ((TopCat.toSSet.map (sigmaIncl Q i)).app n x) =
        (sigmaMkC Q i).comp (e (Q i) x) := by
    intro i x; exact ContinuousMap.ext fun s => rfl
  refine ((Cofan.isColimit_cofanTypes_iff _).1 (CofanTypes.isColimit_mk _ ?_ ?_ ?_)).some
  · intro x
    have : PreconnectedSpace (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) := inferInstance
    obtain ⟨i, τ, hτ⟩ := exists_sigma_lift Q (e (sigmaTop Q) x)
    refine ⟨i, (e (Q i)).symm τ, (e (sigmaTop Q)).injective ?_⟩
    change e (sigmaTop Q) ((TopCat.toSSet.map (sigmaIncl Q i)).app n ((e (Q i)).symm τ)) = _
    rw [hmap, Equiv.apply_symm_apply, hτ]
  · intro i x y h
    apply (e (Q i)).injective
    have h' := congrArg (e (sigmaTop Q)) h
    change e (sigmaTop Q) ((TopCat.toSSet.map (sigmaIncl Q i)).app n x) =
      e (sigmaTop Q) ((TopCat.toSSet.map (sigmaIncl Q i)).app n y) at h'
    rw [hmap, hmap] at h'
    ext s
    exact eq_of_heq (Sigma.mk.inj_iff.1 (congrArg (fun f : C(_, Σ k, Q k) => f s) h')).2
  · intro i k x y h
    have h' := congrArg (e (sigmaTop Q)) h
    change e (sigmaTop Q) ((TopCat.toSSet.map (sigmaIncl Q i)).app n x) =
      e (sigmaTop Q) ((TopCat.toSSet.map (sigmaIncl Q k)).app n y) at h'
    rw [hmap, hmap] at h'
    obtain ⟨s⟩ : Nonempty (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) := inferInstance
    exact congrArg Sigma.fst (congrArg (fun f : C(_, Σ k, Q k) => f s) h')

/-- **`Sing` preserves the coproduct `Σ Q`.** -/
def singCofanIsColimit : IsColimit (singCofan Q) :=
  evaluationJointlyReflectsColimits _ fun n =>
    (isColimitMapCoconeCofanMkEquiv ((evaluation _ _).obj n) _ _).symm (levelIsColimit Q n)

/-- **`∐ Sing Q i ≅ Sing (Σ Q)`.** -/
def singSigmaIso : ∐ (fun i => TopCat.toSSet.obj (Q i)) ≅ TopCat.toSSet.obj (sigmaTop Q) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (singCofanIsColimit Q)

theorem ι_singSigmaIso (i : ι) :
    Sigma.ι (fun i => TopCat.toSSet.obj (Q i)) i ≫ (singSigmaIso Q).hom = TopCat.toSSet.map (sigmaIncl Q i) :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (singCofanIsColimit Q) ⟨i⟩

end StableAdams.ConnectiveComplexKTheory.CWTransport
