module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.UnitaryInclusionFiberwise
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank fibres of a simplicial set with a locally constant rank; restriction of weak equivalences

Generic, universe `0`. A *rank* on a simplicial set `X` is a map `ρ : X ⟶ cst D` to the constant simplicial set on
a type `D` (a locally constant function, natural in simplicial operators).

* **`rfib ρ d`**, the rank-`d` fibre (a subobject of `X`); **`rfibSigmaIso ρ : X ≅ ∐_d rfib ρ d`**;
* **`rank_ext`**: two ranks agree as soon as they agree on vertices;
* `rfibMap f hf d` for `f ≫ ρY = ρX`, and **`rfib_sigma`**: `f` is the coproduct of its fibre maps;
* **`rfibMap_weak`**: a weak equivalence over the ranks restricts to a weak equivalence on EVERY fibre
  (`isWeakEquivalence_of_sigmaMapSS`).
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable {D : Type}

/-- The constant simplicial set on `D`. -/
abbrev cst (D : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj D

variable {X Y : SSet.{0}} (ρ : X ⟶ cst D)

lemma rank_map {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') (σ : X.obj K) : ρ.app K' (X.map θ σ) = ρ.app K σ :=
  (NatTrans.naturality_apply ρ θ σ).trans rfl

/-- **The rank-`d` fibre.** -/
def rfib (d : D) : SSet.{0} where
  obj K := {σ : X.obj K // ρ.app K σ = d}
  map θ := ↾fun σ => ⟨X.map θ σ.1, (rank_map ρ θ σ.1).trans σ.2⟩
  map_id K := by
    ext σ
    exact Functor.map_id_apply X K σ.1
  map_comp θ θ' := by
    ext σ
    exact Functor.map_comp_apply X θ θ' σ.1

lemma rfib_sigma_eq {K : SimplexCategoryᵒᵖ} (σ : X.obj K) (d d' : D) (h : ρ.app K σ = d) (h' : ρ.app K σ = d') :
    (⟨d, ⟨σ, h⟩⟩ : Σ e, (rfib ρ e).obj K) = ⟨d', ⟨σ, h'⟩⟩ := by
  subst h
  subst h'
  rfl

/-- **A ranked simplicial set is the coproduct of its rank fibres.** -/
def rfibSigmaIso : X ≅ SigmaSS (rfib ρ) :=
  NatIso.ofComponents (fun K => Equiv.toIso
    { toFun := fun σ => ⟨ρ.app K σ, ⟨σ, rfl⟩⟩
      invFun := fun e => e.2.1
      left_inv := fun _ => rfl
      right_inv := fun e => by
        obtain ⟨d, σ, hσ⟩ := e
        subst hσ
        rfl })
    fun {K K'} θ => by
      refine ConcreteCategory.hom_ext _ _ fun σ => ?_
      change (⟨ρ.app K' (X.map θ σ), ⟨X.map θ σ, rfl⟩⟩ : Σ e, (rfib ρ e).obj K') =
        ⟨ρ.app K σ, ⟨X.map θ σ, rank_map ρ θ σ⟩⟩
      exact rfib_sigma_eq ρ _ _ _ rfl (rank_map ρ θ σ)

/-- **Ranks agree as soon as they agree on vertices.** -/
theorem rank_ext (ρ ρ' : X ⟶ cst D) (h : ∀ x : X _⦋0⦌, ρ.app _ x = ρ'.app _ x) : ρ = ρ' := by
  ext K σ
  change ρ.app K σ = ρ'.app K σ
  obtain ⟨⟨n⟩⟩ := K
  let θ : (op ⦋n⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
  rw [← rank_map ρ θ σ, ← rank_map ρ' θ σ]
  exact h _

variable {ρ} {ρY : Y ⟶ cst D} (f : X ⟶ Y) (hf : f ≫ ρY = ρ)

/-- The fibre maps. -/
def rfibMap (d : D) : rfib ρ d ⟶ rfib ρY d where
  app K := ↾fun σ => ⟨f.app K σ.1, (show ρY.app K (f.app K σ.1) = ρ.app K σ.1 from
    congrArg (fun φ : X ⟶ cst D => φ.app K σ.1) hf).trans σ.2⟩
  naturality K K' θ := by
    ext σ
    refine Subtype.ext ?_
    change f.app K' (X.map θ σ.1) = Y.map θ (f.app K σ.1)
    exact NatTrans.naturality_apply f θ σ.1

include hf in
/-- **`f` is the coproduct of its fibre maps.** -/
theorem rfib_sigma : f ≫ (rfibSigmaIso ρY).hom = (rfibSigmaIso ρ).hom ≫ sigmaMapSS (rfibMap f hf) := by
  ext K σ
  change (⟨ρY.app K (f.app K σ), ⟨f.app K σ, rfl⟩⟩ : Σ e, (rfib ρY e).obj K) =
    ⟨ρ.app K σ, ⟨f.app K σ, _⟩⟩
  exact rfib_sigma_eq ρY _ _ _ rfl _

include hf in
/-- **A weak equivalence over the ranks is weak on every rank fibre.** -/
theorem rfibMap_weak (hw : SSetW.IsWeakEquivalence f) (d : D) : SSetW.IsWeakEquivalence (rfibMap f hf d) := by
  refine isWeakEquivalence_of_sigmaMapSS (rfibMap f hf) ?_ d
  refine weak_of_conj (rfibSigmaIso ρ).symm (rfibSigmaIso ρY).symm ?_ hw
  rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← rfib_sigma f hf, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end StableAdams.AlgebraicPermutativeCategories.RankLocal
