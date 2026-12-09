module

public import StableAdams.Topology.VectorBundle.Classification.Uniqueness
import StableAdams.Topology.VectorBundle.Classification.AmbientIndependence
import StableAdams.Topology.VectorBundle.Tautological.VectorBundle
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Topology Bundle
open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ProjectionKZeroComparison

variable {X : Type} [TopologicalSpace X] {n N M : ℕ}

theorem rangeMap_mem (f : C(X, Grass n N)) (g : C(X, Grass n M))
    (v : C(X, Matrix (Fin M) (Fin N) ℂ))
    (h : ∀ x, (g x).1 * v x = v x * (f x).1) (z : PbOf f) :
    (g z.1.1).1 *ᵥ (v z.1.1 *ᵥ z.1.2) = v z.1.1 *ᵥ z.1.2 := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, z.2]

def rangeMap (f : C(X, Grass n N)) (g : C(X, Grass n M))
    (v : C(X, Matrix (Fin M) (Fin N) ℂ))
    (h : ∀ x, (g x).1 * v x = v x * (f x).1) : C(PbOf f, PbOf g) :=
  ⟨fun z ↦ ⟨(z.1.1, v z.1.1 *ᵥ z.1.2), rangeMap_mem f g v h z⟩, by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((v.continuous.comp (continuous_fst.comp continuous_subtype_val)).matrix_mulVec
        (continuous_snd.comp continuous_subtype_val))⟩

def rangeHomeo (f : C(X, Grass n N)) (g : C(X, Grass n M))
    (v : C(X, Matrix (Fin M) (Fin N) ℂ))
    (hv : ∀ x, (v x)ᴴ * v x = (f x).1)
    (hw : ∀ x, v x * (v x)ᴴ = (g x).1) : PbOf f ≃ₜ PbOf g := by
  let a : C(PbOf f, PbOf g) := rangeMap f g v fun x ↦ by
    rw [← hw, ← hv, Matrix.mul_assoc]
  let w : C(X, Matrix (Fin N) (Fin M) ℂ) :=
    ⟨fun x ↦ (v x)ᴴ, v.continuous.matrix_conjTranspose⟩
  let b : C(PbOf g, PbOf f) := rangeMap g f w fun x ↦ by
    change (f x).1 * (v x)ᴴ = (v x)ᴴ * (g x).1
    rw [← hw, ← hv, Matrix.mul_assoc]
  refine { toFun := a, invFun := b, left_inv := ?_, right_inv := ?_, continuous_toFun := a.continuous, continuous_invFun := b.continuous }
  · intro z
    apply Subtype.ext
    change (z.1.1, (v z.1.1)ᴴ *ᵥ (v z.1.1 *ᵥ z.1.2)) = z.1
    rw [Matrix.mulVec_mulVec, hv, z.2]
  · intro z
    apply Subtype.ext
    change (z.1.1, v z.1.1 *ᵥ ((v z.1.1)ᴴ *ᵥ z.1.2)) = z.1
    rw [Matrix.mulVec_mulVec, hw, z.2]

def rangePresentation {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    (f : C(X, Grass n N)) (g : C(X, Grass n M))
    (v : C(X, Matrix (Fin M) (Fin N) ℂ))
    (hv : ∀ x, (v x)ᴴ * v x = (f x).1)
    (hw : ∀ x, v x * (v x)ᴴ = (g x).1)
    (P : Presentation (E := E) f) : Presentation (E := E) g where
  Ψ := P.Ψ.trans (rangeHomeo f g v hv hw)
  fst z := P.fst z
  add x a b := by
    change v (P.Ψ ⟨x, a + b⟩).1.1 *ᵥ (P.Ψ ⟨x, a + b⟩).1.2 =
      v (P.Ψ ⟨x, a⟩).1.1 *ᵥ (P.Ψ ⟨x, a⟩).1.2 +
        v (P.Ψ ⟨x, b⟩).1.1 *ᵥ (P.Ψ ⟨x, b⟩).1.2
    rw [P.fst, P.fst, P.fst, P.add, Matrix.mulVec_add]
  smul x c a := by
    change v (P.Ψ ⟨x, c • a⟩).1.1 *ᵥ (P.Ψ ⟨x, c • a⟩).1.2 =
      c • (v (P.Ψ ⟨x, a⟩).1.1 *ᵥ (P.Ψ ⟨x, a⟩).1.2)
    rw [P.fst, P.fst, P.smul, Matrix.mulVec_smul]

theorem homotopic_of_rectangular_projection_isometry
    (f : C(X, Grass n N)) (g : C(X, Grass n M))
    (v : C(X, Matrix (Fin M) (Fin N) ℂ))
    (hv : ∀ x, (v x)ᴴ * v x = (f x).1)
    (hw : ∀ x, v x * (v x)ᴴ = (g x).1) :
    (ginfC f).Homotopic (ginfC g) :=
  classifying_unique_amb (pullbackTautPres f)
    (rangePresentation f g v hv hw (pullbackTautPres f))

end StableAdams.ProjectionKZeroComparison
