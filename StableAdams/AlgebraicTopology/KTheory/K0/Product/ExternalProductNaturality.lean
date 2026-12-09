module

public import StableAdams.AlgebraicTopology.KTheory.K0.Product.ExternalProduct
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Functoriality
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

set_option backward.privateInPublic true

/-!
# Naturality of projection-cycle external products

Adapted from SauersML/group-approximation@f541c13486b24a4986380f16f97e6b61ee4da55f,
GroupApproximation/KTheory/TensorNatural.lean (SHA256
a99f2f1bf9a9c6ab252843b830fa28599ee4ca2e1a8d76fb13b16f9473aa206b),
Apache License 2.0. This proves the Kronecker product commutes with compatible
coefficient star-ring homomorphisms. It does not compute the cone K-ring.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

section NonUnital

variable {A B C A' B' C' : Type*} [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B]
  [StarRing B] [NonUnitalSemiring C] [StarRing C] [NonUnitalSemiring A'] [StarRing A']
  [NonUnitalSemiring B'] [StarRing B'] [NonUnitalSemiring C'] [StarRing C']

/-- Entrywise application of compatible `*`-homomorphisms commutes with the Kronecker
product. -/
theorem kron_map (μ : StarPairing A B C) (μ' : StarPairing A' B' C') (f : A →⋆ₙ+* A')
    (g : B →⋆ₙ+* B') (h : C →⋆ₙ+* C') (hμ : ∀ a b, h (μ.toFun a b) = μ'.toFun (f a) (g b))
    {m n : ℕ} (p : Matrix (Fin m) (Fin m) A) (q : Matrix (Fin n) (Fin n) B) :
    (kron μ p q).map h = kron μ' (p.map f) (q.map g) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.map_apply, kron_apply, hμ]

/-- Transport of an external product of cycles along compatible `*`-homomorphisms. -/
theorem Cycle.map_extProd (μ : StarPairing A B C) (μ' : StarPairing A' B' C')
    (f : A →⋆ₙ+* A') (g : B →⋆ₙ+* B') (h : C →⋆ₙ+* C')
    (hμ : ∀ a b, h (μ.toFun a b) = μ'.toFun (f a) (g b)) (x : Cycle A) (y : Cycle B) :
    (Cycle.extProd μ x y).map h = Cycle.extProd μ' (x.map f) (y.map g) :=
  Cycle.eq_of_proj_eq (kron_map μ μ' f g h hμ x.proj y.proj)

namespace KZero

private theorem kzero_hom_ext {D : Type*} [NonUnitalSemiring D] [StarRing D] {G : Type*}
    [AddCommGroup G] {φ ψ : KZero D →+ G} (hφψ : ∀ x : Cycle D, φ (mk x) = ψ (mk x)) :
    φ = ψ := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  exact AddMonoidHom.ext fun v => Quotient.inductionOn v fun x => hφψ x

/-- **Naturality of the external product on `K₀`** for compatible coefficient
`*`-homomorphisms. -/
theorem map_extProd (μ : StarPairing A B C) (μ' : StarPairing A' B' C') (f : A →⋆ₙ+* A')
    (g : B →⋆ₙ+* B') (h : C →⋆ₙ+* C') (hμ : ∀ a b, h (μ.toFun a b) = μ'.toFun (f a) (g b))
    (a : KZero A) (b : KZero B) :
    map h (extProd μ a b) = extProd μ' (map f a) (map g b) := by
  have key : (AddMonoidHom.compHom (map h) :
        (KZero B →+ KZero C) →+ (KZero B →+ KZero C')).comp (extProd μ) =
      (AddMonoidHom.compHom' (map g) :
        (KZero B' →+ KZero C') →+ (KZero B →+ KZero C')).comp ((extProd μ').comp (map f)) :=
    kzero_hom_ext fun x => kzero_hom_ext fun y => by
      show map h (extProd μ (mk x) (mk y)) = extProd μ' (map f (mk x)) (map g (mk y))
      rw [extProd_mk, map_mk, map_mk, map_mk, extProd_mk, Cycle.map_extProd μ μ' f g h hμ]
  exact DFunLike.congr_fun (DFunLike.congr_fun key a) b

end KZero

end NonUnital

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
