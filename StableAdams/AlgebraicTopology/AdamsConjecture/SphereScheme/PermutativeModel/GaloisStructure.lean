module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.Action
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.DGLModelBaseChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelBaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Galois structures of the actual sphere systems and the equivariance of the zigzag
-/

open CategoryTheory AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

open GradedPermCat EtGamma

/-- The Galois structure of `(D, GL)` over `Spec ℂ`: base change along `Spec ρ`. -/
noncomputable abbrev galDGL (ρ : Gal ℂ) : BCHom (galSpec ρ) fixedDGL fixedDGL :=
  bcDGL (B := specC) (B' := specC) (galSpec ρ)

/-- The Galois structure of `(E, N)` over `Spec ℂ`: base change along `Spec ρ`. -/
noncomputable abbrev galEN (ρ : Gal ℂ) : BCHom (galSpec ρ) fixedEN fixedEN :=
  bcEN (B := specC) (B' := specC) (galSpec ρ)

/-- The Galois structure of `(S, N)` over `Spec ℂ`: base change along `Spec ρ`. -/
noncomputable abbrev galSN (ρ : Gal ℂ) : BCHom (galSpec ρ) fixedSN fixedSN :=
  bcSN (B := specC) (B' := specC) (galSpec ρ)

/-- The base changes of `(D, GL)` along `Spec ρ` satisfy the Galois
laws. -/
theorem galoisLaws_DGL :
    EtGamma.GaloisLaws (fun ρ : Gal ℂ => bcDGL (B := specC) (B' := specC) (galSpec ρ)) :=
  ⟨fun i s => bcDGL_id_X _ galSpec_one i s, fun i => bcDGL_id_G _ galSpec_one i,
    fun ρ σ i s => bcDGL_comp_X _ _ _ (galSpec_mul ρ σ) i s,
    fun ρ σ i => bcDGL_comp_G _ _ _ (galSpec_mul ρ σ) i⟩

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

end StableAdams.AlgebraicPermutativeCategories
