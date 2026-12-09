module

public import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IntegralComparison
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Flat integral coefficients commute with homology

Generic part. For an exact additive functor `F : C ⥤ D` between abelian categories (preserving
finite limits and finite colimits), the canonical comparison `bMap F K i : F(H_i K) ⟶ H_i(F K)`,
`F[z] ↦ [F z]`, of `StableAdams.ArithmeticFractureSquare.IntegralCoeff` is an isomorphism for every complex `K`
(`isIso_bMap`): the map of cycles `cyclesCmp` is an isomorphism because `F` preserves the kernel
presenting the cycles, and `bMap` is then the induced map of cokernels.

Specialisation. For a commutative ring `R` flat over `ℤ`, extension of scalars `R ⊗_ℤ -` preserves
finite limits (Mathlib `ModuleCat.preservesFiniteLimits_extendScalars_of_flat`), so the canonical
map `R ⊗_ℤ H_n(C) ⟶ H_n(R ⊗_ℤ C)`, `r ⊗ [z] ↦ [r ⊗ z]`, is an isomorphism for every complex `C` of
abelian groups and every `n`, natural in chain maps and compatible with the coefficient unit
(`r = 1`). Composed with the chain isomorphism `t_P` of
the integral coefficient chain comparison it gives the isomorphisms
`R ⊗_ℤ H_n(P; ℤ) ≅ H_n(P; R)` for every pair of simplicial sets `P` (in particular every ordinary
singular pair `(Sing X, Sing A)`, `A = ∅` allowed, and the relative quotient complexes), natural in
maps of pairs and commuting with the quotient maps and the connecting maps.

Convention: as in `StableAdams.ArithmeticFractureSquare.IntegralCoeff`, the tensor product is written `R ⊗_ℤ C`
(Mathlib's `extendScalars`), the `R`-module `C ⊗_ℤ R` up to the symmetry of `⊗`;
integral coefficients in universe `u` are `ULift ℤ`.
-/

open CategoryTheory Limits Simplicial Opposite
open scoped ChangeOfRings

universe u v

namespace StableAdams.ArithmeticFractureSquare.FlatCoeff

open StableAdams.ArithmeticFractureSquare.SingularRingPair StableAdams.ArithmeticFractureSquare.IntegralCoeff

/-! ### Generic: an exact functor commutes with homology -/

section Generic

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] [PreservesFiniteLimits F]
  {ι : Type*} {c : ComplexShape ι}

/-- The inverse of the cycles comparison, from `F` preserving the kernel of `d`. -/
noncomputable def cyclesCmpInv (K : HomologicalComplex C c) (i : ι) :
    ((F.mapHomologicalComplex c).obj K).cycles i ⟶ F.obj (K.cycles i) :=
  (KernelFork.mapIsLimit _ (K.cyclesIsKernel i (c.next i) rfl) F).lift
    (KernelFork.ofι (((F.mapHomologicalComplex c).obj K).iCycles i)
      (((F.mapHomologicalComplex c).obj K).iCycles_d i (c.next i)))

omit [PreservesFiniteColimits F] in
@[reassoc (attr := simp)]
lemma cyclesCmpInv_map_iCycles (K : HomologicalComplex C c) (i : ι) :
    cyclesCmpInv F K i ≫ F.map (K.iCycles i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i :=
  (KernelFork.mapIsLimit _ (K.cyclesIsKernel i (c.next i) rfl) F).fac _ WalkingParallelPair.zero

/-- **The cycles comparison is an isomorphism** for an exact `F`. -/
instance isIso_cyclesCmp (K : HomologicalComplex C c) (i : ι) : IsIso (cyclesCmp F K i) := by
  refine ⟨⟨cyclesCmpInv F K i, ?_, ?_⟩⟩
  · apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ (K.cyclesIsKernel i (c.next i) rfl) F)
    change (cyclesCmp F K i ≫ cyclesCmpInv F K i) ≫ F.map (K.iCycles i) =
      𝟙 _ ≫ F.map (K.iCycles i)
    rw [Category.assoc, cyclesCmpInv_map_iCycles, cyclesCmp_i, Category.id_comp]
  · rw [← cancel_mono (((F.mapHomologicalComplex c).obj K).iCycles i), Category.assoc,
      cyclesCmp_i, cyclesCmpInv_map_iCycles, Category.id_comp]

/-- The inverse of the homology comparison: `[w] ↦ F[cyclesCmp⁻¹ w]`. -/
noncomputable def bMapInv (K : HomologicalComplex C c) (i : ι) :
    ((F.mapHomologicalComplex c).obj K).homology i ⟶ F.obj (K.homology i) :=
  (((F.mapHomologicalComplex c).obj K).homologyIsCokernel (c.prev i) i rfl).desc
    (CokernelCofork.ofπ (inv (cyclesCmp F K i) ≫ F.map (K.homologyπ i)) (by
      rw [← map_toCycles_cyclesCmp, Category.assoc, IsIso.hom_inv_id_assoc, ← F.map_comp,
        HomologicalComplex.toCycles_comp_homologyπ, F.map_zero]))

omit [PreservesFiniteColimits F] in
@[reassoc (attr := simp)]
lemma homologyπ_bMapInv (K : HomologicalComplex C c) (i : ι) :
    ((F.mapHomologicalComplex c).obj K).homologyπ i ≫ bMapInv F K i =
      inv (cyclesCmp F K i) ≫ F.map (K.homologyπ i) :=
  (((F.mapHomologicalComplex c).obj K).homologyIsCokernel (c.prev i) i rfl).fac _
    WalkingParallelPair.one

/-- **An exact functor commutes with homology**: the canonical comparison
`bMap F K i : F(H_i K) ⟶ H_i(F K)`, `F[z] ↦ [F z]`, is an isomorphism. -/
instance isIso_bMap (K : HomologicalComplex C c) (i : ι) : IsIso (bMap F K i) := by
  refine ⟨⟨bMapInv F K i, ?_, ?_⟩⟩
  · rw [← cancel_epi (F.map (K.homologyπ i)), map_homologyπ_bMap_assoc,
      homologyπ_bMapInv, IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi (((F.mapHomologicalComplex c).obj K).homologyπ i), homologyπ_bMapInv_assoc,
      map_homologyπ_bMap, IsIso.inv_hom_id_assoc, Category.comp_id]

end Generic

/-! ### Flat extension of scalars along `ℤ → R` -/

section Flat

variable (R : Type u) [CommRing R]

/-- For `R` flat over `ℤ`, `R ⊗_ℤ -` preserves injectivity (flatness of the restriction of `R`,
which is linearly equivalent to `R`). -/
lemma injective_tensR_map [Module.Flat ℤ R] {M N : ModuleCat.{u} ℤ} (l : M ⟶ N)
    (hl : Function.Injective l.hom) : Function.Injective ((tensR R).map l).hom := by
  have : Module.Flat ℤ ((restrR R).obj (ModuleCat.of R R)) := Module.Flat.of_linearEquiv (eZLin R)
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (M := (restrR R).obj (ModuleCat.of R R)) l.hom hl

lemma preservesMonomorphisms_tensR [Module.Flat ℤ R] : (tensR R).PreservesMonomorphisms :=
  ⟨fun f hf => (ModuleCat.mono_iff_injective _).2
    (injective_tensR_map R f ((ModuleCat.mono_iff_injective f).1 hf))⟩

/-- For `R` flat over `ℤ`, `R ⊗_ℤ -` preserves finite limits. -/
lemma preservesFiniteLimits_tensR [Module.Flat ℤ R] : PreservesFiniteLimits (tensR R) := by
  have := preservesMonomorphisms_tensR R
  have : (tensR R).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact Functor.preservesFiniteLimits_of_preservesHomology _

/-- **The canonical map `R ⊗_ℤ H_n(C) ⟶ H_n(R ⊗_ℤ C)` is an isomorphism** for `R` flat over `ℤ`,
for every complex `C` of abelian groups (in particular every nonnegative chain complex) and every
degree `n`. -/
theorem isIso_bMap_tensR [Module.Flat ℤ R] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} ℤ) c) (n : ι) : IsIso (bMap (tensR R) K n) := by
  have := preservesFiniteLimits_tensR R
  infer_instance

/-- The pure tensor `1 ⊗ x ∈ R ⊗_ℤ M`. -/
noncomputable abbrev tmul1 (M : ModuleCat.{u} ℤ) (x : M) : (tensR R).obj M :=
  (adjR R).unit.app M x

/-- For `R` flat over `ℤ`, `b_X : R ⊗_ℤ H_n(X; ℤ) ⟶ H_n(X; R)` is an isomorphism for every
simplicial set `X`. -/
theorem isIso_bAbs [Module.Flat ℤ R] (X : SSet.{u}) (n : ℕ) : IsIso (bAbs R X n) := by
  have := isIso_bMap_tensR R (X.chainComplex Zu) n
  unfold bAbs
  infer_instance

end Flat

/-! ### Package -/

end StableAdams.ArithmeticFractureSquare.FlatCoeff
