module

public import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IntegralComparison
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import all TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Singular.DiskSphere
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Cellular.Homology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral base change of cellular chains

For a Hausdorff relative CW complex `C` (base `D`) and every commutative ring `R`, the canonical
coefficient map `b` of the skeletal pair `(Xⁿ, Xⁿ⁻¹)`
(`StableAdams.ArithmeticFractureSquare.IntegralCoeff.b`, `r ⊗ [z] ↦ [t(r ⊗ z)]`, defined for any
right exact functor, no flatness) gives in every degree `n` a map
`bCell : R ⊗_ℤ C^cell_n(X, A; ℤ) ⟶ C^cell_n(X, A; R)`, which is an isomorphism (`isIso_bCell`).
These maps commute with the
actual cellular differential `πδ` (`bCell_comm`). On the disk pair, `b` carries the tensored
integral disk class to the coefficient-`R` disk class up to a universal automorphism `diskUnit R n`
of `R` (`b_diskClass`; the comparison of Tau Ceti's chosen generators of `Hₙ(Dⁿ, Sⁿ⁻¹; ℤ)` and
`Hₙ(Dⁿ, Sⁿ⁻¹; R)`).

## The split-complex tensor lemma (categorical form)

`isIso_bMap_of_projective`: for abelian `C`, `D`, an additive right exact `F : C ⥤ D` and a
complex `K : ChainComplex C ℕ` whose terms and homology objects are all projective, the
comparison `bMap F K n : F(Hₙ K) ⟶ Hₙ(F K)` is an isomorphism for every `n`. The proof shows
by induction that each differential `dₙ` is von Neumann regular (`∃ t, dₙ t dₙ = dₙ`), which gives
a retraction `r` of `Zₙ ↪ Kₙ` with `r ι + dₙ t = 1`; these identities survive any additive `F`, so
`F(Zₙ) ≅ Zₙ(F K)`, and right exactness finishes.

For the skeletal pairs the terms are projective (relative chains of a pair of simplicial sets are
retracts of free chains) and the homology is zero outside degree `n` and `∐_{cells} ℤ` in degree
`n` (Tau Ceti's skeletal vanishing and coproduct theorems).

## Scope

The disk-level formula `b_diskClass` involves the automorphism `diskUnit R n` of `R`, which depends
only on `R` and `n`. That `diskUnit R n = 𝟙` (i.e. Tau Ceti's disk generator is compatible with
coefficient change) is not proved here: it requires coefficient-naturality of Tau Ceti's recursive
sphere generators.

The cellular input is adapted from Tau Ceti.
-/

open CategoryTheory Limits Topology Topology.RelCWComplex TauCeti Simplicial
open StableAdams.ArithmeticFractureSquare.IntegralCoeff StableAdams.ArithmeticFractureSquare.SingularRingPair

universe u

namespace StableAdams.ArithmeticFractureSquare.CellularBaseChange

/-! ### Generic: the split-complex tensor lemma -/

section Generic

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]

/-- Splitting data at degree `n`: a retraction `r` of the cycles inclusion and `t` with
`r ≫ ι + dₙ ≫ t = 𝟙`. -/
def SplitAt (K : ChainComplex C ℕ) (n j : ℕ) : Prop :=
  ∃ (r : K.X n ⟶ K.cycles n) (t : K.X j ⟶ K.X n),
    K.iCycles n ≫ r = 𝟙 _ ∧ r ≫ K.iCycles n + K.d n j ≫ t = 𝟙 _

lemma splitAt_zero (K : ChainComplex C ℕ) : SplitAt K 0 0 :=
  ⟨inv (K.iCycles 0), 0, IsIso.hom_inv_id _, by simp⟩

lemma splitAt_succ (K : ChainComplex C ℕ) {k j : ℕ} (h : SplitAt K k j)
    [Projective (K.X k)] [Projective (K.homology k)] : SplitAt K (k + 1) k := by
  obtain ⟨r, -, hr, -⟩ := h
  have : Projective (K.cycles k) := Retract.projective ⟨K.iCycles k, r, hr⟩
  let σ : K.homology k ⟶ K.cycles k := Projective.factorThru (𝟙 _) (K.homologyπ k)
  have hσ : σ ≫ K.homologyπ k = 𝟙 _ := Projective.factorThru_comp _ _
  let S := ShortComplex.mk (K.toCycles (k + 1) k) (K.homologyπ k)
    (K.toCycles_comp_homologyπ (k + 1) k)
  have hS : S.Exact := S.exact_of_g_is_cokernel
    (K.homologyIsCokernel (k + 1) k (ChainComplex.prev ℕ k))
  let e : K.cycles k ⟶ K.cycles k := 𝟙 _ - K.homologyπ k ≫ σ
  have he : e ≫ S.g = 0 := by
    change (𝟙 _ - K.homologyπ k ≫ σ) ≫ K.homologyπ k = 0
    rw [Preadditive.sub_comp, Category.assoc, hσ, Category.id_comp, Category.comp_id, sub_self]
  let L := hS.liftFromProjective e he
  have hL : L ≫ K.toCycles (k + 1) k = e := hS.liftFromProjective_comp e he
  let T : K.X k ⟶ K.X (k + 1) := r ≫ L
  have hd : K.d (k + 1) k = K.toCycles (k + 1) k ≫ K.iCycles k := (K.toCycles_i _ _).symm
  have key : K.d (k + 1) k ≫ T ≫ K.d (k + 1) k = K.d (k + 1) k := by
    have h1 : K.toCycles (k + 1) k ≫ e = K.toCycles (k + 1) k := by
      change K.toCycles (k + 1) k ≫ (𝟙 _ - K.homologyπ k ≫ σ) = _
      rw [Preadditive.comp_sub, K.toCycles_comp_homologyπ_assoc, zero_comp, sub_zero,
        Category.comp_id]
    calc K.d (k + 1) k ≫ T ≫ K.d (k + 1) k
        = K.toCycles (k + 1) k ≫ (K.iCycles k ≫ r) ≫ L ≫ K.toCycles (k + 1) k ≫ K.iCycles k := by
          simp only [hd, T, Category.assoc]
      _ = (K.toCycles (k + 1) k ≫ e) ≫ K.iCycles k := by
          rw [hr, Category.id_comp, reassoc_of% hL, Category.assoc]
      _ = K.d (k + 1) k := by rw [h1, hd]
  let r' : K.X (k + 1) ⟶ K.X (k + 1) := 𝟙 _ - K.d (k + 1) k ≫ T
  have hr' : r' ≫ K.d (k + 1) k = 0 := by
    change (𝟙 _ - K.d (k + 1) k ≫ T) ≫ K.d (k + 1) k = 0
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, key, sub_self]
  refine ⟨K.liftCycles r' k (ChainComplex.next_nat_succ k) hr', T, ?_, ?_⟩
  · rw [← cancel_mono (K.iCycles (k + 1)), Category.assoc, HomologicalComplex.liftCycles_i,
      Category.id_comp]
    change K.iCycles (k + 1) ≫ (𝟙 _ - K.d (k + 1) k ≫ T) = _
    rw [Preadditive.comp_sub, Category.comp_id, K.iCycles_d_assoc, zero_comp, sub_zero]
  · rw [HomologicalComplex.liftCycles_i]
    change (𝟙 _ - K.d (k + 1) k ≫ T) + K.d (k + 1) k ≫ T = 𝟙 _
    rw [sub_add_cancel]

/-- **Every differential of a complex of projectives with projective homology splits.** -/
theorem splitAt_next (K : ChainComplex C ℕ) [∀ k, Projective (K.X k)]
    [∀ k, Projective (K.homology k)] (n : ℕ) : SplitAt K n ((ComplexShape.down ℕ).next n) := by
  induction n with
  | zero => rw [ChainComplex.next_nat_zero]; exact splitAt_zero K
  | succ k ih => rw [ChainComplex.next_nat_succ]; exact splitAt_succ K ih

variable (F : C ⥤ D) [F.Additive]

/-- Split cycles are preserved by every additive functor: `F(Zₙ) ≅ Zₙ(F K)`. -/
theorem isIso_cyclesCmp_of_splitAt (K : ChainComplex C ℕ) (n : ℕ)
    (h : SplitAt K n ((ComplexShape.down ℕ).next n)) :
    IsIso (cyclesCmp F K n) := by
  obtain ⟨r, t, hr, hrt⟩ := h
  refine ⟨((F.mapHomologicalComplex _).obj K).iCycles n ≫ F.map r, ?_, ?_⟩
  · rw [cyclesCmp_i_assoc, ← F.map_comp, hr, F.map_id]
  · rw [← cancel_mono (((F.mapHomologicalComplex _).obj K).iCycles n), Category.assoc,
      Category.assoc, cyclesCmp_i, ← F.map_comp, Category.id_comp]
    have : r ≫ K.iCycles n = 𝟙 _ - K.d n _ ≫ t := eq_sub_of_add_eq hrt
    rw [this, F.map_sub, F.map_id, Preadditive.comp_sub, F.map_comp]
    have h0 : ((F.mapHomologicalComplex _).obj K).iCycles n ≫
        F.map (K.d n ((ComplexShape.down ℕ).next n)) = 0 :=
      ((F.mapHomologicalComplex _).obj K).iCycles_d n _
    rw [reassoc_of% h0, zero_comp, sub_zero]
    exact Category.comp_id _

variable [PreservesFiniteColimits F]

/-- If `F(Zₙ) ≅ Zₙ(F K)`, then `b : F(Hₙ K) ⟶ Hₙ(F K)` is an isomorphism. -/
theorem isIso_bMap_of_isIso_cyclesCmp (K : ChainComplex C ℕ) (n : ℕ)
    [IsIso (cyclesCmp F K n)] : IsIso (bMap F K n) := by
  let K' := (F.mapHomologicalComplex _).obj K
  let g : K'.homology n ⟶ F.obj (K.homology n) :=
    (K'.homologyIsCokernel _ n rfl).desc (CokernelCofork.ofπ
      (inv (cyclesCmp F K n) ≫ F.map (K.homologyπ n)) (by
        rw [← map_toCycles_cyclesCmp F K, Category.assoc, IsIso.hom_inv_id_assoc,
          ← F.map_comp, K.toCycles_comp_homologyπ, F.map_zero]))
  have hg : K'.homologyπ n ≫ g = inv (cyclesCmp F K n) ≫ F.map (K.homologyπ n) :=
    (K'.homologyIsCokernel _ n rfl).fac _ WalkingParallelPair.one
  refine ⟨g, ?_, ?_⟩
  · rw [← cancel_epi (F.map (K.homologyπ n)), map_homologyπ_bMap_assoc]
    change cyclesCmp F K n ≫ K'.homologyπ n ≫ g = _
    rw [hg, IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi (K'.homologyπ n), reassoc_of% hg, map_homologyπ_bMap, Category.comp_id,
      IsIso.inv_hom_id_assoc]

/-- **The split-complex tensor lemma.** For a complex of projectives with projective homology
and any additive right exact `F` (no flatness), `F(Hₙ K) ⟶ Hₙ(F K)` is an isomorphism. -/
theorem isIso_bMap_of_projective (K : ChainComplex C ℕ) [∀ k, Projective (K.X k)]
    [∀ k, Projective (K.homology k)] (n : ℕ) : IsIso (bMap F K n) := by
  have := isIso_cyclesCmp_of_splitAt F K n (splitAt_next K n)
  exact isIso_bMap_of_isIso_cyclesCmp F K n

end Generic

/-! ### Projectivity of integral chains and of skeletal homology -/

section Projectivity

instance projective_Zu : Projective (Zu.{u}) :=
  ModuleCat.projective_of_categoryTheory_projective _

/-- Integral simplicial chains are projective in every degree. -/
instance projective_sSet_chainComplex_X (X : SSet.{u}) (k : ℕ) :
    Projective ((X.chainComplex Zu.{u}).X k) :=
  Projective.of_iso ((colimit.isColimit _).coconePointUniqueUpToIso
    (X.isColimitChainComplexXCofan Zu k))
    (inferInstanceAs (Projective (∐ fun _ : X _⦋k⦌ => Zu.{u})))

/-- Integral relative simplicial chains are projective in every degree. -/
instance projective_sSetPair_chainComplex_X (P : SSetPair.{u}) (k : ℕ) :
    Projective ((P.chainComplex Zu.{u}).X k) :=
  SSetPair.projective_chainComplex_X _ P k

lemma projective_of_isZero {A : Type*} [Category A] [Abelian A] {X : A} (h : IsZero X) :
    Projective X :=
  Projective.of_iso h.isoZero.symm inferInstance

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The integral homology of a skeletal pair is projective in every degree. -/
instance projective_skeletonPair_homology (n k : ℕ) :
    Projective ((TopPair.toSSetPair.obj (skeletonPair C n)).homology Zu.{u} k) := by
  by_cases hk : k = n
  · subst hk
    exact Projective.of_iso (cellularChainGroupIso C Zu.{u} k).symm inferInstance
  · exact projective_of_isZero (isZero_singularHomology_skeletonPair_of_ne C Zu hk)

/-- The integral homology of the disk pair is projective in every degree. -/
instance projective_diskBoundaryPair_homology (n k : ℕ) :
    Projective ((TopPair.toSSetPair.obj (diskBoundaryPair.{u} n)).homology Zu.{u} k) := by
  by_cases hk : k = n
  · subst hk
    exact Projective.of_iso (singularHomologyDiskBoundaryPairIso.{u} Zu.{u} k).symm inferInstance
  · exact projective_of_isZero (isZero_singularHomology_diskBoundaryPair_of_ne.{u} Zu hk)

end Projectivity

/-! ### The canonical map is an isomorphism on projective pairs -/

section Pairs

variable (R : Type u) [CommRing R]

/-- For a pair whose integral homology is projective, `b : R ⊗ Hₙ(P; ℤ) ⟶ Hₙ(P; R)` is an
isomorphism (no flatness). -/
theorem isIso_b_of_projective (P : SSetPair.{u}) [∀ k, Projective (P.homology Zu.{u} k)]
    (n : ℕ) : IsIso (b R P n) := by
  have : ∀ k, Projective ((P.chainComplex Zu.{u}).homology k) := fun k =>
    inferInstanceAs (Projective (P.homology Zu.{u} k))
  have := isIso_bMap_of_projective (tensR R) (P.chainComplex Zu.{u}) n
  rw [b]
  infer_instance

end Pairs

/-! ### The cellular base change -/

section Cellular

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (R : Type u) [CommRing R]

/-- The pair of singular simplicial sets of the skeletal pair `(Xⁿ, Xⁿ⁻¹)`. -/
noncomputable abbrev skelPair (n : ℕ) : SSetPair.{u} := TopPair.toSSetPair.obj (skeletonPair C n)

/-- The canonical coefficient map of the skeletal pair in degree `n`,
`R ⊗_ℤ Hₙ(Xⁿ, Xⁿ⁻¹; ℤ) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; R)`. -/
noncomputable def bCell (n : ℕ) :
    (tensR R).obj (cellularChainGroup C Zu.{u} n) ⟶ cellularChainGroup C (ModuleCat.of R R) n :=
  b R (skelPair C n) n

instance isIso_bCell (n : ℕ) : IsIso (bCell C R n) := by
  have : ∀ k, Projective ((skelPair C n).homology Zu.{u} k) := fun k =>
    projective_skeletonPair_homology C n k
  exact isIso_b_of_projective R (skelPair C n) n

/-- **The canonical maps commute with the cellular differentials** (the lifted-boundary
calculation: `b` commutes with the connecting map of `(Xⁿ⁺¹, Xⁿ)` and with the quotient to
`(Xⁿ, Xⁿ⁻¹)`). -/
theorem bCell_comm (n : ℕ) :
    (tensR R).map (cellularDifferential C Zu.{u} n) ≫ bCell C R n =
      bCell C R (n + 1) ≫ cellularDifferential C (ModuleCat.of R R) n := by
  have hπ := b_homologyπ R (skelPair C n) n
  have hδ := b_homologyδ R (skelPair C (n + 1)) (n + 1) n rfl
  calc (tensR R).map (cellularDifferential C Zu.{u} n) ≫ bCell C R n
      = (tensR R).map (skeletonPairδ C Zu.{u} n) ≫
          ((tensR R).map ((skelPair C n).homologyπ Zu n) ≫ b R (skelPair C n) n) := by
        rw [cellularDifferential, Functor.map_comp, Category.assoc]; rfl
    _ = ((tensR R).map ((skelPair C (n + 1)).homologyδ Zu (n + 1) n rfl) ≫
          bAbs R (skelPair C (n + 1)).left n) ≫
            (skelPair C n).homologyπ (ModuleCat.of R R) n := by
        erw [hπ]; exact (Category.assoc _ _ _).symm
    _ = bCell C R (n + 1) ≫ cellularDifferential C (ModuleCat.of R R) n := by
        rw [hδ]; exact Category.assoc _ _ _

variable {C} {X' : Type u} [TopologicalSpace X'] [T2Space X'] {D' : Set X'} {C' : Set X'}
  [RelCWComplex C' D']

end Cellular

/-! ### The integral unit -/

section Unit

variable (R : Type u) [CommRing R]

instance : (restrR R).Additive := inferInstance

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

end Unit

/-! ### Cell summands -/

section Summands

variable (R : Type u) [CommRing R]

/-- The automorphism of `R` comparing Tau Ceti's generators of `Hₙ(Dⁿ, Sⁿ⁻¹; ℤ)` and
`Hₙ(Dⁿ, Sⁿ⁻¹; R)` through `b`. It depends only on `R` and `n`. -/
noncomputable def diskUnit (n : ℕ) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  (eR R).inv ≫ (tensR R).map (singularHomologyDiskBoundaryPairIso Zu.{u} n).inv ≫
    b R (TopPair.toSSetPair.obj (diskBoundaryPair.{u} n)) n ≫
      (singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) n).hom

instance isIso_diskUnit (n : ℕ) : IsIso (diskUnit R n) := by
  have := isIso_b_of_projective R (TopPair.toSSetPair.obj (diskBoundaryPair.{u} n)) n
  rw [diskUnit]
  infer_instance

/-- The disk-level formula: for any map of pairs `g` out of the disk pair, `b` sends the
tensored integral disk class pushed forward by `g` to `diskUnit` of the coefficient-`R` disk class
pushed forward by `g`. -/
theorem b_diskClass (n : ℕ) {Q : TopPair.{u}} (g : diskBoundaryPair.{u} n ⟶ Q) :
    (tensR R).map ((singularHomologyDiskBoundaryPairIso.{u} Zu.{u} n).inv ≫
        TopPair.singularHomologyMap g Zu.{u} n) ≫ b R (TopPair.toSSetPair.obj Q) n =
      (eR R).hom ≫ diskUnit R n ≫
        (singularHomologyDiskBoundaryPairIso.{u} (ModuleCat.of R R) n).inv ≫
          TopPair.singularHomologyMap g (ModuleCat.of R R) n := by
  rw [Functor.map_comp, Category.assoc, b_naturality R (TopPair.toSSetPair.map g) n]
  simp only [diskUnit, Category.assoc, Iso.hom_inv_id_assoc]

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

end Summands

end StableAdams.ArithmeticFractureSquare.CellularBaseChange
