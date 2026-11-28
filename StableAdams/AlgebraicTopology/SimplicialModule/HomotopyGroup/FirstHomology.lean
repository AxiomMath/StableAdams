module

public import StableAdams.Algebra.Homology.BarComplex.Homogeneous
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Completion.StableRange.Connectivity
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# First homology of a connected simplicial module

For a pointed simplicial set `X`, every alternating `1`-cycle of `R[X]` is homologous to one in the
augmentation ideal `V X` (`alt_imap_surjective_one`): `a - (a - ε(a)[x₀]) = ε(a)[s₀x₀]` bounds
`ε(a)[s₀s₀x₀]`. Combined with the `c = 0` stable range (`H₁(ker eps) = 0`), for a connected
simplicial module `G` over a field `R ≅ ℚ`:

**`rank_homology_one_le`**: `rank H₁(U G; R) ≤ rank H₁(N G)`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.HomogeneousBarChains
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Degree-one cycles of `R[X]` -/

section Free

variable (R : Type u) [CommRing R] (X : SSet.{u})

lemma pt_boundary (x₀ : X _⦋0⦌) :
    ((freeChains R X).d 2 1).hom (Finsupp.single (pt X x₀ (op ⦋2⦌)) (1 : R)) =
      Finsupp.single (pt X x₀ (op ⦋1⦌)) 1 := by
  rw [freeChains_d_single]
  have h : ∀ i : Fin 3, X.δ i (pt X x₀ (op ⦋2⦌)) = pt X x₀ (op ⦋1⦌) := fun i => pt_map X x₀ _
  simp only [h]
  rw [← Finset.sum_smul, Fin.sum_univ_three]
  norm_num
  rfl

/-- **Every alternating `1`-cycle of `R[X]` is homologous to one of `V X`.** -/
theorem alt_imap_surjective_one (x₀ : X _⦋0⦌) :
    Function.Surjective (HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (imap R X)) 1).hom := by
  intro y
  obtain ⟨a, ha, rfl⟩ := cls_surjective _ 1 y
  let b := (((alternatingFaceMapComplex (ModuleCat.{u} R)).map (rmap R X x₀)).f 1).hom a
  have hb := map_d_eq_zero 1 ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (rmap R X x₀)) a ha
  refine ⟨cls _ 1 b hb, ?_⟩
  rw [cls_naturality]
  let a' : X _⦋1⦌ →₀ R := a
  have key : ((freeChains R X).d 2 1).hom
      ((-Affine.aug R a') • Finsupp.single (pt X x₀ (op ⦋2⦌)) (1 : R)) =
      (-Affine.aug R a') • Finsupp.single (pt X x₀ (op ⦋1⦌)) (1 : R) := by
    have h1 := ((freeChains R X).d 2 1).hom.map_smul (-Affine.aug R a')
      (Finsupp.single (pt X x₀ (op ⦋2⦌)) (1 : R) : (freeChains R X).X 2)
    rw [pt_boundary] at h1
    exact h1
  refine (cls_eq_cls_iff _ 1 (i := 2) (by simp) _ _ _ _).2
    ⟨(-Affine.aug R a') • Finsupp.single (pt X x₀ (op ⦋2⦌)) (1 : R), key.trans ?_⟩
  change _ = (rlin R (pt X x₀ (op ⦋1⦌)) a' : X _⦋1⦌ →₀ R) - a'
  rw [rlin_apply_val, neg_smul]
  abel

end Free

/-! ### Connected simplicial modules -/

section Connected

variable {R : Type u} [Field R] (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
  (G : SimplicialObject (ModuleCat.{u} R))
include hR

/-- **`rank H₁(U G; R) ≤ rank H₁(N G)`** for a connected simplicial module over `R ≅ ℚ`. -/
theorem rank_homology_one_le (hG : Subsingleton ((moore G).homology 0)) :
    Module.rank R (((UM G).chainComplex (ModuleCat.of R R)).homology 1) ≤
      Module.rank R ((moore G).homology 1) := by
  -- the Hurewicz map is injective in degree one
  have hK := (algebra_map_connected_of_connected hR (c := 0) (G := G)
    (fun k hk => by obtain rfl : k = 0 := (by omega); exact hG)).2 1 le_rfl
  have hinj := eps_injective_of_succ G 0 hK
  -- alternating versus Moore homology of `V (U G)`
  have hI : IsIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R (UM G))) 1) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 1).1
      ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := V R (UM G))).quasiIso_hom.quasiIsoAt 1)
  let e2 := (asIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R (UM G))) 1)).toLinearEquiv
  let e1 := (HomologicalComplex.homologyMapIso (freeChainIso R (UM G)) 1).toLinearEquiv
  have hs := alt_imap_surjective_one R (UM G) (zeroV G)
  calc Module.rank R (((UM G).chainComplex (ModuleCat.of R R)).homology 1)
      = Module.rank R ((freeChains R (UM G)).homology 1) := e1.rank_eq.symm
    _ ≤ Module.rank R (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (V R (UM G))).homology 1) :=
        LinearMap.rank_le_of_surjective _ hs
    _ = Module.rank R ((moore (V R (UM G))).homology 1) := e2.rank_eq.symm
    _ ≤ Module.rank R ((moore G).homology 1) := LinearMap.rank_le_of_injective _ hinj

end Connected

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
