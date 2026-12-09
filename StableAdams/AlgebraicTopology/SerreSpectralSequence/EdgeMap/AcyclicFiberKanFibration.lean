module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The acyclic Serre edge without a CW-type assumption

Let `p : E ⟶ B` be a map whose singular map `Sing p` is a Kan fibration (for instance a Serre
fibration, `isKanFibration_toSSet_map`), with `B` path connected. Suppose that, over one point
`b₀`, the fibre has invertible degree-zero augmentation `H_0(p⁻¹ b₀; R) ⟶ R` and vanishing
positive singular homology. Then:

* path monodromy identifies every vertex fibre of `Sing p` with the one over `b₀`, preserving the
  augmentation (`isIso_εN_fibre_of_augmentation`) and the positive homology
  (`isZero_NH_fibre_of_acyclic`);
* hence the twisted chains `C_a(B; ℋ_b)` vanish for `b > 0`, so the Serre spectral sequence of
  `p` is concentrated on the bottom row from page two (`rowConcentrated_serre_of_acyclic`);
* the bottom-row edge then has full image and kernel `F_{n-1}H_n = 0`, so `p` induces a
  bijection on normalized singular homology (`bijective_serreProj_Hmap_of_acyclic`) and on
  Mathlib's singular homology in every degree, including degree zero
  (`isIso_singularHomology_of_acyclic_fiber`).

No CW-type hypothesis on `E`, `B` or any fibre is used: the Serre filtration, its pages and the
second-page identification exist for every Kan fibration.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSingularTransport

variable (R : Type u) [CommRing R]

/-- Concrete homology of a complex vanishes in a degree where the chains vanish. -/
lemma subsingleton_Hc_of_subsingleton_X {C : ChainComplex (ModuleCat.{u} R) ℕ} (a : ℕ)
    [Subsingleton (C.X a)] : Subsingleton (Hc C a) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Subsingleton.elim x y]

variable {X B : TopCat.{u}} (p : X ⟶ B)

/-- The normalized augmentation of `Sing F` is the Mathlib singular augmentation of `F`, up to
the normalization quasi-isomorphism; so one is invertible when the other is. -/
lemma isIso_εN_of_isIso_singularHomology₀ε (F : TopCat.{u})
    (h0 : IsIso (TopCat.singularHomology₀ε F (ModuleCat.of R R))) :
    IsIso (εN R (TopCat.toSSet.obj F)) := by
  have : IsIso ((TopCat.toSSet.obj F).homology₀ε (ModuleCat.of R R)) := h0
  unfold εN
  infer_instance

variable [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B]

/-- **Over a path-connected base, an invertible augmentation of one fibre propagates to every
vertex fibre of `Sing p`** (path monodromy commutes with the augmentations). -/
lemma isIso_εN_fibre_of_augmentation (b₀ : B)
    (h0 : IsIso (TopCat.singularHomology₀ε (fiberTop p b₀) (ModuleCat.of R R)))
    (y : (TopCat.toSSet.obj B) _⦋0⦌) :
    IsIso (εN R (fibre (TopCat.toSSet.map p) y : SSet.{u})) := by
  have := isIso_εN_of_isIso_singularHomology₀ε R (fiberTop p b₀) h0
  have : IsIso (εN R (TopCat.toSSet.obj (fiberTop p (TopCat.toSSetObj₀Equiv y)))) :=
    isIso_εN_of_iso R (monodromy R 0 p (PathConnectedSpace.somePath b₀ _))
      (monodromy_hom_εN R p _)
  exact isIso_εN_of_iso R (nHIso R 0 (fibreIso y _ rfl)) (nH_εN R _)

/-- **Over a path-connected base, positive acyclicity of one fibre propagates to every vertex
fibre of `Sing p`** (path monodromy is an isomorphism on fibre homology). -/
lemma isZero_NH_fibre_of_acyclic (b₀ : B)
    (hpos : ∀ n : ℕ, IsZero (mathlibH R (fiberTop p b₀) (n + 1)))
    (n : ℕ) (y : (TopCat.toSSet.obj B) _⦋0⦌) :
    IsZero (NH R (n + 1) (fibre (TopCat.toSSet.map p) y : SSet.{u})) :=
  (hpos n).of_iso ((nHIso R (n + 1) (fibreIso y _ rfl)).symm ≪≫
    (monodromy R (n + 1) p (PathConnectedSpace.somePath b₀ (TopCat.toSSetObj₀Equiv y))).symm ≪≫
      abutmentIso R (fiberTop p b₀) (n + 1))

omit [PathConnectedSpace B] in
/-- **Positively acyclic vertex fibres concentrate the Serre spectral sequence on the bottom
row from page two**: `E²_{a,b} ≅ H_a(B; ℋ_b)` and the twisted chains with coefficients
`ℋ_b = 0` (`b > 0`) vanish; the other off-row entries lie outside the first quadrant. -/
theorem rowConcentrated_serre_of_acyclic
    (hC : ∀ (n : ℕ) (y : (TopCat.toSSet.obj B) _⦋0⦌),
      IsZero (NH R (n + 1) (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    RowConcentrated (serreFiltration R p) := by
  intro a m ham e
  rcases lt_or_ge a 0 with h | h
  · exact serrePage_eq_zero R p (Or.inl h) e
  rcases lt_or_ge (m : ℤ) a with h' | h'
  · exact serrePage_eq_zero R p (Or.inr h') e
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
  obtain ⟨b, rfl⟩ : ∃ b, m = a + (b + 1) := ⟨m - a - 1, by omega⟩
  have : Subsingleton ((twistedChains R (b + 1) (TopCat.toSSet.map p)).X a) := by
    refine ⟨fun x y => DFinsupp.ext fun σ => ?_⟩
    have := ModuleCat.subsingleton_of_isZero (hC b (vertex0 σ.1))
    exact Subsingleton.elim _ _
  have := subsingleton_Hc_of_subsingleton_X R
    (C := twistedChains R (b + 1) (TopCat.toSSet.map p)) a
  exact (serreSecondPage R p a (b + 1)).injective (Subsingleton.elim _ _)

/-- **The projection is a bijection on normalized singular homology** when the fibre over `b₀`
has invertible augmentation and vanishing positive homology. -/
theorem bijective_serreProj_Hmap_of_acyclic (b₀ : B)
    (h0 : IsIso (TopCat.singularHomology₀ε (fiberTop p b₀) (ModuleCat.of R R)))
    (hpos : ∀ n : ℕ, IsZero (mathlibH R (fiberTop p b₀) (n + 1))) (n : ℕ) :
    Function.Bijective ((serreProj R p).Hmap n) := by
  have hrow := rowConcentrated_serre_of_acyclic R p (isZero_NH_fibre_of_acyclic R p b₀ hpos)
  obtain ⟨hbij, hrange, hker⟩ := serre_bottom_row_of_fibres R p
    (isIso_εN_fibre_of_augmentation R p b₀ h0) n
  have hperm : permPart _ (serreFiltration_firstQuadrant R p) n = ⊤ :=
    LinearMap.range_eq_top.2 (rowIncl_surjective_of_row _ hrow _ _)
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, hker]
    exact FH_eq_bot_of_row (serreFiltration_firstQuadrant R p) hrow n n le_rfl
  · rw [← LinearMap.range_eq_top, hrange, hperm, Submodule.map_top, LinearMap.range_eq_top]
    exact hbij.2

/-- **`p` induces a bijection on Mathlib singular homology in every degree** (simplicial form). -/
theorem bijective_homologyMap_of_acyclic (b₀ : B)
    (h0 : IsIso (TopCat.singularHomology₀ε (fiberTop p b₀) (ModuleCat.of R R)))
    (hpos : ∀ n : ℕ, IsZero (mathlibH R (fiberTop p b₀) (n + 1))) (n : ℕ) :
    Function.Bijective (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom := by
  have hM : (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom =
      (abutmentEquiv R B n).toLinearMap ∘ₗ (serreProj R p).Hmap n ∘ₗ
        (abutmentEquiv R X n).symm.toLinearMap := by
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [abutmentEquiv_serreProj, LinearEquiv.apply_symm_apply]
  rw [hM]
  exact (abutmentEquiv R B n).bijective.comp
    ((bijective_serreProj_Hmap_of_acyclic R p b₀ h0 hpos n).comp
      (abutmentEquiv R X n).symm.bijective)

end StableAdams.ArithmeticFractureSquare.SerreSS
