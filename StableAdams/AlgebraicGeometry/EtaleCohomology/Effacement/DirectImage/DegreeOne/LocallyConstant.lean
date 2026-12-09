/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Leray.R1AbelianSheaf
public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.Sheaves.ConstantSheaf.ClosedRestriction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.DirectImage.ClosedEmbedding
import StableAdams.Topology.Sheaves.Cohomology.RestrictionShortExact
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.SerreLocusRestriction
import StableAdams.Topology.Sheaves.ExtensionByZero.ClosedDirectImageCohomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local constancy of `R¹ π_*(j_! k)` on a common Serre locus

Let `A` be a finite-type `ℂ`-algebra, `J ⊆ A` an ideal, `i : Pt(A ⧸ J) ⟶ Pt(A)` the closed stratum and
`j_! k = ker(k ⟶ i_* k)` (`restrSeq`). Let `π : Pt(A) ⟶ ℂ^m` be continuous, and `D ⊆ ℂ^m` a set over which
both `π` and its restriction `i ≫ π` to the stratum are Serre fibrations (for a finite stratum, e.g. a covering
locus; for the curve family, the elementary-fibration locus).

* **`extRes_jShriek_bijective`**: for contractible opens `W ≤ N ⊆ D` with `W ≠ ∅`, restriction
  `H^{n+1}(π⁻¹N; j_! k) ⟶ H^{n+1}(π⁻¹W; j_! k)` is bijective in every degree. The restriction sequence
  `0 ⟶ j_! k ⟶ k ⟶ i_* k ⟶ 0` and the four lemma (`extRes_injective_of_shortExact`,
  `extRes_surjective_of_shortExact`) reduce it to the rows `k` (Serre for `π`,
  `extRes_kX_bijective_of_serre`) and `i_* k` (Serre for `i ≫ π` on the stratum,
  `extRes_push_bijective`).
* **`r1_jShriek_germ_zero_iff`**: over a contractible open `N ⊆ D`, the germ at any `w ∈ N` of the
  `R¹ π_*(j_! k)`-section of `c ∈ H¹(π⁻¹N; j_! k)` (`genClassToR`) vanishes iff `c = 0`;
* **`r1_jShriek_germ_surj`**: every germ of `R¹ π_*(j_! k)` at `w ∈ N` is the germ of such a class.

So the actual sheaf `R¹ π_*(j_! k)` is locally constant on the interior of `D`, with stalk `H¹(π⁻¹N; j_! k)` for
small contractible `N` (no vanishing of `R¹` is assumed).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (J : Ideal A)
  {m : ℕ} (π : TopCat.of (AffPt A) ⟶ TopCat.of (Fin m → ℂ)) {D : Set (Fin m → ℂ)}
  (hS : IsSerreFibration (⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩ : C(π ⁻¹' D, D)))
  (hSZ : IsSerreFibration (⟨D.restrictPreimage (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π),
    (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π).hom.continuous.restrictPreimage⟩ :
      C((comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π) ⁻¹' D, D)))

include hS hSZ in
/-- **Restriction of `j_! k`-cohomology between nested contractible preimages in a common Serre locus is
bijective**, in every positive degree. -/
theorem extRes_jShriek_bijective {W N : Opens (TopCat.of (Fin m → ℂ))} (hND : (N : Set (Fin m → ℂ)) ⊆ D)
    (hWN : W ≤ N) [ContractibleSpace (N : Set (Fin m → ℂ))] [ContractibleSpace (W : Set (Fin m → ℂ))]
    {w : Fin m → ℂ} (hw : w ∈ W) (n : ℕ) :
    Function.Bijective (extRes ((Opens.map π).monotone hWN) : Ext.{0} (freeOpen ((Opens.map π).obj N))
      (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) (n + 1) → _) := by
  have hi := isFiniteClosed_comapHom (Ideal.Quotient.mkₐ ℂ J)
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
  have hSE := restrSeq_shortExact (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k) hi
    (injective_comapHom_quot J)
  have hk : ∀ q, Function.Bijective (extRes ((Opens.map π).monotone hWN) :
      Ext.{0} (freeOpen ((Opens.map π).obj N)) (restrSeq (comapHom (Ideal.Quotient.mkₐ ℂ J))
        (AddCommGrpCat.of k)).X₂ q → _) :=
    fun q => extRes_kX_bijective_of_serre k π hS hND hWN hw q
  have hz : ∀ q, Function.Bijective (extRes ((Opens.map π).monotone hWN) :
      Ext.{0} (freeOpen ((Opens.map π).obj N)) (restrSeq (comapHom (Ideal.Quotient.mkₐ ℂ J))
        (AddCommGrpCat.of k)).X₃ q → _) :=
    fun q => extRes_push_bijective _ _ hi _ q
      (extRes_kX_bijective_of_serre k (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π) hSZ hND hWN hw q)
  exact ⟨extRes_injective_of_shortExact hSE _ n (hk (n + 1)).1 (hk n).2 (hz n).1,
    extRes_surjective_of_shortExact hSE _ n (hk (n + 1)).2 (hz (n + 1)).1 (hz n).2⟩

omit [Algebra.FiniteType ℂ A] in
/-- Restriction maps of a presheaf compose. -/
lemma presheaf_map_trans {Y : TopCat.{0}} (F : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{0}) {a b c : Opens Y} (h₁ : a ≤ b)
    (h₂ : b ≤ c) (r : F.obj (op c)) :
    F.map (homOfLE (h₁.trans h₂)).op r = F.map (homOfLE h₁).op (F.map (homOfLE h₂).op r) := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

/-- A ball around `w` inside an open set. -/
lemma exists_ball_le (O : Opens (TopCat.of (Fin m → ℂ))) {w : Fin m → ℂ} (hw : w ∈ O) :
    ∃ ε > 0, (⟨Metric.ball w ε, Metric.isOpen_ball⟩ : Opens (TopCat.of (Fin m → ℂ))) ≤ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 O.isOpen w hw
  exact ⟨ε, hε, hb⟩

include hS hSZ in
/-- **Germs of `R¹ π_*(j_! k)` detect classes over a contractible open of the Serre locus.** -/
theorem r1_jShriek_germ_zero_iff (N : Opens (TopCat.of (Fin m → ℂ))) (hND : (N : Set (Fin m → ℂ)) ⊆ D)
    [ContractibleSpace (N : Set (Fin m → ℂ))] (w : Fin m → ℂ) (hw : w ∈ N)
    (c : Ext.{0} (freeOpen ((Opens.map π).obj N))
      (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) 1) :
    (∃ (W : Opens (TopCat.of (Fin m → ℂ))) (h : W ≤ N), w ∈ W ∧
      (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))).obj.map
        (homOfLE h).op (genClassToR π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) N c) = 0) ↔ c = 0 := by
  constructor
  · rintro ⟨W, h, hwW, h0⟩
    rw [← genClassToR_natural] at h0
    obtain ⟨W', h', hwW', hc'⟩ := genClassToR_locally_injective π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) W _ h0 w hwW
    obtain ⟨ε, hε, hB⟩ := exists_ball_le W' hwW'
    have : ContractibleSpace (Metric.ball w ε) := (convex_ball w ε).contractibleSpace ⟨w, Metric.mem_ball_self hε⟩
    have hBN : (⟨Metric.ball w ε, Metric.isOpen_ball⟩ : Opens (TopCat.of (Fin m → ℂ))) ≤ N :=
      hB.trans (h'.trans h)
    have hb := extRes_jShriek_bijective k J π hS hSZ hND hBN (w := w) (Metric.mem_ball_self hε) 0
    apply hb.1
    have e : extRes ((Opens.map π).monotone hBN) c =
        extRes ((Opens.map π).monotone hB) (extRes ((Opens.map π).monotone h') (extRes ((Opens.map π).monotone h) c)) := by
      rw [extRes_comp, extRes_comp]
    rw [e, hc', extRes_zero, extRes_zero]
  · rintro rfl
    exact ⟨N, le_rfl, hw, by rw [map_zero, map_zero]⟩

include hS hSZ in
/-- **Every germ of `R¹ π_*(j_! k)` at `w ∈ N` is the germ of a class over `π⁻¹N`.** -/
theorem r1_jShriek_germ_surj (N : Opens (TopCat.of (Fin m → ℂ))) (hND : (N : Set (Fin m → ℂ)) ⊆ D)
    [ContractibleSpace (N : Set (Fin m → ℂ))] (w : Fin m → ℂ) (hw : w ∈ N) (W : Opens (TopCat.of (Fin m → ℂ)))
    (hwW : w ∈ W)
    (r : (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))).obj.obj (op W)) :
    ∃ (c : Ext.{0} (freeOpen ((Opens.map π).obj N))
        (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) 1)
      (B : Opens (TopCat.of (Fin m → ℂ))) (hBW : B ≤ W) (hBN : B ≤ N), w ∈ B ∧
        (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))).obj.map (homOfLE hBW).op r =
          (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))).obj.map (homOfLE hBN).op (genClassToR π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) N c) := by
  obtain ⟨W', hW'W, hwW', c', hc'⟩ := genClassToR_locally_surjective π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) W r w hwW
  obtain ⟨ε, hε, hB⟩ := exists_ball_le (W' ⊓ N) ⟨hwW', hw⟩
  have : ContractibleSpace (Metric.ball w ε) := (convex_ball w ε).contractibleSpace ⟨w, Metric.mem_ball_self hε⟩
  have hBW' : (⟨Metric.ball w ε, Metric.isOpen_ball⟩ : Opens (TopCat.of (Fin m → ℂ))) ≤ W' :=
    hB.trans inf_le_left
  have hBN : (⟨Metric.ball w ε, Metric.isOpen_ball⟩ : Opens (TopCat.of (Fin m → ℂ))) ≤ N := hB.trans inf_le_right
  obtain ⟨c, hc⟩ := (extRes_jShriek_bijective k J π hS hSZ hND hBN (w := w) (Metric.mem_ball_self hε) 0).2
    (extRes ((Opens.map π).monotone hBW') c')
  refine ⟨c, _, hBW'.trans hW'W, hBN, Metric.mem_ball_self hε, ?_⟩
  have e1 := genClassToR_natural π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) hBN c
  have e2 := genClassToR_natural π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) hBW' c'
  have e3 := presheaf_map_trans (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))).obj hBW' hW'W r
  refine e3.trans ?_
  refine (congrArg (fun t => (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))).obj.map (homOfLE hBW').op t) hc'.symm).trans ?_
  refine e2.symm.trans ?_
  refine (congrArg (fun t => genClassToR π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) _ t) hc.symm).trans ?_
  exact e1

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
