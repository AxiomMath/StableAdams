module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.LadderFunctoriality
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.NormalizedStraighteningRows
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The straightened source of `kapAn` is weakly equivalent to the analytic source

For a cospan `A →f₀ B ←g₀ D` of Γ-spaces with rigid sections:

* `stS f₀ : A ⟶ nObj f₀ 𝟙` (`nSrcHom` with `z = 𝟙`, `t₁ = f₀`) and
  `stM f₀ g₀ : nObj f₀ g₀ ⟶ nObj f₀ 𝟙` (`nObjMap` along `(𝟙, 𝟙, g₀)`) form a span
  `A → nObj f₀ 𝟙 ← nObj f₀ g₀`;
* `isEquiv_stS`: `stS f₀` is an equivalence when the zero-grade sections of `A` and `B` are
  degreewise subsingleton; `isEquiv_stM`: `stM f₀ g₀` is an equivalence when `g₀` is
  (`isEquiv_nSrcHom`, `isEquiv_nObjMap`; `f₀` is *not* assumed weak).

Applied to the two stages of `AdamsTop.kapAn`:

* `dsub_anU`, `dsub_anCU`, `dsub_hatAn1`: the zero-grade sections of `rigSObjAnU`, `rigSObjAnCU p`
  and `hatAn1` are degreewise subsingleton;
* **`isEquiv_src1`**, `isEquiv_mid1`, **`isEquiv_src2`**, `isEquiv_mid2`: the four legs of the span
  `rigSObjAnU → nObj unitAnU 𝟙 ← hatAn1 → nObj kapAn1 𝟙 ← hatAn` are equivalences (the completed
  `ι^{top}` is an equivalence for `p ≠ q`, and `z` under `hz`);
* **`kapAn_src_weaklyEquivalent`**: hence `rigSObjAnU` and `hatAn` are weakly equivalent.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Stage

variable {A B D G : RigSObj.{1}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (f₁ : D ⟶ G)

/-- The source comparison `A ⟶ nObj f₀ 𝟙`. -/
abbrev stS : A ⟶ nObj f₀ (𝟙 B) :=
  nSrcHom f₀ (𝟙 B) (𝟙 A) f₀ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The ladder comparison `nObj f₀ g₀ ⟶ nObj f₀ 𝟙` along `(𝟙, 𝟙, g₀)`. -/
abbrev stM : nObj f₀ g₀ ⟶ nObj f₀ (𝟙 B) :=
  nObjMap f₀ g₀ f₀ (𝟙 B) (𝟙 A) (𝟙 B) g₀ ((Category.id_comp _).trans (Category.comp_id _).symm) rfl

theorem isEquiv_stS (hA : ∀ (n : ℕ) (S : RS n), DSub ((A.X.sec n (zv (FinPt.of n))).obj S))
    (hB : ∀ (n : ℕ) (S : RS n), DSub ((B.X.sec n (zv (FinPt.of n))).obj S)) : RigSObj.IsEquiv (stS f₀) :=
  isEquiv_nSrcHom f₀ (𝟙 B) (𝟙 A) f₀ _ (isEquiv_id _) (isEquiv_id _) hA hB

theorem isEquiv_stM (hg : RigSObj.IsEquiv g₀) : RigSObj.IsEquiv (stM f₀ g₀) :=
  isEquiv_nObjMap f₀ g₀ f₀ (𝟙 B) (𝟙 A) (𝟙 B) g₀ _ rfl (isEquiv_id _) hg (isEquiv_id _)

variable (hD : ∀ (n : ℕ) (S : RS n), DSub ((D.X.sec n (zv (FinPt.of n))).obj S))
  (hG : ∀ (n : ℕ) (S : RS n), DSub ((G.X.sec n (zv (FinPt.of n))).obj S))

variable (hB : ∀ (n : ℕ) (S : RS n), DSub ((B.X.sec n (zv (FinPt.of n))).obj S))

end Stage

section Paper

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (hpq : p ≠ q)
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

/-! #### Zero-grade contractibility of the concrete stages (actual collapse at the zero grade) -/

theorem dsub_anU (n : ℕ) (S : RS n) : DSub ((rigSObjAnU.X.sec n (zv (FinPt.of n))).obj S) := dsub_collapse rfl _

theorem dsub_anCU (n : ℕ) (S : RS n) : DSub (((rigSObjAnCU p).X.sec n (zv (FinPt.of n))).obj S) :=
  dsub_collapse rfl _

theorem dsub_hatAn1 (n : ℕ) (S : RS n) :
    DSub (((StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.hatAn1 p E).X.sec n (zv (FinPt.of n))).obj S) := dsub_collapse rfl _

/-! #### The source span -/

/-- Stage 1, source side: `𝓑𝓝^{top} ⟶ nObj η 𝟙`. -/
abbrev src1 := stS (unitAnU p)

/-- Stage 1, ladder side: `hatAn1 = nObj η ι^{top} ⟶ nObj η 𝟙`. -/
abbrev mid1 := stM (unitAnU p) (iotaTopRigSCU p E)

/-- Stage 2, source side: `hatAn1 ⟶ nObj kapAn1 𝟙`. -/
abbrev src2 := stS (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn1 p E eP eS eE)

/-- Stage 2, ladder side: `hatAn = nObj kapAn1 z ⟶ nObj kapAn1 𝟙`. -/
abbrev mid2 := stM (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn1 p E eP eS eE)
  (rigZ (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))) e₁ eE)

theorem isEquiv_src1 : RigSObj.IsEquiv (src1 p) := isEquiv_stS _ dsub_anU (dsub_anCU p)

include hpq in
theorem isEquiv_mid1 : RigSObj.IsEquiv (mid1 p E) := isEquiv_stM _ _ (isEquiv_iotaTopRigSCU p E hpq)

theorem isEquiv_src2 : RigSObj.IsEquiv (src2 p E eP eS eE) :=
  isEquiv_stS _ (dsub_hatAn1 p E) (fun n S => rowS_dsub_zero eE n S)

include hz in
theorem isEquiv_mid2 : RigSObj.IsEquiv (mid2 p E eP eS eE e₁) := isEquiv_stM _ _ (isEquiv_rigZ hz e₁ eE)

include hpq hz in
/-- **The packaged straightened source is weakly equivalent to the original analytic source**, through the actual
span `𝓑𝓝^{top} → nObj η 𝟙 ← hatAn1 → nObj kapAn1 𝟙 ← hatAn` of equivalences. -/
theorem kapAn_src_weaklyEquivalent :
    RigSObj.WeaklyEquivalent rigSObjAnU (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.hatAn p E eP eS eE e₁) :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨_, isEquiv_src1 p⟩)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨_, isEquiv_mid1 p E hpq⟩))
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨_, isEquiv_src2 p E eP eS eE⟩)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨_, isEquiv_mid2 p E hz eP eS eE e₁⟩))))

end Paper

end StableAdams.ArithmeticFractureSquare.Coherent
