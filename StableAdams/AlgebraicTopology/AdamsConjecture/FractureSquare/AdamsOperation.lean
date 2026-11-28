module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticAdamsOperation
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.LadderMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticZigzag
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.EtaleRowGaloisAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.NormalizedStraighteningRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.EtaleRowGaloisEquivariance
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The paper's topological `κ̂` with its Adams operation, and the Adams operation on its fracture square

The paper's zigzag
`𝓑𝓝^{top} →η (𝓑𝓝^{top})^_p ←ι^{top} 𝓑𝓝(F̄_q)^_p →finToEt Ét_p 𝓝(𝒮) ←z Ét_p 𝓝(𝒟¹) →τ̃ Ét_p GL(𝒟)`
is packaged as an actual morphism of Γ-spaces with rigid sections by straightening its two backward legs in two
stages (the generic hat object `nObj` and the descended map `nKapHom`):

* `hatAn1 = nObj η ι^{top}`, `kapAn1 : hatAn1 ⟶ Ét_p 𝓝(𝒮)` (forward leg `finToEt`);
* **`hatAn = nObj kapAn1 z`**, **`kapAn : hatAn ⟶ Ét_p GL(𝒟)`** (forward leg `τ̃`): the paper's `κ̂` with topological
  source.

The Adams operation `ψ^q` is the analytic `ψ^q` on `𝓑𝓝^{top}` (`psiAnRigSU`, `psiAnU_unit`), the completed Frobenius on
`𝓑𝓝(F̄_q)^_p` (`iotaTopU_frob_psiAn`), and Galois action of `ρ = E.ψ⁻¹` on the three étale nodes:

* **`finToEt_gal`**: `Fr ≫ finToEt = finToEt ≫ Gal_𝒮(ρ)` (from `finToEt_frob` and `ptsToEt_gal`);
* **`psiHatAn1`**, `psiHatAn1_kapAn1`, **`psiHatAn`**, **`psiHatAn_kapAn`**: `ψ̂ ≫ κ̂ = κ̂ ≫ Gal_GL(ρ)`; the paper's
  topological `κ̂` is strictly `ψ^q`-equivariant (`rigZ_gal`, `rigTau_gal`);
* **`adams_top_afs`**: the induced Adams operation on the actual fracture square `afsObj κ̂` and its replacement.
  `η_R` is an equivalence intertwining `ψ` with `R ψ`, with Kan projections and BF-fibrant base.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.AlgebraicPermutativeCategories.EtGamma
  StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

/-- **The forward leg is Adams-equivariant**: `Fr ≫ finToEt = finToEt ≫ Gal_𝒮(E.ψ⁻¹)`. -/
theorem finToEt_gal :
    labRigSCU p (frobenius (Fqbar q) q) ≫ finToEt p E eP eS eE =
      finToEt p E eP eS eE ≫ galEtS p (E.ψ⁻¹ : Gal ℂ) eE := by
  rw [← finToEt_frob]
  show _ = (teichRigSCU p E ≫ ptsBaseChangeRigS p eP ≫ ptsToEt p eP eS eE) ≫ galEtS p (E.ψ⁻¹ : Gal ℂ) eE
  rw [Category.assoc, Category.assoc, ptsToEt_gal]

/-! ### Stage 1: straightening `ι^{top}` -/

/-- The first packaged object `nObj η ι^{top}`. -/
abbrev hatAn1 : RigSObj.{1} := nObj (unitAnU p) (iotaTopRigSCU p E)

/-- The first descended map `hatAn1 ⟶ Ét_p 𝓝(𝒮)`. -/
abbrev kapAn1 : hatAn1 p E ⟶ etS p eE :=
  nKapHom (unitAnU p) (iotaTopRigSCU p E) (finToEt p E eP eS eE) (fun n S => rowS_dsub_zero eE n S)

/-- **The Adams operation on the first packaged object.** -/
abbrev psiHatAn1 : hatAn1 p E ⟶ hatAn1 p E :=
  nObjMap (unitAnU p) (iotaTopRigSCU p E) (unitAnU p) (iotaTopRigSCU p E)
    (psiAnRigSU q (Fact.out : q.Prime).pos) (psiAnRigSCU p q (Fact.out : q.Prime).pos)
    (labRigSCU p (frobenius (Fqbar q) q)) (psiAnU_unit p q (Fact.out : q.Prime).pos) (iotaTopU_frob_psiAn p E)

theorem psiHatAn1_kapAn1 :
    psiHatAn1 p E ≫ kapAn1 p E eP eS eE = kapAn1 p E eP eS eE ≫ galEtS p (E.ψ⁻¹ : Gal ℂ) eE :=
  nObjMap_nKapHom _ _ _ _ _ _ _ _ _ (finToEt p E eP eS eE) (finToEt p E eP eS eE) _ (finToEt_gal p E eP eS eE).symm
    (fun n S => rowS_dsub_zero eE n S) (fun n S => rowS_dsub_zero eE n S)

/-! ### Stage 2: straightening `z` -/

/-- **The packaged straightened source of the paper's topological `κ`.** -/
abbrev hatAn : RigSObj.{1} :=
  nObj (kapAn1 p E eP eS eE) (rigZ (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))) e₁ eE)

/-- **The paper's topological `κ̂ : hatAn ⟶ Ét_p GL(𝒟)`.** -/
abbrev kapAn : hatAn p E eP eS eE e₁ ⟶ etGL p e₃ :=
  nKapHom (kapAn1 p E eP eS eE) (rigZ _ e₁ eE) (rigTau _ e₁ e₃) (fun _ S => glDiskRigidSections_dsub_zero e₃ rfl S)

/-- **The Adams operation on the packaged source.** -/
abbrev psiHatAn : hatAn p E eP eS eE e₁ ⟶ hatAn p E eP eS eE e₁ :=
  nObjMap (kapAn1 p E eP eS eE) (rigZ _ e₁ eE) (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
    (psiHatAn1 p E) (galEtS p (E.ψ⁻¹ : Gal ℂ) eE) (galEtEN p (E.ψ⁻¹ : Gal ℂ) e₁)
    (psiHatAn1_kapAn1 p E eP eS eE) (rigZ_gal p (E.ψ⁻¹ : Gal ℂ) e₁ eE).symm

set_option maxHeartbeats 4000000 in
/-- **The paper's topological `κ̂` is strictly Adams-equivariant**: `ψ̂ ≫ κ̂ = κ̂ ≫ Gal_GL(E.ψ⁻¹)`. -/
theorem psiHatAn_kapAn :
    psiHatAn p E eP eS eE e₁ ≫ kapAn p E eP eS eE e₁ e₃ =
      kapAn p E eP eS eE e₁ e₃ ≫ galEtGL p (E.ψ⁻¹ : Gal ℂ) e₃ :=
  nObjMap_nKapHom _ _ _ _ _ _ _ _ _ (rigTau _ e₁ e₃) (rigTau _ e₁ e₃) _ (rigTau_gal p (E.ψ⁻¹ : Gal ℂ) e₁ e₃)
    (fun _ S => glDiskRigidSections_dsub_zero e₃ rfl S) (fun _ S => glDiskRigidSections_dsub_zero e₃ rfl S)

/-! ### The Adams operation on the fracture square -/

/-- **The Adams operation on the paper's topological fracture square.** -/
abbrev psiAFSTop : StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj (kapAn p E eP eS eE e₁ e₃) ⟶
    StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj (kapAn p E eP eS eE e₁ e₃) :=
  StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.psiAFS (psiHatAn p E eP eS eE e₁) (galEtGL p (E.ψ⁻¹ : Gal ℂ) e₃)
    (psiHatAn_kapAn p E eP eS eE e₁ e₃)

/-- **The replaced topological fracture square with its Adams operation**: `η_R` is an equivalence intertwining the
Adams operation with its replacement, the projections are Kan fibrations and the base is BF-fibrant. -/
theorem adams_top_afs :
    RigSObj.IsEquiv (StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.ηR.app
        (StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj (kapAn p E eP eS eE e₁ e₃))) ∧
      psiAFSTop p E eP eS eE e₁ e₃ ≫ StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.ηR.app
          (StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj (kapAn p E eP eS eE e₁ e₃)) =
        StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.ηR.app (StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj (kapAn p E eP eS eE e₁ e₃)) ≫
          StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.RF.map (psiAFSTop p E eP eS eE e₁ e₃) ∧
      (∀ (n : ℕ) (I : Vec n) (S : RS n),
        HomotopicalAlgebra.fibrations SSet.{1} (StableAdams.ArithmeticFractureSquare.RigidReedy.projZero
          (StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.RF.obj
            (StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj (kapAn p E eP eS eE e₁ e₃))) n I S)) ∧
      StableAdams.SectionedFibrationClassification.BFGamma.BFFib (Limits.terminal.from (StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.RF.obj
        (StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj (kapAn p E eP eS eE e₁ e₃))).X.zeroGamma) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.adams_replaced_afs (psiHatAn p E eP eS eE e₁)
    (galEtGL p (E.ψ⁻¹ : Gal ℂ) e₃) (psiHatAn_kapAn p E eP eS eE e₁ e₃)
  exact ⟨h1, h2, h3, h4⟩

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
