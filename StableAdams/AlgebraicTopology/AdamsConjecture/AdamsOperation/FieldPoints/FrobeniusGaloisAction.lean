module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidSectionGalois
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.CompletedZigzag
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Frobenius is the Étale Galois action of `E.ψ⁻¹`, at the level of Γ-spaces with rigid sections

Universe-`1` forms of the completed discrete Teichmüller arrow and completed ring-map actions:

* `teichRigSCU p E : rigSObjFCU p (F̄_q) ⟶ rigSObjFCU p ℂ` and `labRigSCU p φ`, through `compU p = C_p ⋙ ULift`;
* `teichRigSCU_adams`: `ι̂ ≫ ψ̂ = F̂r^q ≫ ι̂` (`teichDiag_adams`, via `structRigSHom_square`);
* `galIntRigS_eq_lab`: the integral Galois action is `labRigSCU p (ρ⁻¹)`.

**`frob_gal_rigS`**: `ι̂ ≫ ptsBaseChangeRigS ≫ galEtRigS (E.ψ⁻¹) = F̂r^q ≫ ι̂ ≫ ptsBaseChangeRigS`, an equation of morphisms of
Γ-spaces with rigid sections (`RigSObj.{1}`), base graded maps included. Through the completed Teichmüller arrow and the
Γ-level bridge, the completed Frobenius of `F̄_q` is the completed semilinear étale source action
(`Nerve.normRigSAct` of `srcGal (galSN ·) C_p`) of `ρ = E.ψ⁻¹`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- **The completed discrete Teichmüller arrow in universe `1`.** -/
def teichRigSCU : rigSObjFCU p (Fqbar q) ⟶ rigSObjFCU p ℂ :=
  structRigSHom ((teichST E).whiskerRightU (compU p)) hTT (eFCU p (Fqbar q)) (eFCU p ℂ) (constSymm_SN ZB)

/-- The completed action of a ring map, in universe `1`. -/
def labRigSCU {F F' : Type} [Field F] [Field F'] (φ : F →+* F') : rigSObjFCU p F ⟶ rigSObjFCU p F' :=
  structRigSHom ((ofNT (preNat φ)).whiskerRightU (compU p)) hTT (eFCU p F) (eFCU p F') (constSymm_SN ZB)

/-- **The completed Teichmüller–Frobenius square in universe `1`.** -/
theorem teichRigSCU_adams :
    teichRigSCU p E ≫ labRigSCU p E.ψ.toRingHom = labRigSCU p (frobenius (Fqbar q) q) ≫ teichRigSCU p E :=
  structRigSHom_square _ _ _ _ hTT _ _ _ _ _ fun J => by
    change (compU p).map _ ≫ (compU p).map _ = (compU p).map _ ≫ (compU p).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (compU p).map (teichDiag_adams E J)

/-- The integral Galois action is the completed action of the ring map `ρ⁻¹`. -/
theorem galIntRigS_eq_lab (ρ : Gal ℂ) : galIntRigS p ρ = labRigSCU p (ρ⁻¹).toRingHom := rfl

variable (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

/-- **Frobenius is the Étale Galois action of `E.ψ⁻¹`, as Γ-spaces with rigid sections.** -/
theorem frob_gal_rigS :
    teichRigSCU p E ≫ ptsBaseChangeRigS p e ≫ galEtRigS p (E.ψ⁻¹ : Gal ℂ) e =
      labRigSCU p (frobenius (Fqbar q) q) ≫ teichRigSCU p E ≫ ptsBaseChangeRigS p e := by
  rw [ptsBaseChangeRigS_gal, galIntRigS_eq_lab, inv_inv, ← Category.assoc, teichRigSCU_adams, Category.assoc]

end StableAdams.ArithmeticFractureSquare.PointNerve
