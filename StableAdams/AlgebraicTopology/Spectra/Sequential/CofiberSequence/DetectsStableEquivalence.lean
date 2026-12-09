module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.FiveLemma
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.StablyTrivial

@[expose] public section

/-!
# The right smash `E ∧ K` of a sequential spectrum with a based simplicial set

`smashR E K`, `(E ∧ K)ₙ = Eₙ ∧ K` for a based simplicial set `K` (the based version of `tensor`,
structure maps `Σ ∧ (Eₙ ∧ K) → (Σ ∧ Eₙ) ∧ K → Eₙ₊₁ ∧ K`, with no twist), functorial in `K`
(`smashRMapRight`).
-/

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SeqCofReflect

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.Spectrum

section SmashR

open PtSSet

/-- The structure map `Σ ∧ (Eₙ ∧ K) → (Σ ∧ Eₙ) ∧ K → Eₙ₊₁ ∧ K`. -/
def smashRσ (E : Spectrum.{0}) (K : PtSSet.{0}) (n : ℕ) :
    smash ptCircle (smash (E.E n) K) ⟶ smash (E.E (n + 1)) K :=
  PtSSet.assocInv _ _ _ ≫ smashMap (E.σ n) (𝟙 _)

/-- **The right smash `E ∧ K`**, `(E ∧ K)ₙ = Eₙ ∧ K`. -/
def smashR (E : Spectrum.{0}) (K : PtSSet.{0}) : Spectrum.{0} where
  E n := smash (E.E n) K
  σ := smashRσ E K

lemma smashR_σ_apply (E : Spectrum.{0}) (K : PtSSet.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (c : ptCircle.obj k) (a : (E.E n).obj k) (y : K.obj k) :
    (((smashR E K).σ n).app k).toFun (PointedSmash.mk c (PointedSmash.mk a y)) =
      PointedSmash.mk (((E.σ n).app k).toFun (PointedSmash.mk c a)) y := rfl

/-- Functoriality of `E ∧ K` in the based simplicial set. -/
def smashRMapRight (E : Spectrum.{0}) {K K' : PtSSet.{0}} (g : K ⟶ K') : smashR E K ⟶ smashR E K' :=
  ⟨fun _ => smashMap (𝟙 _) g, fun _ =>
    NatTrans.ext <| funext fun _ => PointedSmash.hom_ext_right fun _ _ _ => rfl⟩

end SmashR

end StableAdams.ConnectiveComplexKTheory.SymStab.SeqCofReflect
