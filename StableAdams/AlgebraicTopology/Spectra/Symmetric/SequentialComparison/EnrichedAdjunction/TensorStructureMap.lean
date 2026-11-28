module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.SmashGenerators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.Forget
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelNaturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelStructureMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level isomorphism of `E ∧_𝕊 F₀K` and the sequential structure maps

`levIso_seqStructure`: under `(E ∧_𝕊 F₀K)_m ≅ E_m ∧ K` (`levIso`), the sequential structure map
`C^{∧1} ∧ (E ∧_𝕊 F₀K)_n → (E ∧_𝕊 F₀K)_{n+1}` (`seqStructure`: action of the first sphere
coordinate, then the ordered identification `1 + n = n + 1`) is `(c, e ∧ k) ↦ (c · e) ∧ k`.
From `levIso_structure'` (degree `p = 1`), in the form `levSeqIso_seqStructure` for the map of
symmetric sequences `levSeqIso`, through a lemma stated for arbitrary spectra
(`seqStructure_compat`), which keeps all definitional unfolding generic.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim ProjLevel

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

namespace VEnr

lemma seqStructure_eq (E : SymmetricSpectrum) (n : ℕ) :
    seqStructure E n = (ηd 𝕊 E.X (𝔪 1) (𝔪 n) ≫ (sm 𝕊 E.X).natTrans.app (𝔪 1 ⊗ 𝔪 n)) ≫
      E.X.functor.map (ordCast n) := rfl

lemma ls_abs {S A0 P0 Q P1 A1 B1 P2 A2 K : PointedSSet.{0}} (l0 : P0 ⟶ A0 ⊗ K)
    (a1 : S ⊗ P0 ⟶ Q) (a2 : Q ⟶ P1) (l1 : P1 ⟶ A1 ⊗ K) (b1 : S ⊗ A0 ⟶ B1) (b2 : B1 ⟶ A1)
    (h1 : a1 ≫ a2 ≫ l1 = S ◁ l0 ≫ (α_ S A0 K).inv ≫ (b1 ≫ b2) ▷ K)
    (s : P1 ⟶ P2) (s' : A1 ⟶ A2) (l2 : P2 ⟶ A2 ⊗ K) (h2 : s ≫ l2 = l1 ≫ s' ▷ K) :
    ((a1 ≫ a2) ≫ s) ≫ l2 = S ◁ l0 ≫ (α_ S A0 K).inv ≫ ((b1 ≫ b2) ≫ s') ▷ K := by
  rw [Category.assoc, Category.assoc, h2, reassoc_of% h1]
  simp only [comp_whiskerRight, Category.assoc]

/-- The structure-map compatibility, for arbitrary spectra and level maps. -/
lemma seqStructure_compat (n : ℕ) {P E : SymmetricSpectrum} {K : PointedSSet.{0}}
    (Lb : P.X ⟶ ptSmash K E.X)
    (h1 : ηd 𝕊 P.X (𝔪 1) (𝔪 n) ≫ (sm 𝕊 P.X).natTrans.app (𝔪 1 ⊗ 𝔪 n) ≫
        Lb.natTrans.app (𝔪 1 ⊗ 𝔪 n) =
      SymmetricSequence.sphere.functor.obj (𝔪 1) ◁ Lb.natTrans.app (𝔪 n) ≫
        (α_ (SymmetricSequence.sphere.functor.obj (𝔪 1)) (E.X.functor.obj (𝔪 n)) K).inv ≫
          ((ηd 𝕊 E.X (𝔪 1) (𝔪 n) ≫ (sm 𝕊 E.X).natTrans.app (𝔪 1 ⊗ 𝔪 n)) ▷ K)) :
    seqStructure P n ≫ Lb.natTrans.app (𝔪 (n + 1)) =
      Sph 1 ◁ Lb.natTrans.app (𝔪 n) ≫ (α_ (Sph 1) (E.X.functor.obj (𝔪 n)) K).inv ≫
        (seqStructure E n ▷ K) := by
  have h2 := Lb.natTrans.naturality (X := 𝔪 1 ⊗ 𝔪 n) (ordCast n)
  rw [seqStructure_eq, seqStructure_eq]
  exact ls_abs _ _ _ _ _ _ h1 _ _ _ h2

/-- **The level isomorphism intertwines the sequential structure maps.** -/
theorem levSeqIso_seqStructure (n : ℕ) (E : SymmetricSpectrum) (K : PointedSSet.{0}) :
    seqStructure ((TK.obj E).obj K) n ≫ (levSeqIso E K).hom.natTrans.app (𝔪 (n + 1)) =
      Sph 1 ◁ (levSeqIso E K).hom.natTrans.app (𝔪 n) ≫
        (α_ (Sph 1) (E.X.functor.obj (𝔪 n)) K).inv ≫ (seqStructure E n ▷ K) := by
  have h1 := levIso_structure' 1 n E K
  rw [← levSeqIso_app] at h1
  exact seqStructure_compat n (levSeqIso E K).hom h1

/-- **The level isomorphism intertwines the sequential structure maps** (`levIso` form). -/
theorem levIso_seqStructure (n : ℕ) (E : SymmetricSpectrum) (K : PointedSSet.{0}) :
    seqStructure ((TK.obj E).obj K) n ≫ (levIso (n + 1) E K).hom =
      Sph 1 ◁ (levIso n E K).hom ≫ (α_ (Sph 1) (E.X.functor.obj (𝔪 n)) K).inv ≫
        (seqStructure E n ▷ K) := by
  rw [← levSeqIso_app, ← levSeqIso_app]
  exact levSeqIso_seqStructure n E K

end VEnr

end StableAdams.SectionedFibrationClassification.SymSp
