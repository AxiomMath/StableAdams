module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.LongExactSequence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable gluing lemma for level-monomorphic pushouts

Ingredient of `stable-finite-face-tensor-invariance` (its first paragraph). Given actual pushout
squares of spectra `P = B ⊔_A C`, `P' = B' ⊔_{A'} C'` with levelwise monomorphic legs
`A → B`, `A' → B'`, and a strict map of the squares whose components `A → A'`, `B → B'`,
`C → C'` are stable weak equivalences, the induced map `P → P'` is a stable weak equivalence
(`stableGluing`).

Proof: the five lemma on the natural exact Mayer–Vietoris segments of
`sequential-stable-pushout-mayer-vietoris` (only ONE leg of each span needs to be levelwise mono,
which is weaker than the contract's both-legs hypothesis).
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision StableAdams.GammaSpaceHomotopyTheory.Spectrum

/-- **The stable gluing lemma.** -/
theorem stableGluing {A B C D A' B' C' D' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}}
    {fi : A ⟶ B} {fg : A ⟶ C} {fi' : C ⟶ D} {fg' : B ⟶ D}
    {fi₂ : A' ⟶ B'} {fg₂ : A' ⟶ C'} {fi₂' : C' ⟶ D'} {fg₂' : B' ⟶ D'}
    [∀ n, Mono (PtSSet.toSSet.map (fi.f n))] [∀ n, Mono (PtSSet.toSSet.map (fi₂.f n))]
    (hP : IsPushout fg fi fi' fg') (hP₂ : IsPushout fg₂ fi₂ fi₂' fg₂')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D')
    (hab : fi ≫ b = a ≫ fi₂) (hac : fg ≫ c = a ≫ fg₂) (hcd : fi' ≫ d = c ≫ fi₂')
    (hbd : fg' ≫ d = b ≫ fg₂')
    (ha : IsStableWeakEquivalence a) (hb : IsStableWeakEquivalence b)
    (hc : IsStableWeakEquivalence c) : IsStableWeakEquivalence d := by
  rw [RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective] at ha hb hc ⊢
  intro q
  obtain ⟨E1, E2, E3, -, N⟩ := sequentialStablePushoutMayerVietoris hP q
  obtain ⟨E1', E2', E3', -, -⟩ := sequentialStablePushoutMayerVietoris hP₂ q
  obtain ⟨Nφ, Nψ, Nδ⟩ := N hP₂ a b c d hab hac hcd hbd
  obtain ⟨-, -, -, -, N1⟩ := sequentialStablePushoutMayerVietoris hP (q - 1)
  obtain ⟨Nφ1, -, -⟩ := N1 hP₂ a b c d hab hac hcd hbd
  refine ⟨(injective_iff_map_eq_zero (stableHomotopyGroupMap d q).hom).2 fun z hz => ?_, fun z' => ?_⟩
  · -- injectivity
    have h1 : deltaP hP q z = 0 := (ha (q - 1)).1 (by
      rw [← Nδ, hz, map_zero, map_zero])
    obtain ⟨y, rfl⟩ := (E2 z).1 h1
    have h2 : psiSeq fi₂' fg₂' q (stableHomotopyGroupMap b q y.1, stableHomotopyGroupMap c q y.2) = 0 := by
      rw [Nψ]; exact hz
    obtain ⟨x', hx'⟩ := (E1' _).1 h2
    obtain ⟨x, rfl⟩ := (ha q).2 x'
    rw [Nφ] at hx'
    have e1 : (phiSeq fi fg q x).1 = y.1 := (hb q).1 (congrArg Prod.fst hx')
    have e2 : (phiSeq fi fg q x).2 = y.2 := (hc q).1 (congrArg Prod.snd hx')
    have hy : y = phiSeq fi fg q x := Prod.ext e1.symm e2.symm
    rw [hy]
    exact (E1 _).2 ⟨x, rfl⟩
  · -- surjectivity
    obtain ⟨a₀, ha₀⟩ := (ha (q - 1)).2 (deltaP hP₂ q z')
    have h1 : phiSeq fi₂ fg₂ (q - 1) (stableHomotopyGroupMap a (q - 1) a₀) = 0 := by
      rw [ha₀]; exact (E3' _).2 ⟨z', rfl⟩
    rw [Nφ1] at h1
    have e1 : (phiSeq fi fg (q - 1) a₀).1 = 0 :=
      (hb (q - 1)).1 ((congrArg Prod.fst h1).trans (map_zero _).symm)
    have e2 : (phiSeq fi fg (q - 1) a₀).2 = 0 :=
      (hc (q - 1)).1 ((congrArg Prod.snd h1).trans (map_zero _).symm)
    obtain ⟨z, hz⟩ := (E3 a₀).1 (Prod.ext e1 e2)
    have h2 : deltaP hP₂ q (z' - stableHomotopyGroupMap d q z) = 0 := by
      rw [map_sub, Nδ, hz, ha₀, sub_self]
    obtain ⟨y', hy'⟩ := (E2' _).1 h2
    obtain ⟨y₁, hy₁⟩ := (hb q).2 y'.1
    obtain ⟨y₂, hy₂⟩ := (hc q).2 y'.2
    refine ⟨z + psiSeq fi' fg' q (y₁, y₂), ?_⟩
    rw [map_add, ← Nψ]
    change stableHomotopyGroupMap d q z + psiSeq fi₂' fg₂' q (stableHomotopyGroupMap b q y₁, stableHomotopyGroupMap c q y₂) = z'
    rw [hy₁, hy₂, hy']
    abel

end StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
