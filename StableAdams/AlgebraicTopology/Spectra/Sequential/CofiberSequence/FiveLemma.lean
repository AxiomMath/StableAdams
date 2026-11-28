module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.LongExactSequence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre-direction five lemma for sequential stable Mayer–Vietoris sequences

**`stable_of_squareMap_fib`**: given a map `(a, b, c, d)` between two actual pushout squares of strict
sequential spectra (each with levelwise monomorphic `A → B`), if `b`, `c`, `d` are stable weak
equivalences then so is `a`. Diagram chase in the natural exact Mayer–Vietoris segments
around the connecting map `δ` (`sequentialStablePushoutMayerVietoris`).
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SeqFiveFib

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.Spectrum

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} {fi : A ⟶ B} {fg : A ⟶ C} {fi' : C ⟶ D} {fg' : B ⟶ D}
  [∀ n, Mono (PtSSet.toSSet.map (fi.f n))] (hP : IsPushout fg fi fi' fg')
  {A' B' C' D' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} {fi₂ : A' ⟶ B'} {fg₂ : A' ⟶ C'} {fi₂' : C' ⟶ D'}
  {fg₂' : B' ⟶ D'} [∀ n, Mono (PtSSet.toSSet.map (fi₂.f n))] (hP₂ : IsPushout fg₂ fi₂ fi₂' fg₂')
  (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D')
  (hab : fi ≫ b = a ≫ fi₂) (hac : fg ≫ c = a ≫ fg₂) (hcd : fi' ≫ d = c ≫ fi₂')
  (hbd : fg' ≫ d = b ≫ fg₂')

include hP hP₂ hab hac hcd hbd in
/-- `a` is bijective in degree `p - 1`. -/
theorem bij_pred (hb : IsStableWeakEquivalence b) (hc : IsStableWeakEquivalence c)
    (hd : IsStableWeakEquivalence d) (p : ℤ) : Function.Bijective (stableHomotopyGroupMap a (p - 1)) := by
  have bij : ∀ {X Y : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (f : X ⟶ Y), IsStableWeakEquivalence f → ∀ r,
      Function.Bijective (stableHomotopyGroupMap f r) := fun f hf r =>
    (ConcreteCategory.isIso_iff_bijective _).1 (hf r)
  obtain ⟨-, E2, E3, -, N⟩ := sequentialStablePushoutMayerVietoris hP p
  obtain ⟨-, E2', E3', -, -⟩ := sequentialStablePushoutMayerVietoris hP₂ p
  obtain ⟨E1m, -, -, -, Nm⟩ := sequentialStablePushoutMayerVietoris hP (p - 1)
  obtain ⟨E1m', -, -, -, -⟩ := sequentialStablePushoutMayerVietoris hP₂ (p - 1)
  obtain ⟨-, N2, N3⟩ := N hP₂ a b c d hab hac hcd hbd
  obtain ⟨N1m, N2m, -⟩ := Nm hP₂ a b c d hab hac hcd hbd
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 := N1m x
    rw [hx, map_zero] at h0
    have p1 : (phiSeq fi fg (p - 1) x).1 = 0 :=
      (bij b hb (p - 1)).1 ((congrArg Prod.fst h0).symm.trans
        (map_zero (ConcreteCategory.hom (stableHomotopyGroupMap b (p - 1)))).symm)
    have p2 : (phiSeq fi fg (p - 1) x).2 = 0 :=
      (bij c hc (p - 1)).1 ((congrArg Prod.snd h0).symm.trans
        (map_zero (ConcreteCategory.hom (stableHomotopyGroupMap c (p - 1)))).symm)
    obtain ⟨y, rfl⟩ := (E3 x).1 (Prod.ext p1 p2)
    have h1 : deltaP hP₂ p (stableHomotopyGroupMap d p y) = 0 := by rw [N3]; exact hx
    obtain ⟨y', hy'⟩ := (E2' _).1 h1
    obtain ⟨z1, hz1⟩ := (bij b hb p).2 y'.1
    obtain ⟨z2, hz2⟩ := (bij c hc p).2 y'.2
    have hy'' : y' = (stableHomotopyGroupMap b p z1, stableHomotopyGroupMap c p z2) := Prod.ext hz1.symm hz2.symm
    have n2 := N2 (z1, z2)
    dsimp only at n2
    rw [hy'', n2] at hy'
    have hy : y = psiSeq fi' fg' p (z1, z2) := ((bij d hd p).1 hy').symm
    rw [hy]
    exact (E2 _).2 ⟨(z1, z2), rfl⟩
  · intro x'
    obtain ⟨w1, hw1⟩ := (bij b hb (p - 1)).2 (phiSeq fi₂ fg₂ (p - 1) x').1
    obtain ⟨w2, hw2⟩ := (bij c hc (p - 1)).2 (phiSeq fi₂ fg₂ (p - 1) x').2
    have hw : phiSeq fi₂ fg₂ (p - 1) x' = (stableHomotopyGroupMap b (p - 1) w1, stableHomotopyGroupMap c (p - 1) w2) :=
      Prod.ext hw1.symm hw2.symm
    have h0 : psiSeq fi₂' fg₂' (p - 1) (phiSeq fi₂ fg₂ (p - 1) x') = 0 := (E1m' _).2 ⟨x', rfl⟩
    have n2 := N2m (w1, w2)
    dsimp only at n2
    rw [hw, n2] at h0
    have hpsi : psiSeq fi' fg' (p - 1) (w1, w2) = 0 :=
      (bij d hd (p - 1)).1 (h0.trans (map_zero (ConcreteCategory.hom (stableHomotopyGroupMap d (p - 1)))).symm)
    obtain ⟨x0, hx0⟩ := (E1m _).1 hpsi
    have h2 : phiSeq fi₂ fg₂ (p - 1) (x' - stableHomotopyGroupMap a (p - 1) x0) = 0 := by
      rw [map_sub, N1m, hx0, hw, sub_self]
    obtain ⟨y', hy'⟩ := (E3' _).1 h2
    obtain ⟨y, rfl⟩ := (bij d hd p).2 y'
    rw [N3] at hy'
    refine ⟨x0 + deltaP hP p y, ?_⟩
    rw [map_add, hy']
    abel

include hP hP₂ hab hac hcd hbd in
/-- **Fibre-direction five lemma**: a map of stable Mayer–Vietoris pushout squares which is stable
on `B`, `C`, `D` is stable on `A`. -/
theorem stable_of_squareMap_fib (hb : IsStableWeakEquivalence b) (hc : IsStableWeakEquivalence c)
    (hd : IsStableWeakEquivalence d) : IsStableWeakEquivalence a := by
  intro q
  rw [ConcreteCategory.isIso_iff_bijective]
  have h := bij_pred hP hP₂ a b c d hab hac hcd hbd hb hc hd (q + 1)
  rwa [add_sub_cancel_right] at h

end StableAdams.ConnectiveComplexKTheory.SymStab.SeqFiveFib
