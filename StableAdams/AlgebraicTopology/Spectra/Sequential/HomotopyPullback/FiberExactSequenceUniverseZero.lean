module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.LongExactSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.QuotientStableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.Free.FromZeroMono
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.DisjointBasepoint.Adjunction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre long exact sequence of a level fibration of sequential spectra

For a level fibration `p : E ⟶ B` of sequential spectra and its actual strict fibre `i : F ⟶ E`
(`IsPullback i (toZero F) p (fromZero B)`), the sequence of original stable-group maps

  `π_q F --i_*--> π_q E --p_*--> π_q B --δ_q--> π_{q-1} F --i_*--> π_{q-1} E`

is exact (**`fib_exact₁`**, **`fib_exact₂`**, **`fib_exact₃`**). The connecting map **`fibDelta`** is the
`StablePushoutMayerVietoris` Mayer–Vietoris boundary of the cofibre square `F → E → E ⊔_F 0`, composed with the inverse of the
fibre-to-cofibre stable equivalence `E ⊔_F 0 ⟶ B` (`sequential_level_fibration_stable_fiber_quotient`).
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable {F E B : Spectrum.{0}} (p : E ⟶ B) (hp : IsLevelFibration p) (i : F ⟶ E)
  (hpb : IsPullback i (toZero F) p (fromZero B))

/-- The cofibre of the fibre inclusion. -/
abbrev fibCof : Spectrum.{0} := pushout i (toZero F)

/-- The cofibre-to-base map. -/
abbrev fibCofMap (hpb : IsPullback i (toZero F) p (fromZero B)) : fibCof i ⟶ B :=
  pushout.desc p (fromZero B) hpb.w

include hpb in
lemma fib_level_mono (n : ℕ) : Mono (toSSet.map (i.f n)) := by
  have : PreservesLimitsOfSize.{0, 0} toSSet.{0} := StableAdams.DisjointBasepointAdjunction.plusAdj.rightAdjoint_preservesLimits
  exact (hpb.map (level n ⋙ toSSet)).mono_fst_of_mono (StableAdams.DisjointBasepointAdjunction.fromZero_level_mono B n)

include hp in
theorem fibCofMap_stable : IsStableWeakEquivalence (fibCofMap p i hpb) :=
  StableAdams.FiberQuotientStableEquivalence.sequential_level_fibration_stable_fiber_quotient i (toZero F) p (fromZero B)
    (pushout.inl _ _) (pushout.inr _ _) _ isTerminalZero hp hpb (IsPushout.of_hasPushout _ _)
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)

lemma fibCof_isPushout : IsPushout (toZero F) i (pushout.inr i (toZero F)) (pushout.inl i (toZero F)) :=
  (IsPushout.of_hasPushout i (toZero F)).flip

include hp in
theorem fibCofMap_isIso (q : ℤ) : IsIso (stableHomotopyGroupMap (fibCofMap p i hpb) q) := by
  have h := fibCofMap_stable p hp i hpb
  rw [RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective] at h
  exact (ConcreteCategory.isIso_iff_bijective _).2 (h q)

/-- **The connecting map of the fibre sequence.** -/
def fibDelta (q : ℤ) : B.stableHomotopyGroup q ⟶ F.stableHomotopyGroup (q - 1) :=
  have := fib_level_mono p i hpb
  have := fibCofMap_isIso p hp i hpb q
  inv (stableHomotopyGroupMap (fibCofMap p i hpb) q) ≫ deltaP (fibCof_isPushout i) q

lemma zero_sub (q : ℤ) (x : (Spectrum.zero.{0}).stableHomotopyGroup q) : x = 0 :=
  @Subsingleton.elim _ (StableHomotopyFiniteProducts.subsingleton_stableHomotopyGroup_of_isZero isZero_zero q) _ _

lemma stableHomotopyGroupMap_inl_desc (q : ℤ) (e : E.stableHomotopyGroup q) :
    stableHomotopyGroupMap (fibCofMap p i hpb) q (stableHomotopyGroupMap (pushout.inl i (toZero F)) q e) = stableHomotopyGroupMap p q e := by
  rw [← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, pushout.inl_desc]

lemma psi_eq (q : ℤ) (e : E.stableHomotopyGroup q) (z : (Spectrum.zero.{0}).stableHomotopyGroup q) :
    psiSeq (pushout.inr i (toZero F)) (pushout.inl i (toZero F)) q (e, z) =
      stableHomotopyGroupMap (pushout.inl i (toZero F)) q e := by
  rw [zero_sub q z]
  simp [psiSeq]

include hp hpb in
/-- **Exactness at `π_q E`.** -/
theorem fib_exact₁ (q : ℤ) : Function.Exact (stableHomotopyGroupMap i q) (stableHomotopyGroupMap p q) := by
  have := fib_level_mono p i hpb
  have := fibCofMap_isIso p hp i hpb q
  have hE := (sequentialStablePushoutMayerVietoris (fibCof_isPushout i) q).1
  have hinj := ((ConcreteCategory.isIso_iff_bijective (stableHomotopyGroupMap (fibCofMap p i hpb) q)).1 inferInstance).1
  intro e
  constructor
  · intro he
    have hj : stableHomotopyGroupMap (pushout.inl i (toZero F)) q e = 0 :=
      hinj (by rw [stableHomotopyGroupMap_inl_desc p i hpb, he, map_zero])
    obtain ⟨x, hx⟩ := (hE (e, 0)).1 ((psi_eq i q e 0).trans hj)
    exact ⟨x, congrArg Prod.fst hx⟩
  · rintro ⟨x, rfl⟩
    rw [← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, hpb.w, stableHomotopyGroupMap_comp, ConcreteCategory.comp_apply,
      zero_sub q ((stableHomotopyGroupMap (toZero F) q) x), map_zero]

/-- **Exactness at `π_q B`.** -/
theorem fib_exact₂ (q : ℤ) : Function.Exact (stableHomotopyGroupMap p q) (fibDelta p hp i hpb q) := by
  have := fib_level_mono p i hpb
  have := fibCofMap_isIso p hp i hpb q
  have hE := (sequentialStablePushoutMayerVietoris (fibCof_isPushout i) q).2.1
  intro y
  have hy : y = stableHomotopyGroupMap (fibCofMap p i hpb) q (inv (stableHomotopyGroupMap (fibCofMap p i hpb) q) y) := by
    rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
  constructor
  · intro hd
    obtain ⟨⟨e, z⟩, hez⟩ := (hE _).1 hd
    refine ⟨e, ?_⟩
    rw [← stableHomotopyGroupMap_inl_desc p i hpb, ← psi_eq i q e z, hez]
    exact hy.symm
  · rintro ⟨e, rfl⟩
    change deltaP (fibCof_isPushout i) q (inv (stableHomotopyGroupMap (fibCofMap p i hpb) q) (stableHomotopyGroupMap p q e)) = 0
    rw [← stableHomotopyGroupMap_inl_desc p i hpb, ← ConcreteCategory.comp_apply (stableHomotopyGroupMap (fibCofMap p i hpb) q),
      IsIso.hom_inv_id, ConcreteCategory.id_apply]
    exact (hE _).2 ⟨(e, 0), psi_eq i q e 0⟩

/-- **Exactness at `π_{q-1} F`.** -/
theorem fib_exact₃ (q : ℤ) : Function.Exact (fibDelta p hp i hpb q) (stableHomotopyGroupMap i (q - 1)) := by
  have := fib_level_mono p i hpb
  have := fibCofMap_isIso p hp i hpb q
  have hE := (sequentialStablePushoutMayerVietoris (fibCof_isPushout i) q).2.2.1
  have hsurj := ((ConcreteCategory.isIso_iff_bijective (inv (stableHomotopyGroupMap (fibCofMap p i hpb) q))).1 inferInstance).2
  intro x
  have hphi : phiSeq i (toZero F) (q - 1) x = (stableHomotopyGroupMap i (q - 1) x, 0) := by
    ext
    · rfl
    · exact zero_sub _ _
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (hE x).1 (by rw [hphi, hx]; rfl)
    obtain ⟨y, rfl⟩ := hsurj w
    exact ⟨y, hw⟩
  · rintro ⟨y, rfl⟩
    have h0 := (hE (fibDelta p hp i hpb q y)).2 ⟨_, rfl⟩
    rw [hphi] at h0
    exact congrArg Prod.fst h0

end StableAdams.AlgebraicPermutativeCategories.RankLocal
