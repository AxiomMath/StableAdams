module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.SphereLevel
public import StableAdams.Topology.Sphere.CubeQuotient.NorthPole
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Connectivity
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized levels of the symmetric sphere spectrum are Euclidean spheres; `π_q 𝕊 = 0` for `q < 0`

* `cubePow n`: `I^{n+1} → C_t^{∧(n+1)}`, `x ↦ [circleMk ∘ x]` (the native smash power of the native circle
  `C_t = I/∂I`); it is constant on the cube boundary and descends to `cubeLift n` on `I^{n+1}/∂I^{n+1}`,
  which is a bijection (`cubeLift_injective`, `cubeLift_surjective`).
* **`powSphereHomeo n : S^{n+1} ≃ₜ C_t^{∧(n+1)}`**: the Euclidean unit sphere is homeomorphic to the native
  smash power. The map is the cube-quotient homeomorphism `euclidean_cube_quotient` followed by
  `cubeLift`; it is a continuous bijection from a compact Hausdorff space to a weak Hausdorff space, hence
  closed.
* **`sphereLevelHomeo' m : |S^m| ≃ₜ S^m`** for `m = n + 1`: the realized level `|(S¹)^{∧m}|` of the
  symmetric sphere spectrum is the Euclidean sphere (supplied `portSphereLevelHomeo` and the above).
* **`sphereLevel_subsingleton`**: `π_d(|(S¹)^{∧m}|, x) = 0` for every `d < m` and every basepoint `x`.
* **`sphere_piSeq_neg`**: the sequential stable homotopy groups of the sphere symmetric spectrum
  `𝟙_ SymmetricSpectrum` vanish in every negative degree.
-/

open CategoryTheory MonoidalCategory Limits Topology

noncomputable section

namespace StableAdams.SegalSphereSpectrum.SphereCells

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.TopSp StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.ArithmeticFractureSquare.CompactTest
open scoped unitInterval

variable (n : ℕ)

instance instGenCube : IsGeneratedBy tests.{0} (Fin (n + 1) → I) := isGeneratedBy_of_locallyCompact _

/-- Cube coordinates into the native smash power of the native circle. -/
def cubePow (x : Fin (n + 1) → I) : PowT PtCGWH.circle.{0} (Fin (n + 1)) :=
  Quot.mk _ ((pe PtCGWH.circle.{0} (Fin (n + 1))).symm (fun i => circleMk.{0} (ULift.up (x i)), ⟨true⟩))

theorem continuous_cubePow : Continuous (cubePow n) :=
  continuous_quot_mk.comp (continuous_pe_symm (X := PtCGWH.circle.{0}) (ι := Fin (n + 1))
    ((continuous_pi fun i => circleMk.continuous.comp (continuous_uliftUp.comp (continuous_apply i))).prodMk
      continuous_const))

theorem circleMk_eq_pt_iff (t : I) : circleMk.{0} (ULift.up t) = PtCGWH.circle.pt ↔ t = 0 ∨ t = 1 := by
  rw [← circleMk_zero, circleMk_eq_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl (congrArg ULift.down h)
    · exact h
  · intro h
    exact Or.inr ⟨h, Or.inl rfl⟩

theorem pe_cubePow (x : Fin (n + 1) → I) :
    pe PtCGWH.circle.{0} (Fin (n + 1)) ((pe PtCGWH.circle.{0} (Fin (n + 1))).symm
      (fun i => circleMk.{0} (ULift.up (x i)), ⟨true⟩)) = (fun i => circleMk.{0} (ULift.up (x i)), ⟨true⟩) :=
  Equiv.apply_symm_apply _ _

theorem mem_powW_iff (x : Fin (n + 1) → I) :
    (pe PtCGWH.circle.{0} (Fin (n + 1))).symm (fun i => circleMk.{0} (ULift.up (x i)), ⟨true⟩) ∈
      powW PtCGWH.circle.{0} (Fin (n + 1)) ↔ x ∈ Cube.boundary (Fin (n + 1)) := by
  simp only [powW, Set.mem_ofPred_eq, pe_cubePow]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact absurd h (by simp)
    · exact ⟨i, (circleMk_eq_pt_iff _).1 hi⟩
  · rintro ⟨i, hi⟩
    exact Or.inr ⟨i, (circleMk_eq_pt_iff _).2 hi⟩

/-- The induced map on the cube quotient `I^{n+1}/∂I^{n+1}`. -/
def cubeLift : StableAdams.AlgebraicPermutativeCategories.CubeQuot (n + 1) → PowT PtCGWH.circle.{0} (Fin (n + 1)) :=
  Quotient.lift (cubePow n) fun x y h => by
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · exact Quot.sound ⟨(mem_powW_iff n x).2 hx, (mem_powW_iff n y).2 hy⟩

theorem continuous_cubeLift : Continuous (cubeLift n) := (continuous_cubePow n).quotient_lift _

theorem cubeLift_injective : Function.Injective (cubeLift n) := by
  intro a b hab
  induction a using Quotient.inductionOn with | h x => ?_
  induction b using Quotient.inductionOn with | h y => ?_
  change cubePow n x = cubePow n y at hab
  apply Quotient.sound
  rcases collapse_mk_eq_iff.1 hab with h | ⟨hx, hy⟩
  · have h' := congrArg (fun p => (pe PtCGWH.circle.{0} (Fin (n + 1)) p).1) h
    simp only [pe_cubePow] at h'
    by_cases hb : ∃ i, (x i = 0 ∨ x i = 1) ∧ (y i = 0 ∨ y i = 1)
    · obtain ⟨i, hxi, hyi⟩ := hb
      exact Or.inr ⟨⟨i, hxi⟩, ⟨i, hyi⟩⟩
    · left
      funext i
      rcases circleMk_eq_iff.1 (congrFun h' i) with e | ⟨hxi, hyi⟩
      · exact congrArg ULift.down e
      · exact absurd ⟨i, hxi, hyi⟩ hb
  · exact Or.inr ⟨(mem_powW_iff n x).1 hx, (mem_powW_iff n y).1 hy⟩

theorem cubeLift_surjective : Function.Surjective (cubeLift n) := by
  intro z
  induction z using Quot.ind with | mk p => ?_
  by_cases hp : p ∈ powW PtCGWH.circle.{0} (Fin (n + 1))
  · refine ⟨Quotient.mk _ (fun _ => 0), Quot.sound ⟨(mem_powW_iff n _).2 ⟨0, Or.inl rfl⟩, hp⟩⟩
  · simp only [powW, Set.mem_ofPred_eq, not_or, not_exists] at hp
    obtain ⟨hf, hc⟩ := hp
    have hs : ∀ i, ∃ s : IU.{0}, circleMk.{0} s = (pe PtCGWH.circle.{0} (Fin (n + 1)) p).1 i :=
      fun i => Quot.exists_rep _
    choose s hs using hs
    refine ⟨Quotient.mk _ (fun i => (s i).down), ?_⟩
    change Quot.mk _ _ = Quot.mk _ p
    congr 1
    apply (pe PtCGWH.circle.{0} (Fin (n + 1))).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext (funext fun i => hs i) ?_
    exact ULift.ext (by simpa using hf)

/-- The cube-quotient homeomorphism `I^{n+1}/∂I^{n+1} ≃ₜ S^{n+1}` (supplied, `euclidean_cube_quotient`). -/
def cubeSph : StableAdams.AlgebraicPermutativeCategories.CubeQuot (n + 1) ≃ₜ StableAdams.AlgebraicPermutativeCategories.Sph (n + 1) :=
  (StableAdams.AlgebraicPermutativeCategories.euclidean_cube_quotient n).choose

/-- The comparison `S^{n+1} → C_t^{∧(n+1)}` as an equivalence. -/
def sphPowEquiv : StableAdams.AlgebraicPermutativeCategories.Sph (n + 1) ≃ PowT PtCGWH.circle.{0} (Fin (n + 1)) :=
  (cubeSph n).symm.toEquiv.trans (Equiv.ofBijective _ ⟨cubeLift_injective n, cubeLift_surjective n⟩)

theorem continuous_sphPowEquiv : Continuous (sphPowEquiv n) :=
  (continuous_cubeLift n).comp (cubeSph n).symm.continuous

theorem isClosedMap_sphPowEquiv : IsClosedMap (sphPowEquiv n) := fun _ hA =>
  (isWeakHausdorff_collapse (isWeakHausdorff_powP PtCGWH.circle.{0} (Fin (n + 1)))
    (isClosed_powW PtCGWH.circle.{0} (Fin (n + 1)))).isClosed_image
    ⟨sphPowEquiv n, continuous_sphPowEquiv n⟩ hA

/-- **The Euclidean unit sphere is the native smash power of the native circle**: `S^{n+1} ≃ₜ C_t^{∧(n+1)}`. -/
def powSphereHomeo : StableAdams.AlgebraicPermutativeCategories.Sph (n + 1) ≃ₜ PowT PtCGWH.circle.{0} (Fin (n + 1)) :=
  (sphPowEquiv n).toHomeomorphOfContinuousClosed (continuous_sphPowEquiv n) (isClosedMap_sphPowEquiv n)

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- **The realized level `|(S¹)^{∧(n+1)}|` of the symmetric sphere spectrum is the Euclidean sphere `S^{n+1}`.** -/
def sphereLevelHomeo' :
    SSet.toTop.obj (PointedSSet.circle.smashPow (Fin (n + 1))).right ≃ₜ StableAdams.AlgebraicPermutativeCategories.Sph (n + 1) :=
  (StableAdams.SectionedFibrationClassification.RealizedSmashPower.portSphereLevelHomeo (n + 1)).trans (powSphereHomeo n).symm

/-- **Connectivity of the realized sphere levels**: `π_d(|(S¹)^{∧m}|, x) = 0` for `d < m`, at every basepoint. -/
theorem sphereLevel_subsingleton (m d : ℕ) (hd : d < m)
    (x : SSet.toTop.obj (PointedSSet.circle.smashPow (Fin m)).right) :
    Subsingleton (HomotopyGroup (Fin d) (SSet.toTop.obj (PointedSSet.circle.smashPow (Fin m)).right) x) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have := TauCeti.subsingleton_homotopyGroup_sphere_of_lt
    (E := StableAdams.AlgebraicPermutativeCategories.E (n + 2)) (n := n + 1) (by simp) (N := Fin d) (by simpa using hd)
    (sphereLevelHomeo' n x)
  exact (HomotopyGroup.homeomorphEquiv (sphereLevelHomeo' n) x).subsingleton

/-- **The sphere symmetric spectrum is connective**: `π_q 𝕊 = 0` for every `q < 0` (sequential stable groups). -/
theorem sphere_piSeq_neg (q : ℤ) (hq : q < 0) :
    IsZero ((StableAdams.SectionedFibrationClassification.SymStab.piSeq q).obj (𝟙_ SymmetricSpectrum)) :=
  piSeq_isZero_of_connected (𝟙_ SymmetricSpectrum) 0 (fun m d hd => by
    change Subsingleton (HomotopyGroup (Fin d) (SSet.toTop.obj (PointedSSet.circle.smashPow (Fin m)).right) _)
    exact sphereLevel_subsingleton m d (by omega) _) q hq

end StableAdams.SegalSphereSpectrum.SphereCells
