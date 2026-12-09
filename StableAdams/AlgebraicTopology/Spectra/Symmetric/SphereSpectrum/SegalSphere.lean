module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.UnitMap.SpherePiZero
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.SmashComparison
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The symmetric sphere spectrum is Segal's sphere; `π₀ 𝕊 ≅ ℤ`

`segalSphere` is the supplied `∇(𝐧 ↦ 𝐧)` (`StableAdams.ConnectiveComplexKTheory.HZ.Classify.sphereSpec`), with levels `Sⁿ`, and
`symSphere` is the underlying sequential spectrum `U(𝟙_ SymmetricSpectrum)` of the symmetric sphere.

* `segal_σ_eq`: Segal's structure maps are the inverses of the supplied `ptSphereSuccIso : Sⁿ⁺¹ ≅ Σ ∧ Sⁿ`.
* `sym_σ_isIso`: the structure maps of `U(𝟙)` are isomorphisms. This uses the supplied
  `forgetσ_freeZero_isIso` and `freeZeroUnitIso : F₀S⁰ ≅ 𝟙`.
* `lev0`: the level-`0` identification `{*, 1} ≅ (S¹)^{∧0}`.
* `levIso`: the levelwise isomorphisms, built recursively through the two invertible structure maps.
* **`segalSymIso : segalSphere ≅ symSphere`**: an isomorphism of sequential spectra.
* **`symSphereStableIso q`**: the two spheres have isomorphic stable homotopy groups in every degree.
* **`symSpherePiZeroEquiv : π₀ 𝕊 ≃+ ℤ`** for the symmetric sphere spectrum, via the supplied
  `spherePiZeroEquiv`.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace StableAdams.SegalSphereSpectrum.SphereCells

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory

/-- Segal's sphere spectrum `∇(𝐧 ↦ 𝐧)` (supplied). -/
abbrev segalSphere : Spectrum.{0} := StableAdams.ConnectiveComplexKTheory.HZ.Classify.sphereSpec

/-- The sequential spectrum underlying the symmetric sphere spectrum. -/
abbrev symSphere : Spectrum.{0} := StableAdams.SectionedFibrationClassification.SymSp.forgetSeq.obj (𝟙_ SymmetricSpectrum)

/-- Segal's `Sⁿ⁺¹ ≅ Σ ∧ Sⁿ` (supplied `ptSphereSuccIso`), in the spelling of the levels of `∇`. -/
def segalSucc (n : ℕ) : segalSphere.E (n + 1) ≅ PtSSet.smash ptCircle (segalSphere.E n) := ptSphereSuccIso.{0} n

theorem segal_σ_hom (n : ℕ) : segalSphere.σ n ≫ (segalSucc n).hom = 𝟙 _ := by
  refine NatTrans.ext (funext fun K => PointedSmash.hom_ext fun x b => ?_)
  obtain ⟨x⟩ := x
  obtain ⟨b⟩ := b
  change (FinPt.smashIso.{0} (circle.obj K) ((sphere n).obj K)).hom.toFun ⟨FinPt.smashPair x b⟩ = _
  exact FinPt.smashIso_hom_smashPair _ _ x b

/-- **Segal's sphere structure maps are the isomorphisms `Σ ∧ Sⁿ ≅ Sⁿ⁺¹`.** -/
theorem segal_σ_eq (n : ℕ) : segalSphere.σ n = (segalSucc n).inv :=
  (Iso.comp_hom_eq_id (segalSucc n)).1 (segal_σ_hom n)

instance segal_σ_isIso (n : ℕ) : IsIso (segalSphere.σ n) := by
  rw [segal_σ_eq]; infer_instance

/-- The levelwise isomorphism underlying an isomorphism of sequential spectra. -/
def levelIsoOf {X Y : Spectrum.{0}} (e : X ≅ Y) (n : ℕ) : X.E n ≅ Y.E n where
  hom := e.hom.f n
  inv := e.inv.f n
  hom_inv_id := by rw [← Spectrum.comp_f, e.hom_inv_id]; rfl
  inv_hom_id := by rw [← Spectrum.comp_f, e.inv_hom_id]; rfl

/-- The comparison `U(F₀S⁰) ≅ U(𝟙)` along the supplied `freeZeroUnitIso`. -/
abbrev freeUnitSeqIso : StableAdams.SectionedFibrationClassification.SymSp.forgetSeq.obj ((StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj
    (𝟙_ PointedSSet.{0})) ≅ symSphere :=
  StableAdams.SectionedFibrationClassification.SymSp.forgetSeq.mapIso StableAdams.SectionedFibrationClassification.SymSp.freeZeroUnitIso

/-- **The structure maps of the symmetric sphere spectrum are isomorphisms.** -/
instance sym_σ_isIso (n : ℕ) : IsIso (symSphere.σ n) := by
  have h := freeUnitSeqIso.hom.comm n
  have : IsIso (PtSSet.smashMap (𝟙 ptCircle) (freeUnitSeqIso.hom.f n)) :=
    (StableAdams.SectionedFibrationClassification.SymSp.smashMapIso (Iso.refl ptCircle) (levelIsoOf freeUnitSeqIso n)).isIso_hom
  have : IsIso ((StableAdams.SectionedFibrationClassification.SymSp.forgetSeq.obj
      ((StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj (𝟙_ PointedSSet.{0}))).σ n) :=
    StableAdams.SectionedFibrationClassification.SymSp.forgetσ_freeZero_isIso (𝟙_ PointedSSet.{0}) n
  have : IsIso (freeUnitSeqIso.hom.f (n + 1)) := (levelIsoOf freeUnitSeqIso (n + 1)).isIso_hom
  have e : symSphere.σ n = inv (PtSSet.smashMap (𝟙 ptCircle) (freeUnitSeqIso.hom.f n)) ≫
      (StableAdams.SectionedFibrationClassification.SymSp.forgetSeq.obj ((StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj (𝟙_ PointedSSet.{0}))).σ n ≫
        freeUnitSeqIso.hom.f (n + 1) := by
    rw [h, IsIso.inv_hom_id_assoc]
  rw [e]; infer_instance

section Level0

variable (K : SimplexCategoryᵒᵖ)

/-- The non-basepoint of `S⁰ = (S¹)^{∧0}` in degree `K`. -/
def sym0One : (symSphere.E 0).obj K := PointedSSet.smashPowMk (X := PointedSSet.circle) (n := K) Fin.elim0

theorem sym0_all (y : Pointed.smashPow (Pointed.of (PointedSSet.circle.point K)) (Fin 0)) :
    y = (Pointed.smashPow (Pointed.of (PointedSSet.circle.point K)) (Fin 0)).point ∨
      y = Pointed.smashPow.mk Fin.elim0 := by
  induction y using Pointed.smashPow.ind with
  | point => exact Or.inl rfl
  | mk f => exact Or.inr (congrArg _ (funext fun i => i.elim0))

theorem sym0_eq (y : (symSphere.E 0).obj K) : y = ((symSphere.E 0).obj K).point ∨ y = sym0One K :=
  sym0_all K y

open Classical in
/-- Level `0`, degree `K`: `{*, 1} → (S¹_K)^{∧0}`. -/
def lev0Hom : (segalSphere.E 0).obj K ⟶ (symSphere.E 0).obj K :=
  ⟨fun a => if a.down = 0 then ((symSphere.E 0).obj K).point else sym0One K, ite_eq_left rfl⟩

theorem lev0Hom_zero : (lev0Hom K).toFun ⟨0⟩ = ((symSphere.E 0).obj K).point := by
  simp only [lev0Hom]; exact ite_eq_left trivial

theorem lev0Hom_ne (a : ((sphere 0).obj K).Elt) (ha : a ≠ 0) : (lev0Hom K).toFun ⟨a⟩ = sym0One K := by
  simp only [lev0Hom]; exact ite_eq_right ha

/-- Level `0`, degree `K`: the inverse. -/
def lev0Inv : (symSphere.E 0).obj K ⟶ (segalSphere.E 0).obj K :=
  Pointed.smashPow.lift (X := Pointed.of (PointedSSet.circle.point K)) (ι := Fin 0)
    (fun _ => (⟨1⟩ : ULift (Fin 2))) fun _ i => i.elim0

theorem lev0Inv_one : (lev0Inv K).toFun (sym0One K) = ⟨1⟩ := Pointed.smashPow.lift_mk _ _ _

/-- Level `0`, degree `K`, as an isomorphism. -/
def lev0Iso : (segalSphere.E 0).obj K ≅ (symSphere.E 0).obj K where
  hom := lev0Hom K
  inv := lev0Inv K
  hom_inv_id := by
    refine Pointed.Hom.ext (funext fun a => ?_)
    obtain ⟨a⟩ := a
    change (lev0Inv K).toFun ((lev0Hom K).toFun ⟨a⟩) = ⟨a⟩
    by_cases ha : a = 0
    · subst ha
      rw [lev0Hom_zero]
      exact (lev0Inv K).map_point
    · rw [lev0Hom_ne K a ha, lev0Inv_one]
      congr 1
      apply Fin.ext
      have h1 := a.isLt
      have h2 : a.val ≠ 0 := fun h => ha (Fin.ext h)
      have h3 : ((sphere 0).obj K).n = 1 := rfl
      change 1 = a.val
      omega
  inv_hom_id := by
    refine Pointed.Hom.ext (funext fun y => ?_)
    change (lev0Hom K).toFun ((lev0Inv K).toFun y) = y
    rcases sym0_eq K y with rfl | rfl
    · rw [(lev0Inv K).map_point]; exact lev0Hom_zero K
    · rw [lev0Inv_one]; exact lev0Hom_ne K 1 (fun h => absurd (congrArg Fin.val h) (by
        simp))

end Level0

/-- **Level `0`**: Segal's `S⁰` is the symmetric sphere's `(S¹)^{∧0}`. -/
def lev0 : segalSphere.E 0 ≅ symSphere.E 0 :=
  NatIso.ofComponents lev0Iso fun {K L} θ => by
    refine Pointed.Hom.ext (funext fun a => ?_)
    obtain ⟨a⟩ := a
    change (lev0Hom L).toFun (((segalSphere.E 0).map θ).toFun ⟨a⟩) =
      ((symSphere.E 0).map θ).toFun ((lev0Hom K).toFun ⟨a⟩)
    have hm : ((segalSphere.E 0).map θ).toFun ⟨a⟩ = ⟨a⟩ := rfl
    rw [hm]
    by_cases ha : a = 0
    · subst ha
      rw [lev0Hom_zero K]
      exact (lev0Hom_zero L).trans (((symSphere.E 0).map θ).map_point).symm
    · rw [lev0Hom_ne K a ha]
      exact (lev0Hom_ne L a ha).trans ((PointedSSet.map_smashPowMk θ Fin.elim0).trans
        (congrArg _ (funext fun i => i.elim0))).symm

/-- **The levelwise isomorphisms `Sⁿ_Segal ≅ (S¹)^{∧n}`**, by recursion through the structure maps. -/
def levIso : (n : ℕ) → segalSphere.E n ≅ symSphere.E n
  | 0 => lev0
  | n + 1 => (asIso (segalSphere.σ n)).symm ≪≫
      StableAdams.SectionedFibrationClassification.SymSp.smashMapIso (Iso.refl ptCircle) (levIso n) ≪≫ asIso (symSphere.σ n)

theorem levIso_succ_hom (n : ℕ) : (levIso (n + 1)).hom =
    inv (segalSphere.σ n) ≫ PtSSet.smashMap (𝟙 ptCircle) (levIso n).hom ≫ symSphere.σ n := rfl

theorem levIso_succ_inv (n : ℕ) : (levIso (n + 1)).inv =
    inv (symSphere.σ n) ≫ PtSSet.smashMap (𝟙 ptCircle) (levIso n).inv ≫ segalSphere.σ n := by
  change (asIso (symSphere.σ n)).inv ≫ PtSSet.smashMap (𝟙 ptCircle) (levIso n).inv ≫
    (asIso (segalSphere.σ n)).hom = _
  rfl

/-- **Segal's sphere spectrum is isomorphic to the sequential spectrum of the symmetric sphere spectrum.** -/
def segalSymIso : segalSphere ≅ symSphere where
  hom := ⟨fun n => (levIso n).hom, fun n => by rw [levIso_succ_hom, IsIso.hom_inv_id_assoc]⟩
  inv := ⟨fun n => (levIso n).inv, fun n => by rw [levIso_succ_inv, IsIso.hom_inv_id_assoc]⟩
  hom_inv_id := Spectrum.hom_ext fun n => (levIso n).hom_inv_id
  inv_hom_id := Spectrum.hom_ext fun n => (levIso n).inv_hom_id

/-- **All sequential stable homotopy groups of the symmetric sphere are those of Segal's sphere.** -/
def symSphereStableIso (q : ℤ) : segalSphere.stableHomotopyGroup q ≅ symSphere.stableHomotopyGroup q :=
  (Spectrum.stableFunctor q).mapIso segalSymIso

/-- **`π₀ 𝕊 ≅ ℤ` for the symmetric sphere spectrum**, via the supplied `spherePiZeroEquiv`. -/
def symSpherePiZeroEquiv : ((StableAdams.SectionedFibrationClassification.SymStab.piSeq 0).obj (𝟙_ SymmetricSpectrum)) ≃+ ℤ :=
  (symSphereStableIso 0).symm.addCommGroupIsoToAddEquiv.trans StableAdams.ConnectiveComplexKTheory.HZ.Classify.spherePiZeroEquiv

end StableAdams.SegalSphereSpectrum.SphereCells
