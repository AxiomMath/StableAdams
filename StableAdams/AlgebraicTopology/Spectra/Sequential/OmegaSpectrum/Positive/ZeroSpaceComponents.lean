module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of the zero space of `Q E` for a positive `Ω`-spectrum

For a spectrum `F` whose realized adjoint `|F₀| → Ω|F₁|` is a weak homotopy equivalence (for
instance `F = Q E`, which is an `Ω`-spectrum), the composite

`π₀ F₀ ≃ π₀ |F₀| → π₀ Ω|F₁| ≃ π₁(|F₁|, *)`

is a bijection (`piZeroToPiOne`, `piZeroToPiOne_bijective`), natural in maps of spectra
(`piZeroToPiOne_naturality`) and carrying the basepoint component to `1`
(`piZeroToPiOne_one`). For a positive `Ω`-spectrum `E` the unit `E₁ → (Q E)₁` is a weak
equivalence (`SegalSpectrification.qUnit_pos_iff`), so `π₀ (Q E)₀ ≃ π₁(|E₁|, *)` (`piZero_qZero_equiv`),
naturally in maps of positive `Ω`-spectra (`piZero_qZero_equiv_naturality`), sending the basepoint
component to `1` (`piZero_qZero_equiv_one`).
-/

open CategoryTheory Limits Opposite Simplicial
open scoped Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion

open Spectrum RealizationPiZero PtSSet StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

/-! ### `hgMap` versus `basedHomotopyGroupMap` -/

lemma hgMap_eq_based {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N : Type*}
    (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y) :
    hgMap (N := N) g hg = basedHomotopyGroupMap g hg := by
  funext a
  induction a using Quotient.inductionOn with
  | h p => rfl

/-- `hgMap` on `π₁` as a group homomorphism. -/
def hgHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y) :
    HomotopyGroup (Fin 1) X x →* HomotopyGroup (Fin 1) Y y where
  toFun := hgMap g hg
  map_one' := by rw [hgMap_eq_based]; exact (basedHomotopyGroupHom g hg).map_one
  map_mul' a b := by rw [hgMap_eq_based]; exact (basedHomotopyGroupHom g hg).map_mul a b

lemma hgHom_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y) (a : HomotopyGroup (Fin 1) X x) :
    hgHom g hg a = hgMap g hg a := rfl

/-! ### The basepoint vertex realizes to the basepoint -/

lemma vertex_pt0 (K : PtSSet.{u}) : vertex (OmegaSpectrumReplacement.pt0 K) = realBase K := by
  change TopCat.toSSetObj₀Equiv ((toSSet.map (OmegaSpectrumReplacement.uK K)).app _ (OmegaSpectrumReplacement.pt0 K)) = _
  rw [OmegaSpectrumReplacement.uK_pt0]
  simp [SingularCube.y0]

/-! ### Realized level maps -/

/-- The realized level map `|Eₙ| → |E'ₙ|` of a map of spectra. -/
def rl {E E' : Spectrum.{u}} (f : E ⟶ E') (n : ℕ) :
    C(|toSSet.obj (E.E n)|, |toSSet.obj (E'.E n)|) :=
  (SSet.toTop.map (toSSet.map (f.f n))).hom

lemma rl_pt {E E' : Spectrum.{u}} (f : E ⟶ E') (n : ℕ) : rl f n (E.rb n) = E'.rb n :=
  realBase_naturality (f.f n)

lemma rl_comp {E E' E'' : Spectrum.{u}} (f : E ⟶ E') (g : E' ⟶ E'') (n : ℕ) :
    rl (f ≫ g) n = (rl g n).comp (rl f n) := by
  unfold rl
  rw [Spectrum.comp_f, Functor.map_comp, Functor.map_comp]
  rfl

/-! ### The comparison `π₀ F₀ → π₁ |F₁|` -/

variable (F : Spectrum.{u})

/-- **The comparison** `π₀ F₀ ≃ π₀|F₀| → π₀ Ω|F₁| ≃ π₁(|F₁|, *)`. -/
def piZeroToPiOne (a : (toSSet.obj (F.E 0)).π₀) :
    HomotopyGroup (Fin 1) (|toSSet.obj (F.E 1)|) (F.rb 1) :=
  unitFinEquiv _ (pathComponentsEquiv _
    (zerothMap (F.realAdjoint 0) ((piZeroRealizationEquiv _).symm a)))

/-- The comparison is bijective as soon as the adjoint `|F₀| → Ω|F₁|` is a weak homotopy
equivalence. -/
theorem piZeroToPiOne_bijective (hF : IsWeakHomotopyEquivalence (F.realAdjoint 0)) :
    Function.Bijective (piZeroToPiOne F) :=
  ((unitFinEquiv _).bijective.comp (pathComponentsEquiv _).bijective).comp
    (hF.1.comp (piZeroRealizationEquiv _).symm.bijective)

/-- The adjoint square of a map of spectra. -/
lemma realAdjoint_naturality {F F' : Spectrum.{u}} (f : F ⟶ F') (n : ℕ) :
    (F'.realAdjoint n).comp (rl f n) =
      (pathPost (rl f (n + 1)) (rl_pt f (n + 1))).comp (F.realAdjoint n) := by
  ext e t
  exact realStruct_naturality f n e t

/-- **Naturality of the comparison.** -/
theorem piZeroToPiOne_naturality {F F' : Spectrum.{u}} (f : F ⟶ F')
    (a : (toSSet.obj (F.E 0)).π₀) :
    piZeroToPiOne F' (SSet.mapπ₀ (toSSet.map (f.f 0)) a) =
      hgMap (rl f 1) (rl_pt f 1) (piZeroToPiOne F a) := by
  unfold piZeroToPiOne
  rw [piZeroRealizationEquiv_symm_naturality, ← unitFinEquiv_natural,
    ← pathComponentsEquiv_natural]
  congr 2
  change (zerothMap (F'.realAdjoint 0) ∘ zerothMap (rl f 0)) _ =
    (zerothMap (pathPost (rl f 1) (rl_pt f 1)) ∘ zerothMap (F.realAdjoint 0)) _
  rw [← zerothMap_comp, ← zerothMap_comp, realAdjoint_naturality]

/-- The basepoint component goes to `1`. -/
theorem piZeroToPiOne_one :
    piZeroToPiOne F (SSet.π₀.mk (OmegaSpectrumReplacement.pt0 (F.E 0))) = 1 := by
  unfold piZeroToPiOne
  rw [piZeroRealizationEquiv_symm_mk, zerothMap_mk, vertex_pt0]
  have h : F.realAdjoint 0 (realBase (F.E 0)) = Path.refl _ := by
    ext t
    exact F.realStruct_base 0 t
  rw [h, HomotopyGroup.one_def]
  change Quotient.mk _ ((GenLoop.congr _ (Equiv.ofUnique Unit (Fin 1)))
    (pathGenLoopHomeo _ (Path.refl _))) = _
  rw [pathGenLoopHomeo_refl]
  rfl

/-! ### The unit at level `1` -/

/-- The unit `E ⟶ Q E`. -/
def qu (E : Spectrum.{u}) : E ⟶ qFunctor.obj E := qUnitNat.app E

lemma qu_naturality {E E' : Spectrum.{u}} (f : E ⟶ E') : f ≫ qu E' = qu E ≫ qFunctor.map f := by
  refine Spectrum.hom_ext fun n => ?_
  exact qUnit_naturality f n

/-- The unit `π₁ |E₁| → π₁ |(Q E)₁|`. -/
def unitPiOne (E : Spectrum.{u}) :
    HomotopyGroup (Fin 1) (|toSSet.obj (E.E 1)|) (E.rb 1) →
      HomotopyGroup (Fin 1) (|toSSet.obj ((qFunctor.obj E).E 1)|) ((qFunctor.obj E).rb 1) :=
  hgMap (rl (qu E) 1) (rl_pt (qu E) 1)

theorem unitPiOne_bijective (E : Spectrum.{u}) (hE : IsPositiveOmegaSpectrum E) :
    Function.Bijective (unitPiOne E) := by
  have h := ((qUnit_pos_iff E).2 hE 1 Nat.one_pos).2 0 (E.rb 1)
  exact (bijective_hgMap_iff _ _).2 h

lemma unitPiOne_naturality {E E' : Spectrum.{u}} (f : E ⟶ E')
    (a : HomotopyGroup (Fin 1) (|toSSet.obj (E.E 1)|) (E.rb 1)) :
    unitPiOne E' (hgMap (rl f 1) (rl_pt f 1) a) =
      hgMap (rl (qFunctor.map f) 1) (rl_pt (qFunctor.map f) 1) (unitPiOne E a) := by
  induction a using Quotient.inductionOn with
  | h p =>
    change hgMk (genLoopPost _ _ (genLoopPost _ _ p)) = hgMk (genLoopPost _ _ (genLoopPost _ _ p))
    congr 1
    ext t
    change rl (qu E') 1 (rl f 1 (p t)) = rl (qFunctor.map f) 1 (rl (qu E) 1 (p t))
    rw [← ContinuousMap.comp_apply, ← rl_comp, ← ContinuousMap.comp_apply, ← rl_comp,
      qu_naturality]

lemma unitPiOne_one (E : Spectrum.{u}) : unitPiOne E 1 = 1 :=
  (hgHom _ (rl_pt (qu E) 1)).map_one

/-! ### (R5a) `π₀ (Q E)₀ ≃ π₁ |E₁|` -/

/-- **(R5a)** For a positive `Ω`-spectrum `E`, `π₀ (Q E)₀ ≃ π₁(|E₁|, *)`. -/
def piZero_qZero_equiv (E : Spectrum.{u}) (hE : IsPositiveOmegaSpectrum E) :
    (toSSet.obj ((Spectrum.qFunctor.obj E).E 0)).π₀ ≃
      HomotopyGroup (Fin 1) (|toSSet.obj (E.E 1)|) (E.rb 1) :=
  (Equiv.ofBijective _ (piZeroToPiOne_bijective (qFunctor.obj E)
    ((OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).2 0))).trans
    (Equiv.ofBijective _ (unitPiOne_bijective E hE)).symm

lemma unitPiOne_piZero_qZero_equiv (E : Spectrum.{u}) (hE : IsPositiveOmegaSpectrum E)
    (a : (toSSet.obj ((Spectrum.qFunctor.obj E).E 0)).π₀) :
    unitPiOne E (piZero_qZero_equiv E hE a) = piZeroToPiOne (qFunctor.obj E) a :=
  (Equiv.ofBijective _ (unitPiOne_bijective E hE)).apply_symm_apply _

/-- **Naturality of (R5a)** in maps of positive `Ω`-spectra. -/
theorem piZero_qZero_equiv_naturality {E E' : Spectrum.{u}} (hE : IsPositiveOmegaSpectrum E)
    (hE' : IsPositiveOmegaSpectrum E') (f : E ⟶ E')
    (a : (toSSet.obj ((Spectrum.qFunctor.obj E).E 0)).π₀) :
    piZero_qZero_equiv E' hE' (SSet.mapπ₀ (toSSet.map ((qFunctor.map f).f 0)) a) =
      hgMap (rl f 1) (rl_pt f 1) (piZero_qZero_equiv E hE a) := by
  apply (unitPiOne_bijective E' hE').injective
  rw [unitPiOne_piZero_qZero_equiv, unitPiOne_naturality, unitPiOne_piZero_qZero_equiv]
  exact piZeroToPiOne_naturality (qFunctor.map f) a

/-- **(R5a) sends the basepoint component to `1`.** -/
theorem piZero_qZero_equiv_one (E : Spectrum.{u}) (hE : IsPositiveOmegaSpectrum E) :
    piZero_qZero_equiv E hE (SSet.π₀.mk (OmegaSpectrumReplacement.pt0 ((qFunctor.obj E).E 0))) = 1 := by
  apply (unitPiOne_bijective E hE).injective
  rw [unitPiOne_piZero_qZero_equiv, unitPiOne_one]
  exact piZeroToPiOne_one _

end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion
