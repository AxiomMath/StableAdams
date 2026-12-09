module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.Cone
public import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.DetectsStableEquivalence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.TrivialCofibration
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential suspension `Σ E = C E ⊔_{E ⊗ *} 0`

* `ptI`: the based interval `Δ[1]` (base point the last vertex); `collapse : Δ[1]₊ ⟶ I` (the disjoint base
  point to the last vertex);
* `startIncl E = E ⊗ (first vertex) : E ⊗ * ⟶ E ⊗ Δ[1]`, `coneIncl E : E ⊗ * ⟶ C E`;
* `coneToSmash E : C E ⟶ E ∧ I` (from `E ⊗ Δ[1] = E ∧ Δ[1]₊ ⟶ E ∧ I`, which kills the last end);
  `coneIncl ≫ coneToSmash = E ∧ (*₊ ⟶ I)` is levelwise mono, hence **`coneIncl_mono`**: the inclusion of
  `E ⊗ *` in the cone is levelwise mono;
* `susp E := pushout (E ⊗ * ⟶ 0) (coneIncl E)` (`susp_isPushout`);
* `zero_isZero`: the stable homotopy groups of the zero spectrum vanish.
-/

open CategoryTheory Limits MonoidalCategory Simplicial

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SeqSusp

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.SymStab.SeqCone
open StableAdams.ConnectiveComplexKTheory.SymStab.SeqCofReflect

attribute [-instance] CategoryTheory.catToReflQuiver

/-- The based interval: `Δ[1]` based at its last vertex. -/
def ptI : PtSSet.{0} where
  obj k := ⟨(Δ[1] : SSet.{0}).obj k, SSet.stdSimplex.const 1 1 k⟩
  map θ := ⟨(Δ[1] : SSet.{0}).map θ, by rfl⟩
  map_id k := Pointed.Hom.ext (funext fun x => by simp)
  map_comp f g := Pointed.Hom.ext (funext fun x => by simp)

/-- `Δ[1]₊ ⟶ I`: the added base point goes to the last vertex. -/
def collapse : plus.obj (Δ[1] : SSet.{0}) ⟶ ptI where
  app k := ⟨fun x => Option.elim x (SSet.stdSimplex.const 1 1 k) id, rfl⟩
  naturality k k' θ := Pointed.Hom.ext (funext fun x => by cases x <;> rfl)

/-- The first vertex `* ⟶ Δ[1]`. -/
def v0 : 𝟙_ SSet.{0} ⟶ Δ[1] := SSet.const (SSet.stdSimplex.const 1 0 _)

/-- `*₊ ⟶ I`, the first vertex. -/
lemma startI_mono : Mono (plus.map v0 ≫ collapse) := by
  rw [PtSSet.mono_iff_injective]
  intro k x y h
  cases x <;> cases y
  · rfl
  · exfalso
    change SSet.stdSimplex.const 1 1 k = SSet.stdSimplex.const 1 0 k at h
    have h2 : (1 : Fin 2) = 0 := congrArg (fun s => SSet.stdSimplex.objEquiv s ⟨0, Nat.succ_pos _⟩) h
    exact absurd h2 (by decide)
  · exfalso
    change SSet.stdSimplex.const 1 0 k = SSet.stdSimplex.const 1 1 k at h
    have h2 : (0 : Fin 2) = 1 := congrArg (fun s => SSet.stdSimplex.objEquiv s ⟨0, Nat.succ_pos _⟩) h
    exact absurd h2 (by decide)
  · rename_i a b
    cases a; cases b; rfl

/-- `E ∧ g`, typed in this file. -/
def smR (E : Spectrum.{0}) {K : SSet.{0}} {K' : PtSSet.{0}} (g : plus.obj K ⟶ K') :
    tensor E K ⟶ smashR E K' :=
  ⟨fun _ => smashMap (𝟙 _) g, fun _ =>
    NatTrans.ext <| funext fun _ => PointedSmash.hom_ext_right fun _ _ _ => rfl⟩

/-- The start inclusion `E ⊗ * ⟶ E ⊗ Δ[1]`. -/
abbrev startIncl (E : Spectrum.{0}) : tensor E (𝟙_ SSet.{0}) ⟶ tensor E Δ[1] := tensorMapRight E v0

/-- The inclusion of the base in the cone. -/
abbrev coneIncl (E : Spectrum.{0}) : tensor E (𝟙_ SSet.{0}) ⟶ cone E :=
  startIncl E ≫ pushout.inr (toZ E) (endIncl E)

lemma endIncl_collapse (E : Spectrum.{0}) :
    endIncl E ≫ smR E collapse = toZ E ≫ Spectrum.fromZero _ :=
  hom_ext fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ y => by
    cases y with
    | none => exact (PointedSmash.mk_point_right _).trans (PointedSmash.mk_point_right _).symm
    | some _ => exact (PointedSmash.mk_point_right _).trans (PointedSmash.mk_point_right _).symm

/-- The comparison `C E ⟶ E ∧ I`. -/
def coneToSmash (E : Spectrum.{0}) : cone E ⟶ smashR E ptI :=
  pushout.desc (Spectrum.fromZero _) (smR E collapse) (endIncl_collapse E).symm

lemma coneIncl_coneToSmash (E : Spectrum.{0}) :
    coneIncl E ≫ coneToSmash E = smR E (plus.map v0 ≫ collapse) := by
  rw [coneIncl, Category.assoc, coneToSmash, pushout.inr_desc]
  exact hom_ext fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

/-- **The base inclusion in the cone is levelwise mono.** -/
instance coneIncl_mono (E : Spectrum.{0}) (n : ℕ) : Mono (PtSSet.toSSet.map ((coneIncl E).f n)) := by
  have h : Mono ((coneIncl E ≫ coneToSmash E).f n) := by
    rw [coneIncl_coneToSmash]
    have := startI_mono
    change Mono (smashMap (𝟙 (E.E n)) (plus.map v0 ≫ collapse))
    infer_instance
  rw [DegreewiseHammockComparison.StrictDet.mono_toSSet_iff]
  exact mono_of_mono _ ((coneToSmash E).f n)

/-- **The suspension** `Σ E = C E ⊔_{E ⊗ *} 0`. -/
abbrev susp (E : Spectrum.{0}) : Spectrum.{0} := Limits.pushout (toZ E) (coneIncl E)

theorem susp_isPushout (E : Spectrum.{0}) :
    IsPushout (toZ E) (coneIncl E) (pushout.inl (toZ E) (coneIncl E)) (pushout.inr (toZ E) (coneIncl E)) :=
  IsPushout.of_hasPushout _ _

variable {E E' : Spectrum.{0}} (f : E ⟶ E')

lemma zero_isZero (q : ℤ) : IsZero ((Spectrum.zero : Spectrum.{0}).stableHomotopyGroup q) :=
  StableHomotopyFiniteProducts.isZero_stableHomotopyGroup_of_isZero Spectrum.isZero_zero q

end StableAdams.ConnectiveComplexKTheory.SymStab.SeqSusp
