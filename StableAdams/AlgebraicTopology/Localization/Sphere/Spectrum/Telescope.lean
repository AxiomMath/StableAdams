/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.TelescopeLocalizedModule
public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.CotensorDegreeMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Unit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.SequentialStableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.Fibrant
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.FibrantLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitFunctoriality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

/-!
# The prime-to-`p` cotensor telescope

Let `C_k = C_{s_k}` be the polygon of the `k`-th entry `s_k` of the enumeration `sq p` of the positive
integers prime to `p` (every one occurring infinitely often). For a spectrum `X`:

* `G p k`: `G 0 = 𝟭`, `G (k + 1) = G k ⋙ [F₁C_k, -]`;
* `theta p k : 𝟭 ⟶ [F₁C_k, -]`, `Z ↦ r_Z ≫ [F₁d_{s_k}, Z]` (the cotensor unit `r_Z : Z ⟶ [F₁C, Z]`
  followed by restriction along the degree-`s_k` map `d_{s_k} : C_k ⟶ C`), natural in `Z`;
* `seqX p X : ℕ ⥤ SymmetricSpectrum`, the sequence `X ⟶ [F₁C_0, X] ⟶ [F₁C_1, [F₁C_0, X]] ⟶ ⋯`, functorial
  in `X` (`seqMap`); **`Tel p X`** its colimit, `telMap`, and `nu p X : X ⟶ Tel p X` (`nu_natural`).

For a `J`-fibrant `X` (`stage_rlp`, `tel_omega`), on every stable group `π_q^{seq} U(-)`, the `k`-th
transition is `s_k • α_k` with `α_k = π_q(r ≫ [F₁a_{s_k}, -])` bijective (`tel_step`, `alpha_bijective`).
Hence (`Algebra`):

* **`tel_local`**: `Tel p X` is `J_p`-fibrant (local);
* **`tel_generated_nu`**: every class of `π_q Tel p X` is `π_q(ν)(g)/s`;
* **`tel_nu_injective`**: `π_q(ν)` is injective if the stages have no prime-to-`p` torsion; in particular
  if `X` is local, or if `π_q X` has no prime-to-`p` torsion (`tel_nu_injective_of_torsionFree`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory

attribute [-instance] CategoryTheory.catToReflQuiver

variable (p : ℕ)

/-- The `k`-th polygon `C_{s_k}`. -/
abbrev Ck (k : ℕ) : PointedSSet.{0} := Cpoly (sq p k).1 (sq p k).2.1

/-- The `k`-th cotensor `[F₁C_{s_k}, -]`. -/
abbrev Phi (k : ℕ) : SymmetricSpectrum ⥤ SymmetricSpectrum := ihom ((freeSpectrum 1).obj (Ck p k))

/-- The `k`-th transition `Z ⟶ [F₁C, Z] ⟶ [F₁C_{s_k}, Z]`. -/
def theta (k : ℕ) : 𝟭 SymmetricSpectrum ⟶ Phi p k where
  app Z := rMap Z ≫ Dmap (sq p k).1 (sq p k).2.1 Z
  naturality Z Z' f := by
    simp only [Functor.id_map, Functor.id_obj]
    rw [← Category.assoc, ← rMap_natural, Category.assoc, Category.assoc]
    exact congrArg (rMap Z ≫ ·) ((pre ((freeSpectrum 1).map (dPoly (sq p k).1 (sq p k).2.1))).naturality f)

/-- The iterated cotensor functors. -/
def G (k : ℕ) : SymmetricSpectrum ⥤ SymmetricSpectrum :=
  Nat.rec (motive := fun _ => SymmetricSpectrum ⥤ SymmetricSpectrum) (𝟭 _) (fun k Gk => Gk ⋙ Phi p k) k

/-- **The telescope sequence** of `X`. -/
abbrev seqX (X : SymmetricSpectrum) : ℕ ⥤ SymmetricSpectrum :=
  Functor.ofSequence (X := fun k => (G p k).obj X) (fun k => (theta p k).app ((G p k).obj X))

lemma seqX_map_succ (X : SymmetricSpectrum) (k : ℕ) :
    (seqX p X).map (homOfLE (Nat.le_succ k)) = (theta p k).app ((G p k).obj X) :=
  Functor.ofSequence_map_homOfLE_succ _ k

/-- Functoriality of the telescope sequence. -/
def seqMap {X Y : SymmetricSpectrum} (f : X ⟶ Y) : seqX p X ⟶ seqX p Y :=
  NatTrans.ofSequence (fun k => (G p k).map f) (fun k => by
    rw [seqX_map_succ, seqX_map_succ]
    exact ((theta p k).naturality ((G p k).map f)).symm)

/-- **The telescope** `Tel p X = colim_k X_k`. -/
abbrev Tel (X : SymmetricSpectrum) : SymmetricSpectrum := colimit (seqX p X)

/-- The induced map of telescopes. -/
abbrev telMap {X Y : SymmetricSpectrum} (f : X ⟶ Y) : Tel p X ⟶ Tel p Y := colimMap (seqMap p f)

/-- The coprojection of the initial stage. -/
abbrev nu (X : SymmetricSpectrum) : X ⟶ Tel p X := colimit.ι (seqX p X) 0

lemma nu_natural {X Y : SymmetricSpectrum} (f : X ⟶ Y) : nu p X ≫ telMap p f = f ≫ nu p Y := by
  show colimit.ι (seqX p X) 0 ≫ colimMap (seqMap p f) = f ≫ colimit.ι (seqX p Y) 0
  exact (ι_colimMap (seqMap p f) 0).trans rfl

/-! ### Fibrancy -/

variable {p} {X : SymmetricSpectrum} (hX : J.rlp (terminal.from X))

include hX in
lemma stage_rlp (k : ℕ) : J.rlp (terminal.from ((G p k).obj X)) := by
  induction k with
  | zero => exact hX
  | succ k ih => exact rlp_J_ihom_free (Ck p k) ih

include hX in
lemma tel_omega : IsLevelKan (Tel p X) ∧ IsOmegaSpectrum (Tel p X) :=
  colimit_levelKan_omega (seqX p X) fun k => omega_of_rlp_J (stage_rlp hX k)

/-! ### The stable groups of the telescope -/

/-- `α_k = π_q(r ≫ [F₁a_{s_k}, -])`. -/
abbrev alpha (q : ℤ) (k : ℕ) :
    (piSeq q).obj ((seqX p X).obj k) →+ (piSeq q).obj ((seqX p X).obj (k + 1)) :=
  ((piSeq q).map (Amap (sq p k).1 (sq p k).2.1 ((G p k).obj X))).hom.comp
    ((piSeq q).map (rMap ((G p k).obj X))).hom

include hX in
lemma alpha_bijective (q : ℤ) (k : ℕ) : Function.Bijective (alpha (X := X) (p := p) q k) := by
  have h1 : IsIso ((piSeq q).map (rMap ((G p k).obj X))) :=
    isIso_piSeq_of_levelW (rMap_levelW_of_rlp_J (stage_rlp (p := p) hX k)) q
  have h2 := stable_aPoly_bijective (sq p k).1 (sq p k).2.1 (stage_rlp (p := p) hX k) q
  exact h2.comp ((ConcreteCategory.isIso_iff_bijective _).1 h1)

include hX in
lemma tel_step (q : ℤ) (k : ℕ) (y : (piSeq q).obj ((seqX p X).obj k)) :
    tr (seqX p X ⋙ piSeq q) (Nat.le_succ k) y = (sq p k).1 • alpha (X := X) q k y := by
  change ((piSeq q).map ((seqX p X).map (homOfLE (Nat.le_succ k)))).hom y = _
  rw [seqX_map_succ]
  change ((piSeq q).map (rMap ((G p k).obj X) ≫ Dmap (sq p k).1 (sq p k).2.1 ((G p k).obj X))).hom y = _
  rw [Functor.map_comp, AddCommGrpCat.hom_comp]
  exact stable_dPoly_eq_smul (sq p k).1 (sq p k).2.1 (stage_rlp (p := p) hX k) q _

/-- The colimit leg on stable groups. -/
abbrev telι (q : ℤ) (k : ℕ) : (piSeq q).obj ((seqX p X).obj k) →+ (piSeq q).obj (Tel p X) :=
  ((piSeq q).map (colimit.ι (seqX p X) k)).hom

lemma tel_w (q : ℤ) (j k : ℕ) (h : j ≤ k) (y : (piSeq q).obj ((seqX p X).obj j)) :
    telι (X := X) (p := p) q k (tr (seqX p X ⋙ piSeq q) h y) = telι q j y := by
  change ((piSeq q).map ((seqX p X).map (homOfLE h)) ≫ (piSeq q).map (colimit.ι (seqX p X) k)).hom y = _
  rw [← Functor.map_comp, colimit.w]

include hX in
lemma tel_rep (q : ℤ) (x : (piSeq q).obj (Tel p X)) :
    ∃ k, ∃ y : (piSeq q).obj ((seqX p X).obj k), telι q k y = x :=
  colim_stage_rep (seqX p X) (fun k => omega_of_rlp_J (stage_rlp hX k)) q x

include hX in
lemma tel_eq (q : ℤ) (k : ℕ) (y y' : (piSeq q).obj ((seqX p X).obj k)) (h : telι (X := X) (p := p) q k y = telι q k y') :
    ∃ j, ∃ hkj : k ≤ j, tr (seqX p X ⋙ piSeq q) hkj y = tr (seqX p X ⋙ piSeq q) hkj y' :=
  colim_stage_eq (seqX p X) (fun k => omega_of_rlp_J (stage_rlp hX k)) q k y y' h

include hX in
/-- **The telescope is local.** -/
theorem tel_local : (Jp p).rlp (terminal.from (Tel p X)) :=
  (rlp_genJp_terminal_iff_smul p (Tel p X)).2 ⟨tel_omega hX, fun s q =>
    tel_smul_bijective (seqX p X ⋙ piSeq q) (telι q) (tel_w q) (tel_rep hX q) (tel_eq hX q)
      (alpha q) (tel_step hX q) s⟩

include hX in
/-- **Every class of the telescope is `ν(g)/s`.** -/
theorem tel_generated_nu (q : ℤ) (x : (piSeq q).obj (Tel p X)) :
    ∃ (g : (piSeq q).obj X) (s : SC p), s.1 • x = ((piSeq q).map (nu p X)).hom g :=
  StableAdams.PLocalPicardGroup.LocalSphere.tel_generated (seqX p X ⋙ piSeq q) (telι q) (tel_w q) (tel_rep hX q)
    (alpha q) (alpha_bijective hX q) (tel_step hX q) x

include hX in
/-- **`π_q(ν)` is injective** when the stages have no prime-to-`p` torsion. -/
theorem tel_nu_injective (q : ℤ)
    (htor : ∀ k (y : (piSeq q).obj ((seqX p X).obj k)), (sq p k).1 • y = 0 → y = 0) :
    Function.Injective ((piSeq q).map (nu p X)).hom :=
  tel_ι_injective (seqX p X ⋙ piSeq q) (telι q) (tel_eq hX q) (alpha q) (alpha_bijective hX q)
    (tel_step hX q) htor

include hX in
/-- **`π_q(ν)` is injective when `π_q X` has no prime-to-`p` torsion**: the stages are isomorphic to
`π_q X` through the `α`'s. -/
theorem tel_nu_injective_of_torsionFree (q : ℤ)
    (htor : ∀ (s : SC p) (y : (piSeq q).obj X), s.1 • y = 0 → y = 0) :
    Function.Injective ((piSeq q).map (nu p X)).hom := by
  refine tel_nu_injective hX q ?_
  have hall : ∀ k (s : SC p) (y : (piSeq q).obj ((seqX p X).obj k)), s.1 • y = 0 → y = 0 := by
    intro k
    induction k with
    | zero => exact htor
    | succ k ih =>
      intro s y hy
      obtain ⟨z, rfl⟩ := (alpha_bijective hX q k).2 y
      rw [← map_nsmul] at hy
      rw [ih s z ((alpha_bijective hX q k).1 (hy.trans (map_zero _).symm)), map_zero]
  exact fun k y hy => hall k (sq p k) y hy

include hX in
/-- **For a local `X`, `π_q(ν)` is injective.** -/
theorem tel_nu_injective_of_local (hXl : (Jp p).rlp (terminal.from X)) (q : ℤ) :
    Function.Injective ((piSeq q).map (nu p X)).hom := by
  refine tel_nu_injective_of_torsionFree hX q fun s y hy => ?_
  have hb := ((rlp_genJp_terminal_iff_smul p X).1 hXl).2 s q
  exact hb.1 (hy.trans (smul_zero _).symm)

end StableAdams.PLocalPicardGroup.LocalSphere
