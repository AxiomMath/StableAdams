module

public import StableAdams.AlgebraicTopology.Localization.Spectra.ReplacementAdditive
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict rectified sum of two maps of symmetric spectra

For maps `f g : X ⟶ Y` with `X` cofibrant, the sum `f + g` of the stable homotopy category is the zigzag
`X --(f,g)--> Y × Y <--w-- Y ⨿ Y --fold--> Y` (`w` the wedge-to-product map, `WOmega_wedge`). It is
rectified to an actual map:

* `sumFact Y`: the functorial `(J.rlp.llp, J.rlp)` factorization `Y ⨿ Y --i--> M --r--> Y × Y` of `w`;
  **`sumFact_r_levelT`**: `r` is a level trivial fibration (`rlp_genJ_inf_WOmega_eq'`);
* **`sumSec f g hX : X ⟶ M`**, a lift of `(f, g)` through `r` (`sumSec_r`);
* `sumObj Y := M ⊔_{Y ⨿ Y} Y` (pushout along the fold), **`sumι Y : Y ⟶ sumObj Y`** (a stable trivial cofibration,
  **`sumι_mem`**), **`sumMap f g hX := sumSec ≫ inl : X ⟶ sumObj Y`**; **`sumObj_cof`**: `sumObj Y` is cofibrant;
* **`sum_formula`**: for EVERY functor `Φ` to abelian groups sending zero maps to zero, with jointly injective wedge
  collapses on `Φ(Y ⨿ Y)` and `Φ(i)` bijective, `Φ(sumMap f g) x = Φ(sumι)(Φ f x + Φ g x)`;
* the central instance `Φ = π_q ∘ U ∘ L` (`Lo`, `Lm`): `Lfun`, **`Lm_bij_of_WJp`**, **`central_sum_formula`**.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.StepSum

/-- The wedge-to-product map `Y ⨿ Y ⟶ Y × Y`. -/
abbrev wY (Y : SymmetricSpectrum) : Y ⨿ Y ⟶ Y ⨯ Y :=
  coprod.desc (prod.lift (𝟙 Y) (0 : Y ⟶ Y)) (prod.lift (0 : Y ⟶ Y) (𝟙 Y))

/-- The fold map `Y ⨿ Y ⟶ Y`. -/
abbrev fold (Y : SymmetricSpectrum) : Y ⨿ Y ⟶ Y := coprod.desc (𝟙 Y) (𝟙 Y)

/-- The functorial `(J.rlp.llp, J.rlp)` factorization of `wY`. -/
abbrev sumFact (Y : SymmetricSpectrum) : MapFactorizationData J.rlp.llp J.rlp (wY Y) :=
  (functorialFactorizationData J.rlp.llp J.rlp).factorizationData (wY Y)

theorem sumFact_i_WOmega (Y : SymmetricSpectrum) : WOmega (sumFact Y).i :=
  llp_rlp_genJ_le_WOmega _ (sumFact Y).hi

theorem sumFact_r_levelT (Y : SymmetricSpectrum) : genI.rlp (sumFact Y).p :=
  (rlp_genJ_inf_WOmega_eq').le _ ⟨(sumFact Y).hp,
    WOmega.of_precomp _ _ (sumFact_i_WOmega Y) (by rw [(sumFact Y).fac]; exact WOmega_wedge Y Y)⟩

variable {X Y : SymmetricSpectrum} (f g : X ⟶ Y) (hX : genI.rlp.llp (initial.to X))

theorem sumSec_sq : initial.to (sumFact Y).Z ≫ (sumFact Y).p = initial.to X ≫ prod.lift f g :=
  initialIsInitial.hom_ext _ _

/-- **A lift of `(f, g) : X ⟶ Y × Y` through the level trivial fibration `r`.** -/
def sumSec : X ⟶ (sumFact Y).Z :=
  haveI := hX _ (sumFact_r_levelT Y)
  (CommSq.mk (sumSec_sq f g)).lift

theorem sumSec_r : sumSec f g hX ≫ (sumFact Y).p = prod.lift f g := by
  have := hX _ (sumFact_r_levelT Y)
  exact (CommSq.mk (sumSec_sq f g)).fac_right

/-- `sumObj Y := M ⊔_{Y ⨿ Y} Y`. -/
abbrev sumObj (Y : SymmetricSpectrum) : SymmetricSpectrum := pushout (sumFact Y).i (fold Y)

/-- **The stable trivial cofibration `Y ⟶ sumObj Y`.** -/
abbrev sumι (Y : SymmetricSpectrum) : Y ⟶ sumObj Y := pushout.inr (sumFact Y).i (fold Y)

/-- **The rectified sum `f + g : X ⟶ sumObj Y`.** -/
abbrev sumMap : X ⟶ sumObj Y := sumSec f g hX ≫ pushout.inl (sumFact Y).i (fold Y)

theorem sumι_mem (Y : SymmetricSpectrum) : J.rlp.llp (sumι Y) :=
  MorphismProperty.pushout_inr (P := J.rlp.llp) _ _ (sumFact Y).hi

theorem sumι_WOmega (Y : SymmetricSpectrum) : WOmega (sumι Y) := llp_rlp_genJ_le_WOmega _ (sumι_mem Y)

theorem sumObj_cof {Y : SymmetricSpectrum} (hY : genI.rlp.llp (initial.to Y)) :
    genI.rlp.llp (initial.to (sumObj Y)) := by
  have h := genI.rlp.llp.comp_mem _ _ hY (llp_rlp_genJ_le_cof_inf_WOmega _ (sumι_mem Y)).1
  rwa [Subsingleton.elim (initial.to Y ≫ sumι Y) (initial.to (sumObj Y))] at h

/-! ### The sum formula for an arbitrary functor -/

section Formula

variable (Φ : SymmetricSpectrum ⥤ AddCommGrpCat.{0})

lemma ap {A B C : SymmetricSpectrum} (a : A ⟶ B) (b : B ⟶ C) (x : Φ.obj A) :
    Φ.map (a ≫ b) x = Φ.map b (Φ.map a x) := by
  rw [Functor.map_comp]; rfl

include hX in
/-- **The sum formula**: `Φ(f + g) = Φ(ι) ∘ (Φ f + Φ g)`. -/
theorem sum_formula (h0 : ∀ {A B : SymmetricSpectrum}, Φ.map (0 : A ⟶ B) = 0)
    (hcol : Function.Injective (fun z : Φ.obj (Y ⨿ Y) =>
      (Φ.map (coprod.desc (𝟙 Y) (0 : Y ⟶ Y)) z, Φ.map (coprod.desc (0 : Y ⟶ Y) (𝟙 Y)) z)))
    (hi : Function.Bijective (Φ.map (sumFact Y).i)) (x : Φ.obj X) :
    Φ.map (sumMap f g hX) x = Φ.map (sumι Y) (Φ.map f x + Φ.map g x) := by
  let z0 := Φ.map (coprod.inl : Y ⟶ Y ⨿ Y) (Φ.map f x) + Φ.map (coprod.inr : Y ⟶ Y ⨿ Y) (Φ.map g x)
  obtain ⟨z, hz⟩ := hi.2 (Φ.map (sumSec f g hX) x)
  have c1 : (sumFact Y).i ≫ (sumFact Y).p ≫ prod.fst = coprod.desc (𝟙 Y) (0 : Y ⟶ Y) := by
    rw [← Category.assoc, (sumFact Y).fac]; apply coprod.hom_ext <;> simp
  have c2 : (sumFact Y).i ≫ (sumFact Y).p ≫ prod.snd = coprod.desc (0 : Y ⟶ Y) (𝟙 Y) := by
    rw [← Category.assoc, (sumFact Y).fac]; apply coprod.hom_ext <;> simp
  have s1 : sumSec f g hX ≫ (sumFact Y).p ≫ prod.fst = f := by
    rw [← Category.assoc, sumSec_r, prod.lift_fst]
  have s2 : sumSec f g hX ≫ (sumFact Y).p ≫ prod.snd = g := by
    rw [← Category.assoc, sumSec_r, prod.lift_snd]
  have k1 : Φ.map (coprod.desc (𝟙 Y) (0 : Y ⟶ Y)) z = Φ.map f x := by
    rw [← c1, ap, hz, ← ap, s1]
  have k2 : Φ.map (coprod.desc (0 : Y ⟶ Y) (𝟙 Y)) z = Φ.map g x := by
    rw [← c2, ap, hz, ← ap, s2]
  have k1' : Φ.map (coprod.desc (𝟙 Y) (0 : Y ⟶ Y)) z0 = Φ.map f x := by
    simp only [z0, map_add]
    rw [← ap Φ coprod.inl _ (Φ.map f x), ← ap Φ coprod.inr _ (Φ.map g x), coprod.inl_desc, coprod.inr_desc,
      CategoryTheory.Functor.map_id, h0]
    simp
  have k2' : Φ.map (coprod.desc (0 : Y ⟶ Y) (𝟙 Y)) z0 = Φ.map g x := by
    simp only [z0, map_add]
    rw [← ap Φ coprod.inl _ (Φ.map f x), ← ap Φ coprod.inr _ (Φ.map g x), coprod.inl_desc, coprod.inr_desc,
      CategoryTheory.Functor.map_id, h0]
    simp
  have hzz : z = z0 := hcol (Prod.ext (k1.trans k1'.symm) (k2.trans k2'.symm))
  rw [ap, ← hz, hzz, ← ap, pushout.condition, ap]
  congr 1
  simp only [z0, map_add]
  rw [← ap Φ coprod.inl _ (Φ.map f x), ← ap Φ coprod.inr _ (Φ.map g x), coprod.inl_desc, coprod.inr_desc,
    CategoryTheory.Functor.map_id]
  rfl

end Formula

/-! ### The central instance `π_q ∘ U ∘ L` -/

variable (p : ℕ) [Fact p.Prime]

/-- The functorial central replacement as a functor. -/
def Lfun : SymmetricSpectrum ⥤ SymmetricSpectrum where
  obj := Lo p
  map := Lm p
  map_id := Lm_id p
  map_comp := Lm_comp p

/-- **The central replacement inverts `p`-local equivalences on homotopy groups.** -/
theorem Lm_bij_of_WJp {A B : SymmetricSpectrum} (h : A ⟶ B) (hh : WJp p h) (q : ℤ) :
    Function.Bijective ((piSeq q).map (Lm p h)) := by
  have hL : WJp p (Lm p h) := (WJp p).of_precomp _ _ (jo_WJp p A) (by
    rw [jo_nat]; exact (WJp p).comp_mem _ _ hh (jo_WJp p B))
  exact (ConcreteCategory.isIso_iff_bijective _).1
    ((WJp_iff_piSeq_of_rlp_terminal p _ (Lo_fib p A) (Lo_fib p B)).1 hL q)

include hX in
/-- **The central sum formula**: `π_q(U L(f + g)) = π_q(U L ι) ∘ (π_q(U L f) + π_q(U L g))`. -/
theorem central_sum_formula (q : ℤ) (x : (piSeq q).obj (Lo p X)) :
    (piSeq q).map (Lm p (sumMap f g hX)) x =
      (piSeq q).map (Lm p (sumι Y)) ((piSeq q).map (Lm p f) x + (piSeq q).map (Lm p g) x) :=
  sum_formula f g hX (Lfun p ⋙ piSeq q) (fun {_A _B} => piSeq_Lm_zero p q) (bij_coprod p Y Y q).1
    (Lm_bij_of_WJp p _ (WOmega_le_WJp p _ (sumFact_i_WOmega Y)) q) x

end StableAdams.AlgebraicPermutativeCategories.RankLocal.StepSum
