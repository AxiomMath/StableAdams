module

public import StableAdams.AlgebraicTopology.Localization.Spectra.Telescope.Multiplication
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Binary
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.NaiveStableGroups
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable instance of the rectified sum: true stable homotopy groups

`π_q ∘ U` does not invert stable trivial cofibrations of non-semistable symmetric spectra; the true stable groups are
those of the functorial `J`-fibrant replacement `jRep` (unit `jRepη ∈ J.rlp.llp`, `J`-fibrant targets).

* **`piSeq_bij_of_WOmega_fib`**: a `W_Ω` map between `J`-fibrant spectra is bijective on every `π_q(U -)`
  (`levelW_of_WOmega_of_rlp_terminal`, `levelW_iff_piSeq_of_isOmegaSpectrum`); **`jbij_of_WOmega`**: `π_q(U jRep f)`
  is bijective for every `f ∈ W_Ω`;
* `jpiSeq_zero`, `exists_ext_J`, `prod_fib_J`, `piSeq_eq_of_ext_J` and **`bij_coprod_J`**: the `J` analogues of
  `piSeq_Lm_zero`, `exists_ext`, `prod_fib`, `piSeq_eq_of_ext`, `bij_coprod`;
* **`stable_sum_formula`**: `π_q(U jRep(f + g)) = π_q(U jRep ι) ∘ (π_q(U jRep f) + π_q(U jRep g))` (`sum_formula`);
* **`mulData_stable`**: for the strict multiplication, `π_q(U jRep m) = (k + 1) • π_q(U jRep ι)`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.StableSum

open StepSum MulStep

/-- **A `W_Ω` map between `J`-fibrant spectra is bijective on the naive groups.** -/
theorem piSeq_bij_of_WOmega_fib {E B : SymmetricSpectrum} (f : E ⟶ B) (hw : WOmega f)
    (hE : J.rlp (terminal.from E)) (hB : J.rlp (terminal.from B)) (q : ℤ) :
    Function.Bijective ((piSeq q).map f) :=
  (ConcreteCategory.isIso_iff_bijective _).1
    ((levelW_iff_piSeq_of_isOmegaSpectrum ((rlp_genJ_terminal_iff_omega E).1 hE).2
      ((rlp_genJ_terminal_iff_omega B).1 hB).2 f).1 (levelW_of_WOmega_of_rlp_terminal f hw hE hB) q)

theorem jη_nat {X Y : SymmetricSpectrum} (f : X ⟶ Y) : jRepη.app X ≫ jRep.map f = f ≫ jRepη.app Y :=
  (jRepη.naturality f).symm

theorem jη_WOmega (X : SymmetricSpectrum) : WOmega (jRepη.app X) := llp_rlp_genJ_le_WOmega _ (jRepη_llp X)

theorem jRep_map_WOmega {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : WOmega f) : WOmega (jRep.map f) :=
  WOmega.of_precomp _ _ (jη_WOmega X) (by rw [jη_nat]; exact WOmega.comp_mem _ _ hf (jη_WOmega Y))

/-- **The true stable groups invert stable equivalences.** -/
theorem jbij_of_WOmega {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : WOmega f) (q : ℤ) :
    Function.Bijective ((piSeq q).map (jRep.map f)) :=
  piSeq_bij_of_WOmega_fib _ (jRep_map_WOmega f hf) (jRep_rlp X) (jRep_rlp Y) q

theorem top_fib : J.rlp (terminal.from (⊤_ SymmetricSpectrum)) := by
  rw [show terminal.from (⊤_ SymmetricSpectrum) = 𝟙 _ from terminalIsTerminal.hom_ext _ _]
  exact J.rlp.id_mem _

theorem isZero_jpiSeq_top (q : ℤ) : IsZero ((piSeq q).obj (jRep.obj (⊤_ SymmetricSpectrum))) := by
  have hb := piSeq_bij_of_WOmega_fib _ (jη_WOmega (⊤_ SymmetricSpectrum)) top_fib (jRep_rlp _) q
  have h0 : IsZero ((piSeq q).obj (⊤_ SymmetricSpectrum)) :=
    StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.isZero_stableHomotopyGroup_of_isZero (isZero_forgetSeq_terminal terminalIsTerminal) q
  have hs := (AddCommGrpCat.isZero_iff_subsingleton).1 h0
  refine (AddCommGrpCat.isZero_iff_subsingleton).2 ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := hb.2 a
  obtain ⟨b, rfl⟩ := hb.2 b
  exact congrArg _ (@Subsingleton.elim _ hs a b)

theorem jpiSeq_zero (q : ℤ) {X Y : SymmetricSpectrum} : (piSeq q).map (jRep.map (0 : X ⟶ Y)) = 0 := by
  rw [show (0 : X ⟶ Y) = (0 : X ⟶ ⊤_ SymmetricSpectrum) ≫ (0 : ⊤_ SymmetricSpectrum ⟶ Y) from (comp_zero).symm,
    Functor.map_comp, Functor.map_comp, (isZero_jpiSeq_top q).eq_zero_of_src ((piSeq q).map (jRep.map _)),
    comp_zero]

theorem fib_of_comp_J {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : J.rlp f) (hY : J.rlp (terminal.from Y)) :
    J.rlp (terminal.from X) := by
  have h := J.rlp.comp_mem _ _ hf hY
  rwa [Subsingleton.elim (f ≫ terminal.from Y) (terminal.from X)] at h

theorem prod_fib_J {X Y : SymmetricSpectrum} (hX : J.rlp (terminal.from X)) (hY : J.rlp (terminal.from Y)) :
    J.rlp (terminal.from (X ⨯ Y)) :=
  fib_of_comp_J prod.snd (J.rlp.of_isPullback (IsPullback.of_hasBinaryProduct' X Y) hX) hY

theorem exists_ext_J {A B T : SymmetricSpectrum} (i : A ⟶ B) (hi : J.rlp.llp i)
    (hT : J.rlp (terminal.from T)) (g : A ⟶ T) : ∃ h : B ⟶ T, i ≫ h = g := by
  have := hi _ hT
  have sq : CommSq g i (terminal.from T) (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **Extensions along a `J`-trivial cofibration into a `J`-fibrant target agree on homotopy groups.** -/
theorem piSeq_eq_of_ext_J {A B T : SymmetricSpectrum} (i : A ⟶ B) (hi : J.rlp.llp i)
    (hT : J.rlp (terminal.from T)) (g g' : B ⟶ T) (h : i ≫ g = i ≫ g') (q : ℤ) :
    (piSeq q).map g = (piSeq q).map g' := by
  let F := (functorialFactorizationData J.rlp.llp J.rlp).factorizationData (prod.lift (𝟙 T) (𝟙 T))
  have hP : J.rlp (terminal.from F.Z) := fib_of_comp_J F.p F.hp (prod_fib_J hT hT)
  have hci : IsIso ((piSeq q).map F.i) := (ConcreteCategory.isIso_iff_bijective _).2
    (piSeq_bij_of_WOmega_fib F.i (llp_rlp_genJ_le_WOmega _ F.hi) hT hP q)
  have := hi _ F.hp
  have sq : CommSq (i ≫ g ≫ F.i) i F.p (prod.lift g g') := ⟨by
    rw [Category.assoc, Category.assoc, F.fac]
    apply prod.hom_ext
    · simp
    · simp [h]⟩
  obtain ⟨H, hH⟩ : ∃ H : B ⟶ F.Z, H ≫ F.p = prod.lift g g' := ⟨sq.lift, sq.fac_right⟩
  have e0 : g = H ≫ F.p ≫ prod.fst := by rw [← Category.assoc, hH]; simp
  have e1 : g' = H ≫ F.p ≫ prod.snd := by rw [← Category.assoc, hH]; simp
  have c0 : F.i ≫ F.p ≫ prod.fst = 𝟙 T := by rw [← Category.assoc, F.fac]; simp
  have c1 : F.i ≫ F.p ≫ prod.snd = 𝟙 T := by rw [← Category.assoc, F.fac]; simp
  have hh : (piSeq q).map (F.p ≫ prod.fst) = (piSeq q).map (F.p ≫ prod.snd) := by
    rw [← cancel_epi ((piSeq q).map F.i), ← Functor.map_comp, ← Functor.map_comp, c0, c1]
  rw [e0, e1, Functor.map_comp, hh, ← Functor.map_comp]

/-- **The wedge collapses are jointly bijective on the true stable groups.** -/
theorem bij_coprod_J (A B : SymmetricSpectrum) (q : ℤ) :
    Function.Bijective (fun x : (piSeq q).obj (jRep.obj (A ⨿ B)) =>
      ((piSeq q).map (jRep.map (coprod.desc (𝟙 A) (0 : B ⟶ A))) x,
        (piSeq q).map (jRep.map (coprod.desc (0 : A ⟶ B) (𝟙 B))) x)) := by
  let w := coprod.desc (prod.lift (𝟙 (jRep.obj A)) (0 : jRep.obj A ⟶ jRep.obj B))
    (prod.lift (0 : jRep.obj B ⟶ jRep.obj A) (𝟙 (jRep.obj B)))
  let κ := coprod.map (jRepη.app A) (jRepη.app B) ≫ w
  have hmap : J.rlp.llp (coprod.map (jRepη.app A) (jRepη.app B)) :=
    J.rlp.llp.colimMap _ (fun j => by rcases j with ⟨⟨⟩⟩ <;> [exact jRepη_llp A; exact jRepη_llp B])
  have hκ : WOmega κ := WOmega.comp_mem _ _ (llp_rlp_genJ_le_WOmega _ hmap) (WOmega_wedge _ _)
  have hF := prod_fib_J (jRep_rlp A) (jRep_rlp B)
  obtain ⟨ρ, hρ⟩ := exists_ext_J (jRepη.app (A ⨿ B)) (jRepη_llp _) hF κ
  have hρW : WOmega ρ := WOmega.of_precomp _ _ (jη_WOmega _) (by rw [hρ]; exact hκ)
  have hρI := piSeq_bij_of_WOmega_fib ρ hρW (jRep_rlp _) hF q
  have hPr := StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.bijective_stableHomotopyGroupMap_prod (forgetSeq_isLimit_prod (jRep.obj A) (jRep.obj B)) q
  have e1 : (piSeq q).map (ρ ≫ prod.fst) = (piSeq q).map (jRep.map (coprod.desc (𝟙 A) (0 : B ⟶ A))) := by
    refine piSeq_eq_of_ext_J (jRepη.app (A ⨿ B)) (jRepη_llp _) (jRep_rlp A) _ _ ?_ q
    rw [← Category.assoc, hρ, jη_nat]
    apply coprod.hom_ext
    · simp only [κ, w, coprod.map_desc, coprod.inl_desc_assoc, Category.assoc, prod.lift_fst,
        Category.comp_id, Category.id_comp]
    · simp only [κ, w, coprod.map_desc, coprod.inr_desc_assoc, Category.assoc, prod.lift_fst,
        comp_zero, zero_comp]
  have e2 : (piSeq q).map (ρ ≫ prod.snd) = (piSeq q).map (jRep.map (coprod.desc (0 : A ⟶ B) (𝟙 B))) := by
    refine piSeq_eq_of_ext_J (jRepη.app (A ⨿ B)) (jRepη_llp _) (jRep_rlp B) _ _ ?_ q
    rw [← Category.assoc, hρ, jη_nat]
    apply coprod.hom_ext
    · simp only [κ, w, coprod.map_desc, coprod.inl_desc_assoc, Category.assoc, prod.lift_snd,
        comp_zero, zero_comp]
    · simp only [κ, w, coprod.map_desc, coprod.inr_desc_assoc, Category.assoc, prod.lift_snd,
        Category.comp_id, Category.id_comp]
  have key : (fun x : (piSeq q).obj (jRep.obj (A ⨿ B)) =>
      ((piSeq q).map (jRep.map (coprod.desc (𝟙 A) (0 : B ⟶ A))) x,
        (piSeq q).map (jRep.map (coprod.desc (0 : A ⟶ B) (𝟙 B))) x)) =
      (fun y => ((piSeq q).map (prod.fst : jRep.obj A ⨯ jRep.obj B ⟶ _) y,
        (piSeq q).map (prod.snd : jRep.obj A ⨯ jRep.obj B ⟶ _) y)) ∘ (piSeq q).map ρ := by
    funext x
    rw [← e1, ← e2, Functor.map_comp, Functor.map_comp]
    rfl
  rw [key]
  exact hPr.comp hρI

variable {X Y : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X))

include hX in
/-- **The stable sum formula.** -/
theorem stable_sum_formula (f g : X ⟶ Y) (q : ℤ) (x : (piSeq q).obj (jRep.obj X)) :
    (piSeq q).map (jRep.map (sumMap f g hX)) x =
      (piSeq q).map (jRep.map (sumι Y)) ((piSeq q).map (jRep.map f) x + (piSeq q).map (jRep.map g) x) :=
  sum_formula f g hX (jRep ⋙ piSeq q) (fun {_A _B} => jpiSeq_zero q) (bij_coprod_J Y Y q).1
    (jbij_of_WOmega _ (sumFact_i_WOmega Y) q) x

/-- **The stable action of the strict multiplication**: `π_q(U jRep m) = (k + 1) • π_q(U jRep ι)`. -/
theorem mulData_stable (q : ℤ) : ∀ (k : ℕ) (x : (piSeq q).obj (jRep.obj X)),
    (piSeq q).map (jRep.map (mulData hX k).m) x = (k + 1) • (piSeq q).map (jRep.map (mulData hX k).ι) x
  | 0, x => (one_smul ℕ _).symm
  | k + 1, x => by
    change (piSeq q).map (jRep.map (sumMap (mulData hX k).m (mulData hX k).ι hX)) x =
      (k + 1 + 1) • (piSeq q).map (jRep.map ((mulData hX k).ι ≫ sumι (mulData hX k).Y)) x
    rw [stable_sum_formula hX, mulData_stable q k x, Functor.map_comp, Functor.map_comp,
      ConcreteCategory.comp_apply, ← succ_nsmul, map_nsmul]

end StableAdams.AlgebraicPermutativeCategories.RankLocal.StableSum
