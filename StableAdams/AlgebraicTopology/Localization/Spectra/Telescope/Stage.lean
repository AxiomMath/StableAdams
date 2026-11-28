module

public import StableAdams.AlgebraicTopology.Localization.Spectra.Telescope.SumFormula
public import StableAdams.AlgebraicTopology.Localization.Spectra.Telescope.LocalizedModule
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict prime-to-`p` telescope of a cofibrant symmetric spectrum

For a cofibrant `Y`, iterate the strict multiplication with the multipliers `tm p k`:

* `stage p hY k` (cofibrant stages, `stage 0 = Y`), the transitions **`tr`** (multiplication by `tm p k`) and the
  stable comparisons `cmp`; the sequence **`Q p hY : ℕ ⥤ SymmetricSpectrum`**;
* **`Q_map_WJp`**: every transition is a `p`-local equivalence (`mulData_m_WJp`);
* **`tr_stable`**: on the true stable groups `π_q ∘ U ∘ jRep`, `tr = tm p k • cmp` (`mulData_stable`);
* `A p hY q := Q ⋙ jRep ⋙ π_q`, the stage identifications **`eqv`** with `π_q(U jRep Y)` and **`he`**: under them each
  transition of `A` is multiplication by `tm p k`, the hypothesis of `tel_isLocalizedModule`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.TelStage

open MulStep StableSum TelAlg

variable (p : ℕ) [Fact p.Prime] {Y : SymmetricSpectrum} (hY : genI.rlp.llp (initial.to Y))

/-- The cofibrant stages of the telescope. -/
def stage : ℕ → Σ' Z : SymmetricSpectrum, genI.rlp.llp (initial.to Z)
  | 0 => ⟨Y, hY⟩
  | k + 1 => ⟨(mulData (stage k).2 (tm p k - 1)).Y, (mulData (stage k).2 (tm p k - 1)).hY⟩

/-- **The transition: strict multiplication by `tm p k`.** -/
abbrev tr (k : ℕ) : (stage p hY k).1 ⟶ (stage p hY (k + 1)).1 := (mulData (stage p hY k).2 (tm p k - 1)).m

/-- The stable comparison. -/
abbrev cmp (k : ℕ) : (stage p hY k).1 ⟶ (stage p hY (k + 1)).1 := (mulData (stage p hY k).2 (tm p k - 1)).ι

/-- **The telescope sequence.** -/
abbrev Q : ℕ ⥤ SymmetricSpectrum := Functor.ofSequence (tr p hY)

theorem tm_sub (k : ℕ) : tm p k - 1 + 1 = tm p k := Nat.sub_add_cancel (tm_pos p k)

theorem tr_WJp (k : ℕ) : WJp p (tr p hY k) :=
  mulData_m_WJp _ p _ (by rw [tm_sub]; exact tm_coprime p k)

/-- **Every transition of the telescope is a `p`-local equivalence.** -/
theorem Q_map_WJp (n : ℕ) : WJp p ((Q p hY).map (homOfLE (Nat.le_succ n))) := by
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact tr_WJp p hY n

omit [Fact p.Prime] in
theorem cmp_WOmega (k : ℕ) : WOmega (cmp p hY k) := mulData_ι_WOmega _ _

/-- **The stable action of a transition.** -/
theorem tr_stable (q : ℤ) (k : ℕ) (x : (piSeq q).obj (jRep.obj (stage p hY k).1)) :
    (piSeq q).map (jRep.map (tr p hY k)) x = tm p k • (piSeq q).map (jRep.map (cmp p hY k)) x := by
  have := mulData_stable (stage p hY k).2 q (tm p k - 1) x
  rwa [tm_sub] at this

/-- The true stable groups of the telescope. -/
abbrev A (q : ℤ) : ℕ ⥤ AddCommGrpCat.{0} := Q p hY ⋙ jRep ⋙ piSeq q

/-- The stage identifications with `π_q(U jRep Y)`. -/
def eqv (q : ℤ) : ∀ k, (piSeq q).obj (jRep.obj Y) ≃+ (A p hY q).obj k
  | 0 => AddEquiv.refl _
  | k + 1 => (eqv q k).trans (AddEquiv.ofBijective ((piSeq q).map (jRep.map (cmp p hY k))).hom
      (jbij_of_WOmega _ (cmp_WOmega p hY k) q))

omit [Fact p.Prime] in
theorem eqv_succ (q : ℤ) (k : ℕ) (x : (piSeq q).obj (jRep.obj Y)) :
    eqv p hY q (k + 1) x = (piSeq q).map (jRep.map (cmp p hY k)) (eqv p hY q k x) := rfl

/-- **Each transition of the true-group telescope is multiplication by `tm p k`.** -/
theorem he (q : ℤ) (k : ℕ) (x : (piSeq q).obj (jRep.obj Y)) :
    (A p hY q).map (homOfLE (Nat.le_succ k)) (eqv p hY q k x) = eqv p hY q (k + 1) (tm p k • x) := by
  change (piSeq q).map (jRep.map ((Q p hY).map (homOfLE (Nat.le_succ k)))) (eqv p hY q k x) = _
  rw [Functor.ofSequence_map_homOfLE_succ]
  refine (tr_stable p hY q k (eqv p hY q k x)).trans ?_
  rw [eqv_succ, map_nsmul]
  exact (map_nsmul _ _ _).symm

end StableAdams.AlgebraicPermutativeCategories.RankLocal.TelStage
