module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.CoordinateLift
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.FibrantObjects
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Elementwise mapping-complex calculus for sequential spectra

* `zmap`: the zero map of spectra.
* `preE`, `postE`, `compE`: precomposition, postcomposition and composition on the simplices of
  the mapping complexes `mapSSet`, with their compatibilities (`preE_compE`, `compE_postE`,
  `postE_compE`, `preE_id`, `postE_id`).
* `cst_kan`, `kan_tensor`: constant simplicial sets are Kan complexes, and binary products of Kan
  complexes are Kan.
* `mapSSet_zero_subsingleton`: every simplex set of `Map(0, Y)` is a subsingleton.
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite SimplicialCategory MorphismProperty Simplicial
  MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTrivialFibration.LiftCat

open StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTrivialFibration.Coord Spectrum

attribute [local instance] Cbf.enriched

/-! ### Zero maps -/

/-- The zero map of spectra. -/
abbrev zmap (X Y : SpQ.{u}) : X ⟶ Y := Spectrum.toZero X ≫ Spectrum.fromZero Y

/-! ### Elementwise mapping-complex calculus -/

section Calc

variable {X Y Z W : SpQ.{u}} {m : SimplexCategoryᵒᵖ}

/-- Precomposition on simplices. -/
abbrev preE (h : X ⟶ Y) (φ : (mapSSet Y Z).obj m) : (mapSSet X Z).obj m := (mapSSetMapLeft h).app m φ

/-- Postcomposition on simplices. -/
abbrev postE (h : Y ⟶ Z) (φ : (mapSSet X Y).obj m) : (mapSSet X Z).obj m := (mapSSetMapRight h).app m φ

/-- Composition on simplices. -/
abbrev compE (φ : (mapSSet X Y).obj m) (ψ : (mapSSet Y Z).obj m) : (mapSSet X Z).obj m :=
  (Spectrum.comp X Y Z).app m (φ, ψ)

lemma preE_compE (h : W ⟶ X) (φ : (mapSSet X Y).obj m) (ψ : (mapSSet Y Z).obj m) :
    preE h (compE φ ψ) = compE (preE h φ) ψ := rfl

lemma compE_postE (h : Y ⟶ W) (φ : (mapSSet X Y).obj m) (ψ : (mapSSet W Z).obj m) :
    compE (postE h φ) ψ = compE φ (preE h ψ) := rfl

lemma postE_compE (h : Z ⟶ W) (φ : (mapSSet X Y).obj m) (ψ : (mapSSet Y Z).obj m) :
    postE h (compE φ ψ) = compE φ (postE h ψ) := rfl

end Calc

attribute [local instance] stableModelCategory stableSimplicialCategory

/-! ### Constant simplicial sets and products of Kan complexes -/

open SSet in
/-- **Constant simplicial sets are Kan complexes.** -/
theorem cst_kan (T : Type u) : KanComplex (StableAdams.SectionedFibrationClassification.CoCart.cst T) := by
  rw [StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.kanComplex_iff_rlp]
  intro A B ι hι
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  constructor
  intro h b sq
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := ⟨if i = 0 then 1 else 0, by
    split_ifs with hi
    · rw [hi]; exact Fin.zero_ne_one.symm
    · exact Ne.symm hi⟩
  let vi : (Λ[n + 1, i] : SSet.{u}).obj (op ⦋0⦌) :=
    ⟨stdSimplex.obj₀Equiv.symm i, (mem_horn_iff_notMem_range _ _).2
      ⟨j₀, hj₀, fun ⟨t, ht⟩ => hj₀ (by rw [← ht]; rfl)⟩⟩
  let L : (Δ[n + 1] : SSet.{u}) ⟶ StableAdams.SectionedFibrationClassification.CoCart.cst T :=
    { app := fun _ => ↾fun _ => h.app (op ⦋0⦌) vi, naturality := fun _ _ _ => rfl }
  refine ⟨⟨⟨L, ?_, terminal.hom_ext _ _⟩⟩⟩
  apply horn.hom_ext
  intro j hj
  change h.app (op ⦋0⦌) vi = h.app _ (horn.face i j hj)
  obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq (x := i) (y := j) (Ne.symm hj)
  have e : (Λ[n + 1, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op (horn.face i j hj) = vi := by
    apply Subtype.ext
    ext t
    exact congrArg Fin.val hv
  rw [← e]
  exact NatTrans.naturality_apply h (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op (horn.face i j hj)

/-- Binary products of Kan complexes are Kan. -/
theorem kan_tensor (X Y : SSet.{u}) (hX : SSet.KanComplex X) (hY : SSet.KanComplex Y) :
    SSet.KanComplex (X ⊗ Y) := by
  rw [StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.kanComplex_iff_rlp] at hX hY ⊢
  intro A B ι hι
  constructor
  intro h b sq
  have hX' := hX ι hι
  have hY' := hY ι hι
  obtain ⟨⟨⟨l1, f1, -⟩⟩⟩ := hX'.sq_hasLift (CommSq.mk (terminal.hom_ext (h ≫ fst X Y ≫ terminal.from X)
    (ι ≫ terminal.from B)) : CommSq (h ≫ fst X Y) ι (terminal.from X) (terminal.from B))
  obtain ⟨⟨⟨l2, f2, -⟩⟩⟩ := hY'.sq_hasLift (CommSq.mk (terminal.hom_ext (h ≫ snd X Y ≫ terminal.from Y)
    (ι ≫ terminal.from B)) : CommSq (h ≫ snd X Y) ι (terminal.from Y) (terminal.from B))
  refine ⟨⟨⟨lift l1 l2, ?_, terminal.hom_ext _ _⟩⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, f1]
  · rw [Category.assoc, lift_snd, f2]

/-! ### Maps out of the zero spectrum -/

/-- Maps out of the zero spectrum: every simplex set of `Map(0, Y)` is a singleton. -/
instance mapSSet_zero_subsingleton (Y : Spectrum.{u}) (m : SimplexCategoryᵒᵖ) :
    Subsingleton ((mapSSet zQ.{u} Y).obj m) := by
  constructor
  intro φ ψ
  apply Subtype.ext
  funext n
  apply PtSSet.MapFam.ext
  funext k α
  apply Pointed.Hom.ext
  funext x
  obtain rfl : x = ((PtSSet.pt.{u}).obj k).point := Subsingleton.elim (α := PUnit.{u + 1}) _ _
  exact ((φ.1 n).app k α).map_point.trans ((ψ.1 n).app k α).map_point.symm

lemma preE_id {X Y : SpQ.{u}} {m : SimplexCategoryᵒᵖ} (φ : (mapSSet X Y).obj m) : preE (𝟙 X) φ = φ := rfl

lemma postE_id {X Y : SpQ.{u}} {m : SimplexCategoryᵒᵖ} (φ : (mapSSet X Y).obj m) : postE (𝟙 Y) φ = φ := rfl

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTrivialFibration.LiftCat
