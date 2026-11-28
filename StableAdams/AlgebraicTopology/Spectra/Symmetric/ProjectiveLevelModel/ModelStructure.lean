module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.LiftingProperty
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelFormulaNaturality
import StableAdams.CategoryTheory.MorphismProperty.LlpInverseImage
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.DisjointBasepoint.SmashWeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The projective level model structure on symmetric spectra

Model: `SymmetricSpectrum =
Mod SymmetricSequence.{0} sphere` (adapted from Tau Ceti), universe zero.

Level classes: a map `f` is a *level weak equivalence* (`levelW`), *level fibration*
(`levelF`), *level trivial fibration* (`levelT`) or *level monomorphism* (`levelMono`) if for every
`n : ℕ` the underlying simplicial map `lev n f` of `f_n` is a Kan–Quillen weak equivalence
(`StableAdams.GammaSpaceHomotopyTheory.SSetW`), a Kan fibration (`J.rlp`), lifts against all boundary inclusions (`I.rlp`), or
is a monomorphism.

* `rlp_genI_iff`, `rlp_genJ0_iff`: `I`-injectives are the level trivial fibrations, `J₀`-injectives
  the level fibrations (adjunction `F_n ⊣ ev_n` and `(-)₊ ⊣ U`).
* `genI_cof_levelMono`: every `I`-cofibration is levelwise monomorphic; `genJ0_cof_levelAnodyne`:
  every `J₀`-cofibration is levelwise anodyne, hence level weak.  Both from the natural level
  formula `(F_k j)_n ≅ (F_k S⁰)_n ∧ j` (`levelFreeArrowIso`), the pointed pushout-product theorem
  (`smash_plus_mono_weak`) and colimit preservation of `ev_n` (`LlpInv.llp_rlp_le`).
* `projLevelModel : ModelCategory SymmetricSpectrum` (a `def`, not a global instance): weak
  equivalences `levelW`, fibrations `levelF`, cofibrations `genI.rlp.llp`.
-/

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp

/-- Level `n` underlying simplicial sets. -/
noncomputable abbrev levF (n : ℕ) : SymmetricSpectrum ⥤ SSet.{0} :=
  evSpectrum n ⋙ Under.forget _

/-- The underlying simplicial map of `f_n`. -/
noncomputable abbrev lev (n : ℕ) {E F : SymmetricSpectrum} (f : E ⟶ F) :
    (levF n).obj E ⟶ (levF n).obj F := (levF n).map f

/-- Level weak equivalences. -/
def levelW : MorphismProperty SymmetricSpectrum :=
  fun _ _ f => ∀ n, SSetW.IsWeakEquivalence (lev n f)

/-- Level (Kan) fibrations. -/
def levelF : MorphismProperty SymmetricSpectrum := fun _ _ f => ∀ n, J.rlp (lev n f)

/-- Level trivial fibrations (`I`-injective at every level). -/
def levelT : MorphismProperty SymmetricSpectrum := fun _ _ f => ∀ n, I.rlp (lev n f)

/-- Level monomorphisms. -/
def levelMono : MorphismProperty SymmetricSpectrum := fun _ _ f => ∀ n, Mono (lev n f)

/-! ### Lifting against free generators -/

lemma arrJ0_eq (p : ℕ × Σ m : ℕ, Fin (m + 2)) :
    arrJ0 p = (freeSpectrum p.1).map (plus.map (SSet.horn.{0} (p.2.1 + 1) p.2.2).ι) := rfl

lemma arrI_eq (p : ℕ × ℕ) : arrI p = (freeSpectrum p.1).map (plus.map (∂Δ[p.2]).ι) := rfl

lemma free_plus_lift_iff (n : ℕ) {K L : SSet.{0}} (j : K ⟶ L) {E F : SymmetricSpectrum}
    (q : E ⟶ F) :
    HasLiftingProperty ((freeSpectrum n).map (plus.map j)) q ↔ HasLiftingProperty j (lev n q) :=
  ((freeSpectrumAdj n).hasLiftingProperty_iff _ _).trans (plus_hasLiftingProperty_iff j _)

/-- **`I`-injectives are the level trivial fibrations.** -/
theorem rlp_genI_iff {E F : SymmetricSpectrum} (q : E ⟶ F) : genI.rlp q ↔ levelT q := by
  constructor
  · intro h n K L j hj
    obtain ⟨m⟩ := hj
    have := h _ (ofHoms.mk (n, m))
    rw [arrI_eq] at this
    exact (free_plus_lift_iff n _ q).1 this
  · intro h K L j hj
    obtain ⟨p⟩ := hj
    rw [arrI_eq]
    exact (free_plus_lift_iff p.1 _ q).2 (h p.1 _ (ofHoms.mk p.2))

/-- **`J₀`-injectives are the level fibrations.** -/
theorem rlp_genJ0_iff {E F : SymmetricSpectrum} (q : E ⟶ F) : genJ0.rlp q ↔ levelF q := by
  constructor
  · intro h n K L j hj
    simp only [J, iSup_iff] at hj
    obtain ⟨m, ⟨a⟩⟩ := hj
    have := h _ (ofHoms.mk (n, ⟨m, a⟩))
    rw [arrJ0_eq] at this
    exact (free_plus_lift_iff n _ q).1 this
  · intro h K L j hj
    obtain ⟨p⟩ := hj
    rw [arrJ0_eq]
    exact (free_plus_lift_iff p.1 _ q).2 (h p.1 _ (by
      simp only [J, iSup_iff]; exact ⟨p.2.1, ⟨p.2.2⟩⟩))

lemma levelT_le_levelF : levelT ≤ levelF := fun _ _ _ h n => KanQuillen.rlp_I_le_rlp_J _ (h n)

/-- **Level trivial fibrations are the level fibrations that are level weak.** -/
theorem levelF_levelW_iff {E F : SymmetricSpectrum} (q : E ⟶ F) :
    (levelF q ∧ levelW q) ↔ levelT q :=
  ⟨fun ⟨hf, hw⟩ n => KanQuillen.keyFacts.trivialFibration_of_fibration _ (hf n) (hw n),
    fun h => ⟨levelT_le_levelF _ h, fun n => KanQuillen.rlp_I_le_weakEquivalences _ (h n)⟩⟩

/-! ### Levels of free cells -/

lemma mono_weak_of_arrowIso {A B A' B' : SSet.{0}} {f : A ⟶ B} {g : A' ⟶ B'}
    (e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk g) :
    (Mono g → Mono f) ∧ (SSetW.IsWeakEquivalence g → SSetW.IsWeakEquivalence f) := by
  have hf : f = e.hom.left ≫ g ≫ e.inv.right := by
    have w : e.hom.left ≫ g = f ≫ e.hom.right := e.hom.w
    calc f = f ≫ (e.hom ≫ e.inv).right := by simp
      _ = _ := by rw [CategoryTheory.Arrow.comp_right, ← Category.assoc, ← w, Category.assoc]
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · rw [hf]
    have : IsIso e.hom.left := inferInstance
    have : IsIso e.inv.right := inferInstance
    infer_instance
  · rw [hf]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp (hg.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- **Levels of free cells**: `(F_k h₊)_n` is a monomorphism, weak if `h` is. -/
theorem level_free_plus (k n : ℕ) {K L : SSet.{0}} (h : K ⟶ L) [Mono h] :
    Mono (lev n ((freeSpectrum k).map (plus.map h))) ∧
      (SSetW.IsWeakEquivalence h → SSetW.IsWeakEquivalence (lev n ((freeSpectrum k).map (plus.map h)))) := by
  have e := (CategoryTheory.Under.forget _).mapArrow.mapIso (levelFreeArrowIso k n (plus.map h))
  have H := mono_weak_of_arrowIso e
  have S := smash_plus_mono_weak (freeLevelObj k n) h
  exact ⟨H.1 S.1, fun hw => H.2 (S.2 hw)⟩

lemma genI_le (n : ℕ) : genI ≤ (MorphismProperty.llp (ptLift I.rlp)).inverseImage (evSpectrum n) := by
  intro _ _ f hf
  obtain ⟨p⟩ := hf
  rw [MorphismProperty.inverseImage_iff, arrI_eq, llp_ptLift_iff, KanQuillen.llp_rlp_I]
  exact (level_free_plus p.1 n _).1

lemma genJ0_le (n : ℕ) :
    genJ0 ≤ (MorphismProperty.llp (ptLift J.rlp)).inverseImage (evSpectrum n) := by
  intro _ _ f hf
  obtain ⟨p⟩ := hf
  rw [MorphismProperty.inverseImage_iff, arrJ0_eq, llp_ptLift_iff]
  have hJ : J.{0} (SSet.horn.{0} (p.2.1 + 1) p.2.2).ι := by
    simp only [J, iSup_iff]; exact ⟨p.2.1, ⟨p.2.2⟩⟩
  have hw : SSetW.IsWeakEquivalence (SSet.horn.{0} (p.2.1 + 1) p.2.2).ι :=
    KanQuillen.anodyneExtensions_le_weakEquivalences _ (le_llp_rlp J _ hJ)
  have H := level_free_plus p.1 n (SSet.horn.{0} (p.2.1 + 1) p.2.2).ι
  exact KanQuillen.trivialCofibrations_le_anodyne KanQuillen.keyFacts _ ⟨H.1, H.2 hw⟩

/-- **Every `I`-cofibration is levelwise monomorphic.** -/
theorem genI_cof_levelMono : genI.rlp.llp ≤ levelMono := by
  intro _ _ f hf n
  have := LlpInv.llp_rlp_le.{0} (evSpectrum n) (ptLift I.rlp) genI (genI_le n) _ hf
  change MorphismProperty.llp (ptLift I.rlp) ((evSpectrum n).map f) at this
  rw [llp_ptLift_iff, KanQuillen.llp_rlp_I] at this
  exact this

/-- **Every `J₀`-cofibration is levelwise anodyne.** -/
theorem genJ0_cof_levelAnodyne {E F : SymmetricSpectrum} (f : E ⟶ F) (hf : genJ0.rlp.llp f)
    (n : ℕ) : anodyneExtensions (lev n f) := by
  have := LlpInv.llp_rlp_le.{0} (evSpectrum n) (ptLift J.rlp) genJ0 (genJ0_le n) _ hf
  change MorphismProperty.llp (ptLift J.rlp) ((evSpectrum n).map f) at this
  rw [llp_ptLift_iff] at this
  exact this

theorem genJ0_cof_levelW : genJ0.rlp.llp ≤ levelW := fun _ _ f hf n =>
  KanQuillen.anodyneExtensions_le_weakEquivalences _ (genJ0_cof_levelAnodyne f hf n)

theorem genJ0_cof_le_genI_cof : genJ0.rlp.llp ≤ genI.rlp.llp := by
  apply antitone_llp
  intro _ _ q hq
  rw [rlp_genJ0_iff]
  exact levelT_le_levelF _ ((rlp_genI_iff q).1 hq)

/-! ### Closure properties of the level classes -/

lemma lev_comp (n : ℕ) {E F G : SymmetricSpectrum} (f : E ⟶ F) (g : F ⟶ G) :
    lev n (f ≫ g) = lev n f ≫ lev n g := (levF n).map_comp f g

instance : levelW.IsMultiplicative where
  id_mem E n := by
    change SSetW.IsWeakEquivalence ((levF n).map (𝟙 E))
    rw [CategoryTheory.Functor.map_id]
    exact SSetW.isWeakEquivalence_id _
  comp_mem f g hf hg n := by
    rw [lev_comp]
    exact (hf n).comp (hg n)

instance : levelW.HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg n :=
    SSetW.IsWeakEquivalence.of_comp_left (hg n) (by rw [← lev_comp]; exact hfg n)
  of_precomp f g hf hfg n :=
    SSetW.IsWeakEquivalence.of_comp_right (hf n) (by rw [← lev_comp]; exact hfg n)

instance : levelW.IsStableUnderRetracts where
  of_retract {X Y X' Y'} {f f'} h hf n :=
    SSetW.weakEquivalences.of_retract (h.map (levF n)) (hf n)

instance : levelF.IsStableUnderRetracts where
  of_retract {X Y X' Y'} {f f'} h hf n := J.rlp.of_retract (h.map (levF n)) (hf n)

/-! ### The model structure -/

/-- Level weak equivalences (local instance for `projLevelModel`). -/
@[instance_reducible]
def projW : CategoryWithWeakEquivalences SymmetricSpectrum := ⟨levelW⟩

/-- Level fibrations (local instance for `projLevelModel`). -/
@[instance_reducible]
def projF : CategoryWithFibrations SymmetricSpectrum := ⟨levelF⟩

/-- `I`-cofibrations (local instance for `projLevelModel`). -/
@[instance_reducible]
def projC : CategoryWithCofibrations SymmetricSpectrum := ⟨genI.rlp.llp⟩

section

attribute [local instance] projW projF projC

lemma weakEquivalences_eq : weakEquivalences SymmetricSpectrum = levelW := rfl
lemma fibrations_eq : fibrations SymmetricSpectrum = levelF := rfl
lemma cofibrations_eq : cofibrations SymmetricSpectrum = genI.rlp.llp := rfl

lemma genJ0_cof_le_trivCof : genJ0.rlp.llp ≤ trivialCofibrations SymmetricSpectrum :=
  fun _ _ i hi => ⟨genJ0_cof_le_genI_cof _ hi, genJ0_cof_levelW _ hi⟩

/-- **Trivial cofibrations are exactly the `J₀`-cofibrations** (retract argument). -/
theorem trivCof_eq : trivialCofibrations SymmetricSpectrum = genJ0.rlp.llp := by
  refine le_antisymm ?_ genJ0_cof_le_trivCof
  intro X Y i ⟨hc, hw⟩
  let h := factorizationData genJ0.rlp.llp genJ0.rlp i
  have hpw : levelW h.p :=
    levelW.of_precomp _ _ (genJ0_cof_levelW _ h.hi) (by rw [h.fac]; exact hw)
  have hpT : genI.rlp h.p := (rlp_genI_iff _).2 ((levelF_levelW_iff _).1 ⟨(rlp_genJ0_iff _).1 h.hp, hpw⟩)
  have := hc _ hpT
  exact genJ0.rlp.llp.of_retract (RetractArrow.ofLeftLiftingProperty h.fac) h.hi

/-- **Trivial fibrations are exactly the `I`-injectives.** -/
theorem trivFib_iff {X Y : SymmetricSpectrum} (p : X ⟶ Y) :
    trivialFibrations SymmetricSpectrum p ↔ genI.rlp p :=
  (levelF_levelW_iff p).trans (rlp_genI_iff p).symm

instance : HasFunctorialFactorization (cofibrations SymmetricSpectrum)
    (trivialFibrations SymmetricSpectrum) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData genI.rlp.llp genI.rlp).ofLE le_rfl
      (fun _ _ p hp => (trivFib_iff p).2 hp)⟩

instance : HasFunctorialFactorization (trivialCofibrations SymmetricSpectrum)
    (fibrations SymmetricSpectrum) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData genJ0.rlp.llp genJ0.rlp).ofLE genJ0_cof_le_trivCof
      (fun _ _ p hp => (rlp_genJ0_iff p).1 hp)⟩

/-- **The projective level model structure** on symmetric spectra. -/
@[instance_reducible]
noncomputable def projLevelModel : ModelCategory SymmetricSpectrum where
  categoryWithFibrations := projF
  categoryWithCofibrations := projC
  categoryWithWeakEquivalences := projW
  cm2 := inferInstanceAs levelW.HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs levelW.IsStableUnderRetracts
  cm3b := inferInstanceAs levelF.IsStableUnderRetracts
  cm3c := inferInstanceAs (genI.rlp.llp).IsStableUnderRetracts
  cm4a i p _ _ hp := by
    have hi : genJ0.rlp.llp i := trivCof_eq ▸ ⟨Cofibration.mem, WeakEquivalence.mem⟩
    exact hi _ ((rlp_genJ0_iff p).2 hp.mem)
  cm4b i p hi _ _ := by
    have hp : genI.rlp p := (trivFib_iff p).1 ⟨Fibration.mem, WeakEquivalence.mem⟩
    exact hi.mem _ hp

end

end StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
