module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.GeneratingWeakMono
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.CountablePresentable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.InjectiveFibration
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A set of representatives of countable spectra; the injective generators

Model: `SymmetricSpectrum =
Mod SymmetricSequence.{0} sphere` (adapted from Tau Ceti), universe zero.

* `SeqData`, `Code`: a symmetric sequence whose levels are simplicial sets on subsets of `ℕ`
  (`KanFill.Carrier ℕ`), with a module structure over the sphere.  `Code : Type` is small.
* `exists_code_iso`: **every countable spectrum is isomorphic to `spOf c` for a code `c`**
  (transport of structure along levelwise carrier isomorphisms).
* `injI` / `injJ`: one arrow for every level monomorphism (resp. level trivial monomorphism)
  between coded spectra.  These are small sets (`IsSmall.{0}`); their `rlp`s lift against every
  level (trivial) monomorphism between countable spectra (`injI_lift`, `injJ_lift`).
* Both admit the small object argument at the regular cardinal `ℵ₁ = succ ℵ₀`
  (countable spectra are `ℵ₁`-presentable, `countableSpectrum_isCardinalPresentable`).
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite MorphismProperty Cardinal

namespace StableAdams.SectionedFibrationClassification.SymSp.Inj

noncomputable section

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet StableAdams.SectionedFibrationClassification.SymSp ProjLevel Sub KanFill StableAdams.GammaSpaceHomotopyTheory
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- A symmetric sequence with levels on carriers in `ℕ`. -/
structure SeqData where
  /-- the levels -/
  X : ℕ → Carrier ℕ
  /-- basepoints -/
  pt : ∀ n, (Δ[0] : SSet.{0}) ⟶ (X n).toSSet
  /-- the symmetric group actions -/
  map : ∀ {a b : FiniteBijection}, (a ⟶ b) → ((X a.len).toSSet ⟶ (X b.len).toSSet)
  map_pt : ∀ {a b : FiniteBijection} (σ : a ⟶ b), pt a.len ≫ map σ = pt b.len
  map_id : ∀ a : FiniteBijection, map (𝟙 a) = 𝟙 _
  map_comp : ∀ {a b c : FiniteBijection} (σ : a ⟶ b) (τ : b ⟶ c), map (σ ≫ τ) = map σ ≫ map τ

/-- The symmetric sequence of a `SeqData`. -/
def SeqData.seq (d : SeqData) : SymmetricSequence.{0} :=
  DayFunctor.mk
    { obj := fun b => Under.mk (d.pt b.len)
      map := fun σ => Under.homMk (d.map σ) (d.map_pt σ)
      map_id := fun a => by
        apply Under.UnderMorphism.ext
        exact d.map_id a
      map_comp := fun σ τ => by
        apply Under.UnderMorphism.ext
        exact d.map_comp σ τ }

/-- **Codes of spectra**: a carrier symmetric sequence with a sphere-module structure. -/
def Code : Type := Σ d : SeqData, ModObj 𝕊 d.seq

/-- The spectrum of a code. -/
def spOf (c : Code) : SymmetricSpectrum :=
  letI := c.2
  ⟨c.1.seq⟩

lemma spOf_countable (c : Code) : IsCountableSpectrum (spOf c) := by
  change _root_.Countable (Σ (m : ℕ) (d : ℕ), ↥((c.1.X m).S d))
  infer_instance

/-! ### Transport of structure -/

lemma size_le_of_countable (E : SymmetricSpectrum) (hE : IsCountableSpectrum E) (n : ℕ) :
    size (Lv E n) ≤ #ℕ := by
  have : _root_.Countable (Σ (m : ℕ) (d : ℕ),
      (E.X.functor.obj (FiniteBijection.mk m)).right _⦋d⦌) := hE
  have : _root_.Countable (Σ d : ℕ, (Lv E n) _⦋d⦌) :=
    Function.Injective.countable (f := fun x : (Σ d : ℕ, (Lv E n) _⦋d⦌) =>
      (⟨n, x⟩ : Σ (m : ℕ) (d : ℕ), (E.X.functor.obj (FiniteBijection.mk m)).right _⦋d⦌))
      (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  rw [Cardinal.mk_nat]
  exact Cardinal.mk_le_aleph0

section generic

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A] (X : C) [ModObj A X]
  {Y : C} (φ : X ≅ Y)

lemma transport_one_gen :
    MonObj.one ▷ Y ≫ (A ◁ φ.inv ≫ ModLim.sm A X ≫ φ.hom) = (λ_ Y).hom := by
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← Category.assoc (MonObj.one ▷ X),
    ModLim.one_sm, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

lemma transport_mul_gen :
    MonObj.mul ▷ Y ≫ (A ◁ φ.inv ≫ ModLim.sm A X ≫ φ.hom) =
      (α_ A A Y).hom ≫ A ◁ (A ◁ φ.inv ≫ ModLim.sm A X ≫ φ.hom) ≫
        (A ◁ φ.inv ≫ ModLim.sm A X ≫ φ.hom) := by
  have key : A ◁ (A ◁ φ.inv ≫ ModLim.sm A X ≫ φ.hom) ≫ A ◁ φ.inv =
      A ◁ A ◁ φ.inv ≫ A ◁ ModLim.sm A X := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, MonoidalCategory.whiskerLeft_comp]
  have key2 := key =≫ (ModLim.sm A X ≫ φ.hom)
  simp only [Category.assoc] at key2
  rw [key2, ← Category.assoc (MonObj.mul ▷ Y), ← whisker_exchange, Category.assoc,
    ← Category.assoc (MonObj.mul ▷ X), ModLim.mul_sm, Category.assoc, Category.assoc,
    ← Category.assoc ((A ⊗ A) ◁ φ.inv), associator_naturality_right, Category.assoc]

lemma transport_hom_gen :
    ModLim.sm A X ≫ φ.hom = A ◁ φ.hom ≫ (A ◁ φ.inv ≫ ModLim.sm A X ≫ φ.hom) := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

lemma transport_inv_gen :
    (A ◁ φ.inv ≫ ModLim.sm A X ≫ φ.hom) ≫ φ.inv = A ◁ φ.inv ≫ ModLim.sm A X := by
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end generic

lemma transport_one (E : SymmetricSpectrum) {Y : SymmetricSequence.{0}} (φ : E.X ≅ Y) :
    MonObj.one ▷ Y ≫ (𝕊 ◁ φ.inv ≫ ModLim.sm 𝕊 E.X ≫ φ.hom) = (λ_ Y).hom :=
  transport_one_gen 𝕊 E.X φ

lemma transport_mul (E : SymmetricSpectrum) {Y : SymmetricSequence.{0}} (φ : E.X ≅ Y) :
    MonObj.mul ▷ Y ≫ (𝕊 ◁ φ.inv ≫ ModLim.sm 𝕊 E.X ≫ φ.hom) =
      (α_ 𝕊 𝕊 Y).hom ≫ 𝕊 ◁ (𝕊 ◁ φ.inv ≫ ModLim.sm 𝕊 E.X ≫ φ.hom) ≫
        (𝕊 ◁ φ.inv ≫ ModLim.sm 𝕊 E.X ≫ φ.hom) :=
  transport_mul_gen 𝕊 E.X φ

/-- Transport of a module structure along an isomorphism of the underlying sequences. -/
@[instance_reducible]
def modTransport (E : SymmetricSpectrum) {Y : SymmetricSequence.{0}} (φ : E.X ≅ Y) :
    ModObj 𝕊 Y where
  smul := 𝕊 ◁ φ.inv ≫ ModLim.sm 𝕊 E.X ≫ φ.hom
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    exact transport_one E φ
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionAssocIso,
      selfLeftAction_actionHomRight]
    exact transport_mul E φ

/-- **Every countable spectrum is isomorphic to a coded spectrum.** -/
theorem exists_code_iso (E : SymmetricSpectrum) (hE : IsCountableSpectrum E) :
    ∃ c : Code, Nonempty (E ≅ spOf c) := by
  have h := fun n => exists_carrier_iso (Lv E n) (size_le_of_countable E hE n)
  choose X e using h
  let ee : ∀ b : FiniteBijection, (E.X.functor.obj b).right ≅ (X b.len).toSSet :=
    fun b => (e b.len).some
  let d : SeqData :=
    { X := X
      pt := fun n => (E.X.functor.obj (𝔪 n)).hom ≫ (ee (𝔪 n)).hom
      map := fun {a b} σ => (ee a).inv ≫ (E.X.functor.map σ).right ≫ (ee b).hom
      map_pt := fun {a b} σ => by
        change ((E.X.functor.obj a).hom ≫ (ee a).hom) ≫ (ee a).inv ≫ (E.X.functor.map σ).right ≫
          (ee b).hom = (E.X.functor.obj b).hom ≫ (ee b).hom
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, CategoryTheory.Under.w]
      map_id := fun a => by
        change (ee a).inv ≫ (E.X.functor.map (𝟙 a)).right ≫ (ee a).hom = 𝟙 _
        rw [CategoryTheory.Functor.map_id, Under.id_right, Category.id_comp, Iso.inv_hom_id]
      map_comp := fun {a b c} σ τ => by
        change (ee a).inv ≫ (E.X.functor.map (σ ≫ τ)).right ≫ (ee c).hom =
          ((ee a).inv ≫ (E.X.functor.map σ).right ≫ (ee b).hom) ≫
            ((ee b).inv ≫ (E.X.functor.map τ).right ≫ (ee c).hom)
        rw [CategoryTheory.Functor.map_comp, Under.comp_right]
        simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  let ψ : E.X.functor ≅ d.seq.functor := NatIso.ofComponents
    (fun b => Under.isoMk (ee b) rfl) (fun {a b} σ => by
      apply Under.UnderMorphism.ext
      change (E.X.functor.map σ).right ≫ (ee b).hom =
        (ee a).hom ≫ (ee a).inv ≫ (E.X.functor.map σ).right ≫ (ee b).hom
      rw [Iso.hom_inv_id_assoc])
  let φ : E.X ≅ d.seq := (DayFunctor.equiv FiniteBijection PointedSSet.{0}).inverse.mapIso ψ
  let c : Code := ⟨d, modTransport E φ⟩
  refine ⟨c, ⟨{ hom := ModLim.homMk 𝕊 (Y := spOf c) φ.hom ?_
                inv := ModLim.homMk 𝕊 (X := spOf c) φ.inv ?_
                hom_inv_id := Mod.hom_ext _ _ φ.hom_inv_id
                inv_hom_id := Mod.hom_ext _ _ φ.inv_hom_id }⟩⟩
  · exact transport_hom_gen 𝕊 E.X φ
  · exact transport_inv_gen 𝕊 E.X φ

/-! ### Level classes are invariant under isomorphism -/

lemma levelMono_conj {A B A' B' : SymmetricSpectrum} (eA : A ≅ A') (eB : B ≅ B') (f : A ⟶ B)
    (hf : levelMono f) : levelMono (eA.inv ≫ f ≫ eB.hom) := fun n => by
  rw [lev_comp, lev_comp]
  have : Mono (lev n f) := hf n
  infer_instance

lemma levelW_conj {A B A' B' : SymmetricSpectrum} (eA : A ≅ A') (eB : B ≅ B') (f : A ⟶ B)
    (hf : levelW f) : levelW (eA.inv ≫ f ≫ eB.hom) := fun n => by
  rw [lev_comp, lev_comp]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    ((hf n).comp (SSetW.isWeakEquivalence_of_isIso _))

/-! ### The generators -/

/-- Index of `𝓘`: level monomorphisms between coded spectra. -/
def IdxI : Type := Σ c c' : Code, {f : spOf c ⟶ spOf c' // levelMono f}

/-- Index of `𝓙`: level trivial monomorphisms between coded spectra. -/
def IdxJ : Type := Σ c c' : Code, {f : spOf c ⟶ spOf c' // levelMono f ∧ levelW f}

/-- **`𝓘`**: representatives of the level monomorphisms between countable spectra. -/
def injI : MorphismProperty SymmetricSpectrum := ofHoms (fun x : IdxI => x.2.2.1)

/-- **`𝓙`**: representatives of the level trivial monomorphisms between countable spectra. -/
def injJ : MorphismProperty SymmetricSpectrum := ofHoms (fun x : IdxJ => x.2.2.1)

instance : IsSmall.{0} injI := isSmall_ofHoms _

instance : IsSmall.{0} injJ := isSmall_ofHoms _

lemma injI_le : injI ≤ levelMono := by
  rintro _ _ _ ⟨x⟩
  exact x.2.2.2

lemma injJ_le : injJ ≤ levelTrivMono := by
  rintro _ _ _ ⟨x⟩
  exact x.2.2.2

lemma injI_source_countable {X Y : SymmetricSpectrum} {f : X ⟶ Y} (hf : injI f) :
    IsCountableSpectrum X := by
  obtain ⟨x⟩ := hf
  exact spOf_countable _

lemma injJ_source_countable {X Y : SymmetricSpectrum} {f : X ⟶ Y} (hf : injJ f) :
    IsCountableSpectrum X := by
  obtain ⟨x⟩ := hf
  exact spOf_countable _

/-- **`𝓘`-injectives lift against every level monomorphism between countable spectra.** -/
theorem injI_lift {P Q : SymmetricSpectrum} {p : P ⟶ Q} (hp : injI.rlp p) {A B : SymmetricSpectrum}
    (f : A ⟶ B) (hA : IsCountableSpectrum A) (hB : IsCountableSpectrum B) (hf : levelMono f) :
    HasLiftingProperty f p := by
  obtain ⟨c, ⟨eA⟩⟩ := exists_code_iso A hA
  obtain ⟨c', ⟨eB⟩⟩ := exists_code_iso B hB
  let f' : spOf c ⟶ spOf c' := eA.inv ≫ f ≫ eB.hom
  have e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk f' :=
    CategoryTheory.Arrow.isoMk eA eB (by simp [f'])
  exact (HasLiftingProperty.iff_of_arrow_iso_left e p).2
    (hp _ (ofHoms.mk (f := fun x : IdxI => x.2.2.1) ⟨c, c', f', levelMono_conj eA eB f hf⟩))

/-- **`𝓙`-injectives lift against every level trivial monomorphism between countable
spectra.** -/
theorem injJ_lift {P Q : SymmetricSpectrum} {p : P ⟶ Q} (hp : injJ.rlp p) {A B : SymmetricSpectrum}
    (f : A ⟶ B) (hA : IsCountableSpectrum A) (hB : IsCountableSpectrum B) (hf : levelMono f)
    (hw : levelW f) : HasLiftingProperty f p := by
  obtain ⟨c, ⟨eA⟩⟩ := exists_code_iso A hA
  obtain ⟨c', ⟨eB⟩⟩ := exists_code_iso B hB
  let f' : spOf c ⟶ spOf c' := eA.inv ≫ f ≫ eB.hom
  have e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk f' :=
    CategoryTheory.Arrow.isoMk eA eB (by simp [f'])
  exact (HasLiftingProperty.iff_of_arrow_iso_left e p).2
    (hp _ (ofHoms.mk (f := fun x : IdxJ => x.2.2.1)
      ⟨c, c', f', levelMono_conj eA eB f hf, levelW_conj eA eB f hw⟩))

/-! ### The small object argument at `ℵ₁` -/

/-- The cardinal `ℵ₁ = succ ℵ₀`. -/
abbrev κ₁ : Cardinal.{0} := Order.succ ℵ₀

lemma isRegular_κ₁ : κ₁.IsRegular := isRegular_succ le_rfl

lemma aleph0_lt_κ₁ : ℵ₀ < κ₁ := Order.lt_succ_of_not_isMax (not_isMax _)

lemma hasSmallObjectArgument_of_countable (P : MorphismProperty SymmetricSpectrum) [IsSmall.{0} P]
    (hP : ∀ {X Y : SymmetricSpectrum} {f : X ⟶ Y}, P f → IsCountableSpectrum X) :
    HasSmallObjectArgument.{0} P := by
  haveI : Fact κ₁.IsRegular := ⟨isRegular_κ₁⟩
  haveI : Nonempty κ₁.ord.ToType := by
    rw [Ordinal.nonempty_toType_iff, ne_eq, Cardinal.ord_eq_zero]
    exact aleph0_lt_κ₁.ne_bot
  haveI : OrderBot κ₁.ord.ToType := WellFoundedLT.toOrderBot _
  haveI : IsCardinalForSmallObjectArgument P κ₁ :=
    { preservesColimit := fun {A B' X Y} i hi f hf => by
        have := countableSpectrum_isCardinalPresentable κ₁ aleph0_lt_κ₁ A (hP hi)
        have := isFiltered_of_isCardinalFiltered κ₁.ord.ToType κ₁
        have := preservesColimitsOfShape_of_isCardinalPresentable A κ₁ κ₁.ord.ToType
        infer_instance }
  exact ⟨⟨κ₁, inferInstance, inferInstance, inferInstance⟩⟩

instance : HasSmallObjectArgument.{0} injI :=
  hasSmallObjectArgument_of_countable injI injI_source_countable

instance : HasSmallObjectArgument.{0} injJ :=
  hasSmallObjectArgument_of_countable injJ injJ_source_countable

end

end StableAdams.SectionedFibrationClassification.SymSp.Inj
