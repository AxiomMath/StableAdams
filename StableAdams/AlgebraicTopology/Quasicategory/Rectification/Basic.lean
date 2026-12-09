module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.TerminalContraction
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.OverBase
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordinary comma rectification conventions and the comma-fiber contraction

For a small category `B`, an object `b` and `p : E → N B`:

* `L_B E (b) = E ×_{N B} N(B/b)` (`LB p b`), functorial in `b` by postcomposition (`LBFunctor`);
* `W_L`: maps over `N B` with every `L_B f (b)` a Kan–Quillen weak equivalence (`IsWL`);
* `F_b K (c) = B(b, c) × K` (`Fb`); the slice mapping complexes are `MapOver.MapS` (`MapNB`);
* **comma-fiber contraction**: for a left fibration `p`, the canonical inclusion `E_b → L_B E (b)`
  has a retraction and a homotopy from the identity fixing `E_b`, obtained by lifting the contraction
  of `N(B/b)` onto the terminal object `1_b` against the pulled-back left fibration; consequently
  the inclusion is a Kan–Quillen weak equivalence (`incl_weak`), and it is natural in maps over
  `N B` (`incl_LBf`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet StableAdams.GammaSpaceHomotopyTheory KanFib

noncomputable section

variable {B : Type u} [SmallCategory B]

/-! ### Definitions -/

/-- The forgetful map `N(B/b) → N B`. -/
abbrev fgt (b : B) : nerve (Over b) ⟶ nerve B := nerveMap (Over.forget b)

/-- **`L_B E (b) = E ×_{N B} N(B/b)`.** -/
noncomputable abbrev LB {E : SSet.{u}} (p : E ⟶ nerve B) (b : B) : SSet.{u} := pullback p (fgt b)

/-- The projection `L_B E (b) → N(B/b)`. -/
noncomputable abbrev LBπ {E : SSet.{u}} (p : E ⟶ nerve B) (b : B) : LB p b ⟶ nerve (Over b) :=
  pullback.snd p (fgt b)

lemma map_fgt {b b' : B} (g : b ⟶ b') : nerveMap (Over.map g) ≫ fgt b' = fgt b := rfl

/-- The action of `g : b → b'` on `L_B E` (postcomposition). -/
noncomputable def LBmap {E : SSet.{u}} (p : E ⟶ nerve B) {b b' : B} (g : b ⟶ b') : LB p b ⟶ LB p b' :=
  pullback.map p (fgt b) p (fgt b') (𝟙 _) (nerveMap (Over.map g)) (𝟙 _) (by simp) (by rw [Category.comp_id, map_fgt])

lemma LBmap_fst {E : SSet.{u}} (p : E ⟶ nerve B) {b b' : B} (g : b ⟶ b') :
    LBmap p g ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

lemma LBmap_snd {E : SSet.{u}} (p : E ⟶ nerve B) {b b' : B} (g : b ⟶ b') :
    LBmap p g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ nerveMap (Over.map g) := pullback.lift_snd _ _ _

/-- **`L_B E` as a functor `B ⥤ sSet`.** -/
noncomputable def LBFunctor {E : SSet.{u}} (p : E ⟶ nerve B) : B ⥤ SSet.{u} where
  obj b := LB p b
  map g := LBmap p g
  map_id b := by
    apply pullback.hom_ext
    · rw [LBmap_fst, Category.id_comp]
    · rw [LBmap_snd, Category.id_comp, Over.mapId_eq]; rfl
  map_comp f g := by
    apply pullback.hom_ext
    · rw [LBmap_fst, Category.assoc, LBmap_fst, LBmap_fst]
    · rw [LBmap_snd, Category.assoc, LBmap_snd, reassoc_of% LBmap_snd, Over.mapComp_eq]; rfl

/-- The induced map `L_B f (b)` for `f : E → E'` over `N B`. -/
noncomputable def LBf {E E' : SSet.{u}} {p : E ⟶ nerve B} {p' : E' ⟶ nerve B} (f : E ⟶ E') (hf : f ≫ p' = p) (b : B) :
    LB p b ⟶ LB p' b :=
  pullback.map p (fgt b) p' (fgt b) f (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hf]) (by simp)

lemma LBf_fst {E E' : SSet.{u}} {p : E ⟶ nerve B} {p' : E' ⟶ nerve B} (f : E ⟶ E') (hf : f ≫ p' = p) (b : B) :
    LBf f hf b ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f := pullback.lift_fst _ _ _

lemma LBf_snd {E E' : SSet.{u}} {p : E ⟶ nerve B} {p' : E' ⟶ nerve B} (f : E ⟶ E') (hf : f ≫ p' = p) (b : B) :
    LBf f hf b ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- **The class `W_L`**: every `L_B f (b)` is a Kan–Quillen weak equivalence. -/
def IsWL {E E' : SSet.{u}} (p : E ⟶ nerve B) (p' : E' ⟶ nerve B) (f : E ⟶ E') (hf : f ≫ p' = p) : Prop :=
  ∀ b : B, SSetW.IsWeakEquivalence (LBf f hf b)

/-- **`F_b K (c) = B(b, c) × K`**: the constant simplicial set on `B(b, c)` times `K` (the coproduct of
copies of `K` indexed by `B(b, c)`), functorial by postcomposition. -/
def Fb (b : B) (K : SSet.{u}) : B ⥤ SSet.{u} :=
  coyoneda.obj (op b) ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ tensorRight K

/-- The slice mapping complex `Map_{N B}(E, E')`: `r`-simplices are maps `E × Δ[r] → E'` over
`p ∘ pr_E`. -/
noncomputable abbrev MapNB {E E' : SSet.{u}} (p : E ⟶ nerve B) (p' : E' ⟶ nerve B) : SSet.{u} :=
  MapOver.MapS p' E p

/-! ### The comma-fiber contraction -/

variable {E : SSet.{u}} (p : E ⟶ nerve B) (b : B)

/-- The terminal vertex `1_b` of `N(B/b)`. -/
noncomputable abbrev vb : (nerve (Over b)) _⦋0⦌ := NerveContr.vT (T := Over.mk (𝟙 b))

/-- The vertex `b` of `N B`. -/
abbrev bv : (nerve B) _⦋0⦌ := ComposableArrows.mk₀ b

/-- The strict fiber `E_b`. -/
abbrev Eb : E.Subcomplex := ContrFiber.fib p (bv b)

lemma const_vb_fgt {X : SSet.{u}} : (SSet.const (vb b) : X ⟶ _) ≫ fgt b = SSet.const (bv b) := by
  rw [SSet.const_comp]
  exact congrArg _ (ComposableArrows.ext₀ rfl)

/-- **The canonical inclusion** `E_b → L_B E (b)`, `e ↦ (e, 1_b)`. -/
noncomputable def incl : (Eb p b : SSet.{u}) ⟶ LB p b :=
  pullback.lift (Eb p b).ι (SSet.const (vb b)) (by rw [ContrFiber.fib_ι_q, const_vb_fgt])

lemma incl_snd : incl p b ≫ LBπ p b = SSet.const (vb b) := pullback.lift_snd _ _ _

lemma incl_fst : incl p b ≫ pullback.fst _ _ = (Eb p b).ι := pullback.lift_fst _ _ _

/-- The strict fiber of `L_B E (b) → N(B/b)` over `1_b`. -/
abbrev Fv : (LB p b).Subcomplex := ContrFiber.fib (LBπ p b) (vb b)

/-- `E_b ≅` the fiber over `1_b`. -/
noncomputable def toFv : (Eb p b : SSet.{u}) ⟶ (Fv p b : SSet.{u}) :=
  ContrFiber.fibLift _ _ (incl p b) (incl_snd p b)

noncomputable def ofFv : (Fv p b : SSet.{u}) ⟶ (Eb p b : SSet.{u}) :=
  ContrFiber.fibLift _ _ ((Fv p b).ι ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ContrFiber.fib_ι_q, const_vb_fgt])

lemma toFv_ι : toFv p b ≫ (Fv p b).ι = incl p b := ContrFiber.fibLift_ι _ _ _ _

lemma toFv_ofFv : toFv p b ≫ ofFv p b = 𝟙 _ := by
  rw [← cancel_mono (Eb p b).ι, Category.assoc]
  change toFv p b ≫ (Fv p b).ι ≫ pullback.fst _ _ = _
  rw [reassoc_of% toFv_ι, incl_fst, Category.id_comp]

lemma ofFv_toFv : ofFv p b ≫ toFv p b = 𝟙 _ := by
  rw [← cancel_mono (Fv p b).ι, Category.assoc, toFv_ι, Category.id_comp]
  apply pullback.hom_ext
  · rw [Category.assoc, incl_fst]; rfl
  · rw [Category.assoc, incl_snd, ContrFiber.fib_ι_q, comp_const]

open BaseContr in
/-- **The comma-fiber contraction.** For a left fibration `p : E → N B` and `b ∈ B`, the canonical
inclusion `E_b → L_B E (b)` has a retraction `ρ` and a homotopy `H` from the identity to `ρ` followed by
the inclusion, constant on `E_b`. -/
theorem comma_fiber_contraction (hp : leftFibrations p) :
    ∃ (ρ : LB p b ⟶ (Eb p b : SSet.{u})) (H : LB p b ⊗ Δ[1] ⟶ LB p b),
      incl p b ≫ ρ = 𝟙 _ ∧ endIncl _ 0 ≫ H = 𝟙 _ ∧ endIncl _ 1 ≫ H = ρ ≫ incl p b ∧
      (incl p b ▷ Δ[1]) ≫ H = fst _ _ ≫ incl p b := by
  have hπ : leftFibrations (LBπ p b) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) (IsPullback.of_hasPullback p (fgt b)) hp
  obtain ⟨ρ, H, h₁, h₂, h₃, h₄, -⟩ :=
    fib_contraction (LBπ p b) (vb b) _ (NerveContr.isContraction Over.mkIdTerminal) hπ
  refine ⟨ρ ≫ ofFv p b, H, ?_, h₂, ?_, ?_⟩
  · rw [← toFv_ι, Category.assoc, reassoc_of% h₁, toFv_ofFv]
  · rw [h₃, Category.assoc, ← toFv_ι, reassoc_of% ofFv_toFv]
  · rw [← toFv_ι, MonoidalCategory.comp_whiskerRight, Category.assoc, h₄, ← Category.assoc,
      whiskerRight_fst, Category.assoc]

/-- The canonical inclusion is a Kan–Quillen weak equivalence. -/
theorem incl_weak (hp : leftFibrations p) : SSetW.IsWeakEquivalence (incl p b) := by
  obtain ⟨ρ, H, h₁, h₂, h₃, h₄⟩ := comma_fiber_contraction p b hp
  exact (weak_of_retraction_homotopy _ ρ h₁ ⟨H, h₂, h₃, bot_tensor_ext _ _⟩).1

/-- The fiber map `E_b → E'_b` of `f : E → E'` over `N B`. -/
noncomputable def fibMap {E' : SSet.{u}} {p' : E' ⟶ nerve B} (f : E ⟶ E') (hf : f ≫ p' = p) :
    (Eb p b : SSet.{u}) ⟶ (Eb p' b : SSet.{u}) :=
  ContrFiber.fibLift _ _ ((Eb p b).ι ≫ f) (by rw [Category.assoc, hf, ContrFiber.fib_ι_q])

lemma incl_LBf {E' : SSet.{u}} {p' : E' ⟶ nerve B} (f : E ⟶ E') (hf : f ≫ p' = p) :
    incl p b ≫ LBf f hf b = fibMap p b f hf ≫ incl p' b := by
  apply pullback.hom_ext
  · rw [Category.assoc, LBf_fst, reassoc_of% incl_fst, Category.assoc, incl_fst]; rfl
  · rw [Category.assoc, LBf_snd, incl_snd, Category.assoc, incl_snd, comp_const]

end

end CommaRect

end StableAdams.SectionedFibrationClassification
