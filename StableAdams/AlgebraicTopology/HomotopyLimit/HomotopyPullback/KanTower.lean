module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.InverseLimit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Products and towers of Kan complexes

Special cases of `weak_limMap_of_inverse`:

* arbitrary products of weak maps between Kan complexes are weak (discrete inverse Reedy structure);
* an objectwise weak map between towers `⋯ → X₂ → X₁ → X₀` of Kan complexes with Kan bonding maps
  induces a weak map of inverse limits (the inverse Reedy structure on `ℕᵒᵖ`, whose matching object at
  `n + 1` is `X n`; we work on the universe-`u` copy `AsSmall ℕᵒᵖ` and transfer limits back).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite

namespace StableAdams.SectionedFibrationClassification

namespace KanLim

universe u

open Reedy StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small
  Reedy.hasPullbacks_of_small

/-! ### Generic inverse Reedy structures -/

/-- The inverse Reedy structure on a category whose nonidentity arrows strictly lower a degree:
every arrow is inverse and only identities are direct. -/
def inverseReedy {R : Type u} [SmallCategory R] (deg : R → ℕ)
    (h : ∀ ⦃X Y : R⦄ (f : X ⟶ Y), ¬ MorphismProperty.identities R f → deg Y < deg X) :
    ReedyStructure (⊤ : MorphismProperty R) (MorphismProperty.identities R) ℕ where
  deg := deg
  lt₁ f _ hf' := h f hf'
  lt₂ _ hf hf' := absurd hf hf'
  nonempty_unique f := ⟨{
    default := ⟨_, f, 𝟙 _, Category.comp_id _, trivial, MorphismProperty.ofHoms.mk _⟩
    uniq := fun fac => by
      rcases fac with ⟨Z, i, p, fac, hi, hp⟩
      cases hp
      rw [Category.comp_id] at fac
      subst fac
      rfl }⟩

lemma isInverse_inverseReedy {R : Type u} [SmallCategory R] (deg : R → ℕ)
    (h : ∀ ⦃X Y : R⦄ (f : X ⟶ Y), ¬ MorphismProperty.identities R f → deg Y < deg X) :
    IsInverse (inverseReedy deg h) := fun _ _ _ hg => hg

/-- A diagram with empty matching indices is Reedy fibrant as soon as it is objectwise Kan. -/
lemma isFibrant_of_isEmpty {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
    [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)
    (hE : ∀ x : R, IsEmpty (MatchObj W₁ x)) (F : R ⥤ SSet.{u})
    (hK : ∀ x, SSet.KanComplex (F.obj x)) : IsFibrant (C := ReedyDiagram r SSet.{u}) F := by
  rw [isFibrant_reedy_iff]
  intro x
  have := hE x
  exact (J_rlp_relMatch_iff_of_isEmpty (r := r) _).2
    ((kanComplex_iff_of_isTerminal _ (isTerminalObjTerminal r x)).1 (hK x))

/-! ### Transfer of limits along initial functors -/

lemma weak_iff_comp_iso {A B B' : SSet.{u}} (g : A ⟶ B) (e : B ⟶ B') [IsIso e] :
    SSetW.IsWeakEquivalence (g ≫ e) ↔ SSetW.IsWeakEquivalence g :=
  ⟨fun h => SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso e) h,
    fun h => h.comp (SSetW.isWeakEquivalence_of_isIso e)⟩

lemma weak_iff_iso_comp {A A' B : SSet.{u}} (e : A' ⟶ A) (g : A ⟶ B) [IsIso e] :
    SSetW.IsWeakEquivalence (e ≫ g) ↔ SSetW.IsWeakEquivalence g :=
  ⟨fun h => SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso e) h,
    fun h => (SSetW.isWeakEquivalence_of_isIso e).comp h⟩

lemma weak_limMap_iff_whiskerLeft {J : Type*} {K : Type*} [Category J] [Category K]
    [HasLimitsOfShape J SSet.{u}] [HasLimitsOfShape K SSet.{u}] (E : K ⥤ J) [E.Initial]
    {F G : J ⥤ SSet.{u}} (f : F ⟶ G) :
    SSetW.IsWeakEquivalence (limMap f) ↔
      SSetW.IsWeakEquivalence (limMap (Functor.whiskerLeft E f)) := by
  have h := limit.map_pre f E
  rw [← weak_iff_comp_iso (limMap f) (limit.pre G E)]
  rw [← weak_iff_iso_comp (limit.pre F E) (limMap (Functor.whiskerLeft E f))]
  rw [limMap_eq, limMap_eq, h]

/-! ### Products -/

lemma discrete_identities {I : Type u} {a b : Discrete I} (f : a ⟶ b) :
    MorphismProperty.identities _ f := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain rfl : a = b := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  exact MorphismProperty.ofHoms.mk _

/-- The discrete inverse Reedy structure. -/
def discreteReedy (I : Type u) :=
  inverseReedy (R := Discrete I) (fun _ => 0) fun _ _ f hf => absurd (discrete_identities f) hf

/-- **Products of weak maps between Kan complexes are weak.** -/
theorem weak_pi_map {I : Type u} {X Y : I → SSet.{u}} [∀ i, SSet.KanComplex (X i)]
    [∀ i, SSet.KanComplex (Y i)] (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, SSetW.IsWeakEquivalence (f i)) :
    SSetW.IsWeakEquivalence (Limits.Pi.map f) := by
  have hE : ∀ x : Discrete I, IsEmpty (MatchObj (⊤ : MorphismProperty (Discrete I)) x) :=
    fun _ => ⟨fun b => b.ne (discrete_identities b.hom)⟩
  have hX := isFibrant_of_isEmpty (discreteReedy I) hE (Discrete.functor X) fun x => by
    change SSet.KanComplex (X x.as); infer_instance
  have hY := isFibrant_of_isEmpty (discreteReedy I) hE (Discrete.functor Y) fun x => by
    change SSet.KanComplex (Y x.as); infer_instance
  exact weak_limMap_of_inverse (r := discreteReedy I) (isInverse_inverseReedy _ _)
    (F := Discrete.functor X) (G := Discrete.functor Y) (Discrete.natTrans fun j => f j.as)
    fun j => hf j.as

/-! ### Towers -/

lemma asSmall_nat_hom_ext {X Y : AsSmall.{u} ℕᵒᵖ} (f g : X ⟶ Y) : f = g :=
  ULift.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The degree on `AsSmall ℕᵒᵖ`. -/
def towerDeg (x : AsSmall.{u} ℕᵒᵖ) : ℕ := (ULift.down x).unop

lemma towerDeg_lt ⦃X Y : AsSmall.{u} ℕᵒᵖ⦄ (f : X ⟶ Y)
    (hf : ¬ MorphismProperty.identities _ f) : towerDeg Y < towerDeg X := by
  have hle : towerDeg Y ≤ towerDeg X := leOfHom f.down.unop
  refine lt_of_le_of_ne hle fun heq => hf ?_
  obtain ⟨⟨m⟩⟩ := X
  obtain ⟨⟨n⟩⟩ := Y
  change n = m at heq
  subst heq
  obtain rfl : f = 𝟙 _ := asSmall_nat_hom_ext _ _
  exact MorphismProperty.ofHoms.mk _

/-- The inverse Reedy structure on towers. -/
def towerReedy : ReedyStructure (⊤ : MorphismProperty (AsSmall.{u} ℕᵒᵖ))
    (MorphismProperty.identities _) ℕ :=
  inverseReedy towerDeg towerDeg_lt

/-- The last matching arrow `n + 1 → n`. -/
def towerB₀ (k : ℕ) :
    MatchObj (⊤ : MorphismProperty (AsSmall.{u} ℕᵒᵖ)) (AsSmall.up.obj (op (k + 1)) : AsSmall.{u} ℕᵒᵖ) :=
  ⟨AsSmall.up.obj (op k), AsSmall.up.map (homOfLE (Nat.le_succ k)).op, trivial, fun h => by
    have key : ∀ {a b : AsSmall.{u} ℕᵒᵖ} (g : a ⟶ b), MorphismProperty.identities _ g →
        towerDeg a = towerDeg b := by
      rintro a b g ⟨_⟩; rfl
    have := key _ h
    change k + 1 = k at this
    omega⟩

/-- `n + 1 → n` is initial in the matching index of `n + 1`. -/
noncomputable def isInitialTowerB₀ (k : ℕ) : IsInitial (towerB₀.{u} k) :=
  IsInitial.ofUniqueHom
    (fun b => ⟨AsSmall.up.map ((homOfLE (by
        have := b.deg_lt (r := towerReedy.{u})
        change towerDeg b.tgt < k + 1 at this
        change towerDeg b.tgt ≤ k
        omega)).op : op k ⟶ (ULift.down b.tgt)), trivial, asSmall_nat_hom_ext _ _⟩)
    (fun _ _ => MatchObj.hom_ext (asSmall_nat_hom_ext _ _))

lemma isEmpty_towerMatch_zero :
    IsEmpty (MatchObj (⊤ : MorphismProperty (AsSmall.{u} ℕᵒᵖ)) (AsSmall.up.obj (op 0) : AsSmall.{u} ℕᵒᵖ)) :=
  ⟨fun b => by
    have := b.deg_lt (r := towerReedy.{u})
    change _ < 0 at this
    omega⟩

/-- **Inverse limits of Kan towers.** -/
theorem weak_limMap_tower {X Y : ℕᵒᵖ ⥤ SSet.{u}} (hX : ∀ n, SSet.KanComplex (X.obj n))
    (hY : ∀ n, SSet.KanComplex (Y.obj n))
    (hXf : ∀ n : ℕ, J.rlp (X.map (homOfLE (Nat.le_succ n)).op))
    (hYf : ∀ n : ℕ, J.rlp (Y.map (homOfLE (Nat.le_succ n)).op))
    (f : X ⟶ Y) (hf : ∀ n, SSetW.IsWeakEquivalence (f.app n)) :
    SSetW.IsWeakEquivalence (limMap f) := by
  have : (AsSmall.down : AsSmall.{u} ℕᵒᵖ ⥤ ℕᵒᵖ).IsLeftAdjoint :=
    (AsSmall.equiv (C := ℕᵒᵖ) : ℕᵒᵖ ≌ AsSmall.{u} ℕᵒᵖ).symm.toAdjunction.isLeftAdjoint
  refine (weak_limMap_iff_whiskerLeft (J := ℕᵒᵖ) (K := AsSmall.{u} ℕᵒᵖ) AsSmall.down f).2 ?_
  have fib : ∀ Z : ℕᵒᵖ ⥤ SSet.{u}, (∀ n, SSet.KanComplex (Z.obj n)) →
      (∀ n : ℕ, J.rlp (Z.map (homOfLE (Nat.le_succ n)).op)) →
      IsFibrant (C := ReedyDiagram towerReedy.{u} SSet.{u}) (AsSmall.down ⋙ Z) := by
    intro Z hZ hZf
    rw [isFibrant_reedy_iff]
    suffices h : ∀ n : ℕ, J.rlp (relMatch towerReedy.{u}
        (terminal.from (C := ReedyDiagram towerReedy.{u} SSet.{u}) (AsSmall.down ⋙ Z))
        (AsSmall.up.obj (op n))) by
      rintro ⟨⟨n⟩⟩
      exact h n
    intro n
    cases n with
    | zero =>
      have := isEmpty_towerMatch_zero.{u}
      exact (J_rlp_relMatch_iff_of_isEmpty (r := towerReedy.{u}) _).2
        ((kanComplex_iff_of_isTerminal _ (isTerminalObjTerminal _ _)).1 (hZ (op 0)))
    | succ k =>
      exact (J_rlp_relMatch_iff_of_isInitial (r := towerReedy.{u}) (towerB₀ k) (isInitialTowerB₀ k) _
        (isTerminalObjTerminal _ _) (isTerminalObjTerminal _ _)).2 (hZf k)
  have := fib X hX hXf
  have := fib Y hY hYf
  exact weak_limMap_of_inverse (r := towerReedy.{u}) (isInverse_inverseReedy _ _)
    (F := AsSmall.down ⋙ X) (G := AsSmall.down ⋙ Y) (Functor.whiskerLeft AsSmall.down f)
    fun x => hf (ULift.down x)

end KanLim

end StableAdams.SectionedFibrationClassification
