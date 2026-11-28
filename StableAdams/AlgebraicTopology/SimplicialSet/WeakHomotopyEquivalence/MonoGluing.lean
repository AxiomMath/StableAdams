module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.CofibrantColimit
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ReedyCofibrant
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.TrivialClasses
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak equivalences glue across colimits along monomorphisms

* `isWeakEquivalence_colimMap_of_direct`: for a direct category (a degree function into `ℕ`
  strictly raised by every non-identity map), an objectwise weak map of diagrams with
  monomorphic latching maps induces a weak map of colimits;
  `isWeakEquivalence_colimMap_of_finiteDirect` is the finite case;
* `isWeakEquivalence_sigmaMap`: arbitrary coproducts of weak maps are weak;
* `isWeakEquivalence_colimMap_nat`: sequential colimits along monomorphisms.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe w u

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

open ReedyFunctorialFactorization Reedy Diagonal

attribute [local instance] KanQuillen.modelCategory reedySSetModelCategory
attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

section Generic

variable {D : Type w} [SmallCategory D] {W₁ W₂ : MorphismProperty D}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)
  [HasColimitsOfSize.{w, w} SSet.{u}] [HasLimitsOfSize.{w, w} SSet.{u}]

/-- With no latching index, the latching map is a monomorphism. -/
lemma mono_latchMap_of_isEmpty (F : D ⥤ SSet.{u}) (x : D) (h : IsEmpty (LatchObj W₂ x)) :
    Mono (latchMap r F x) :=
  mono_of_isInitial (isInitialColimitOfIsInitial' _ fun a => isEmptyElim a) _

/-- If the latching index has a terminal object `t`, the latching map is mono as soon as
`F(t)` is. -/
lemma mono_latchMap_of_isTerminal (F : D ⥤ SSet.{u}) (x : D) (t : LatchObj W₂ x)
    (ht : IsTerminal t) (hm : Mono (F.map t.hom)) : Mono (latchMap r F x) := by
  have : IsIso (latchι r (restr r F (r.deg x)) le_rfl t) := isIso_ι_of_isTerminal ht _
  have e : latchMap r F x = inv (latchι r (restr r F (r.deg x)) le_rfl t) ≫ F.map t.hom := by
    rw [IsIso.eq_inv_comp, latchι_latchMap]
  rw [e]
  exact mono_comp _ _

/-- For a direct structure (inverse maps identities), constant diagrams of fibrations are Reedy
fibrations. -/
lemma constReedyFibrant_of_direct (hW₁ : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), W₁ f → identities D f) :
    ConstReedyFibrant.{w, u} r := by
  intro A B p hp x
  rw [Reedy.fibrations_eq_rlp]
  intro X Y i hi
  have : HasLiftingProperty i p := by
    rw [Reedy.fibrations_eq_rlp] at hp
    exact hp i hi
  exact hasLiftingProperty_relMatch_const r hW₁ p i x

end Generic

section Direct

variable {D : Type w} [SmallCategory D]

/-- The direct Reedy structure attached to a degree function strictly raised by every
non-identity map. -/
def directReedy (deg : D → ℕ)
    (hdeg : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), ¬ identities D f → deg X < deg Y) :
    ReedyStructure (identities D) ⊤ ℕ where
  deg := deg
  lt₁ _ hf hf' := absurd hf hf'
  lt₂ f _ hf' := hdeg f hf'
  nonempty_unique f := ⟨{
    default := ⟨_, 𝟙 _, f, Category.id_comp _, MorphismProperty.ofHoms.mk _, trivial⟩
    uniq := fun fac => by
      rcases fac with ⟨Z, i, p, fac, hi, hp⟩
      cases hi
      rw [Category.id_comp] at fac
      subst fac
      rfl }⟩

variable [HasColimitsOfSize.{w, w} SSet.{u}] [HasLimitsOfSize.{w, w} SSet.{u}]

/-- **Direct colimits along monomorphic latching maps are homotopy invariant.** For a direct
category `D` (degrees in `ℕ`), an objectwise weak equivalence `f : F ⟶ G` of diagrams of
simplicial sets whose latching maps `L_x F → F_x`, `L_x G → G_x` (colimits over the non-identity
maps into `x`) are monomorphisms induces a weak equivalence of colimits. -/
theorem isWeakEquivalence_colimMap_of_direct (deg : D → ℕ)
    (hdeg : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), ¬ identities D f → deg X < deg Y)
    {F G : D ⥤ SSet.{u}} (f : F ⟶ G) (hf : ∀ x, SSetW.IsWeakEquivalence (f.app x))
    (hF : ∀ x, Mono (latchMap (directReedy deg hdeg) F x))
    (hG : ∀ x, Mono (latchMap (directReedy deg hdeg) G x)) :
    SSetW.IsWeakEquivalence (colimMap f) := by
  let r := directReedy deg hdeg
  let F' : ReedyDiagram r SSet.{u} := F
  let G' : ReedyDiagram r SSet.{u} := G
  have : IsCofibrant F' := isCofibrant_of_mono_latchMap r F' hF
  have : IsCofibrant G' := isCofibrant_of_mono_latchMap r G' hG
  exact isWeakEquivalence_colimMap (constReedyFibrant_of_direct r fun _ _ _ h => h)
    (F := F') (G := G') f hf

/-- **Finite direct case** (clause (d)): the same statement for a finite direct category. -/
theorem isWeakEquivalence_colimMap_of_finiteDirect [FinCategory D] (deg : D → ℕ)
    (hdeg : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), ¬ identities D f → deg X < deg Y)
    {F G : D ⥤ SSet.{u}} (f : F ⟶ G) (hf : ∀ x, SSetW.IsWeakEquivalence (f.app x))
    (hF : ∀ x, Mono (latchMap (directReedy deg hdeg) F x))
    (hG : ∀ x, Mono (latchMap (directReedy deg hdeg) G x)) :
    SSetW.IsWeakEquivalence (colimMap f) :=
  isWeakEquivalence_colimMap_of_direct deg hdeg f hf hF hG

end Direct

section Coproducts

variable {J : Type w} [HasColimitsOfSize.{w, w} SSet.{u}] [HasLimitsOfSize.{w, w} SSet.{u}]

lemma discrete_identities {X Y : Discrete J} (f : X ⟶ Y) : identities (Discrete J) f := by
  obtain rfl : X = Y := Discrete.ext (Discrete.eq_of_hom f)
  obtain rfl : f = 𝟙 X := Subsingleton.elim _ _
  exact MorphismProperty.ofHoms.mk _

lemma discrete_deg {A B : Discrete J} (g : A ⟶ B) (hg : ¬ identities (Discrete J) g) :
    (fun _ => 0 : Discrete J → ℕ) A < (fun _ => 0 : Discrete J → ℕ) B :=
  absurd (discrete_identities g) hg

/-- The (trivial) direct Reedy structure on a discrete category. -/
abbrev discreteReedy : ReedyStructure (identities (Discrete J)) ⊤ ℕ :=
  directReedy (fun _ => 0) fun _ _ g hg => discrete_deg g hg

lemma mono_latchMap_discrete (F : Discrete J ⥤ SSet.{u}) (x : Discrete J) :
    Mono (latchMap discreteReedy F x) :=
  mono_latchMap_of_isEmpty _ F x ⟨fun a => a.ne (discrete_identities a.hom)⟩

/-- **Arbitrary coproducts of weak equivalences are weak equivalences** (clause (b)); no
finiteness of the index or of the objects is assumed. -/
theorem isWeakEquivalence_sigmaMap {X Y : J → SSet.{u}} (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, SSetW.IsWeakEquivalence (f j)) :
    SSetW.IsWeakEquivalence (Limits.Sigma.map f) := by
  have h := isWeakEquivalence_colimMap_of_direct.{w, u} (fun _ => 0)
    (fun _ _ g hg => discrete_deg g hg) (F := Discrete.functor X) (G := Discrete.functor Y)
    (Discrete.natTrans fun j => f j.as) (fun j => hf j.as) (mono_latchMap_discrete _)
    (mono_latchMap_discrete _)
  exact h

end Coproducts

section Sequential

lemma nat_lt_of_not_identities {m n : ℕ} (f : m ⟶ n) (hf : ¬ identities ℕ f) : m < n := by
  rcases (leOfHom f).lt_or_eq with h | rfl
  · exact h
  · exact absurd (by rw [Subsingleton.elim f (𝟙 m)]; exact MorphismProperty.ofHoms.mk _) hf

/-- The direct Reedy structure on `ℕ`. -/
abbrev natReedy : ReedyStructure (identities ℕ) ⊤ ℕ :=
  directReedy id fun _ _ f hf => nat_lt_of_not_identities f hf

lemma succ_not_identities (n : ℕ) : ¬ identities ℕ (homOfLE (Nat.le_succ n)) := by
  intro h
  have := obj_eq_of_identities h
  omega

/-- The terminal object `n → n + 1` of the latching index of `n + 1`. -/
def natLatchTop (n : ℕ) : LatchObj (⊤ : MorphismProperty ℕ) (n + 1) :=
  ⟨n, homOfLE (Nat.le_succ n), trivial, succ_not_identities n⟩

lemma latchObj_src_le (n : ℕ) (a : LatchObj (⊤ : MorphismProperty ℕ) (n + 1)) : a.src ≤ n := by
  have := nat_lt_of_not_identities a.hom a.ne
  omega

/-- `n → n + 1` is terminal in the latching index of `n + 1`. -/
def isTerminalNatLatchTop (n : ℕ) : IsTerminal (natLatchTop n) :=
  IsTerminal.ofUniqueHom (fun a => ⟨homOfLE (latchObj_src_le n a), trivial, Subsingleton.elim _ _⟩)
    fun _ _ => LatchObj.hom_ext (Subsingleton.elim _ _)

lemma mono_latchMap_nat (F : ℕ ⥤ SSet.{u}) (hF : ∀ n, Mono (F.map (homOfLE (Nat.le_succ n))))
    (x : ℕ) : Mono (latchMap natReedy F x) := by
  rcases x with _ | n
  · exact mono_latchMap_of_isEmpty _ F 0
      ⟨fun a => absurd (nat_lt_of_not_identities a.hom a.ne) (Nat.not_lt_zero _)⟩
  · exact mono_latchMap_of_isTerminal _ F (n + 1) (natLatchTop n) (isTerminalNatLatchTop n) (hF n)

/-- **Sequential colimits along monomorphisms are homotopy invariant** (clause (c)): a compatible
levelwise weak map of `ℕ`-indexed sequences of monomorphisms induces a weak map of colimits. -/
theorem isWeakEquivalence_colimMap_nat {F G : ℕ ⥤ SSet.{u}}
    (hF : ∀ n, Mono (F.map (homOfLE (Nat.le_succ n))))
    (hG : ∀ n, Mono (G.map (homOfLE (Nat.le_succ n)))) (f : F ⟶ G)
    (hf : ∀ n, SSetW.IsWeakEquivalence (f.app n)) : SSetW.IsWeakEquivalence (colimMap f) :=
  isWeakEquivalence_colimMap_of_direct id _ f hf (mono_latchMap_nat F hF) (mono_latchMap_nat G hG)

end Sequential

end StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex
