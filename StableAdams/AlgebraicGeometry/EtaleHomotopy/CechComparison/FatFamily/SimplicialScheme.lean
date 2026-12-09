module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.RelativeLifting
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.HomotopyLifting
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Simplicial
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Evaluation
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fat homotopy lifting for the simplicial-scheme comparison

For a simplicial scheme `X_•` and `S ∈ HRRₚ(X_•)`:

* `PB S` is the bisimplicial set `π₀ U_{•,•}`, with column `p` the rigid hypercover type of
  `eval p S` over `X_p`;
* `QB S` is the bisimplicial set `π₀ Č(U_{•,0} → X_•)`, with column `p` the Čech type of the
  degree-`0` cover of `eval p S`;
* `αB : PB ⟶ QB` is `π₀` of the bisimplicial comparison `toCechBisimplicial`.

**`colRel`.** In each degree `p` with `TruncCechRefine Ω X_p N`, the column lifting property holds:
`ColumnLift.relLift` for `eval p S` gives a refinement in `HRRₚ(X_p)`; it lifts back to `HRRₚ(X_•)`
because `eval p` is initial (`SimplicialRigidHypercover.extend`) and the categories are thin.

**`fatRelSimp`.** Hence, by `Fat.fatRel`, relative homotopy lifting holds for fat families over
the comparison `αB`, for every `N`-coskeletal Kan complex `E` with a vertex.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace FatSimplicial

variable (Ω : Type u) [Field Ω] (X : SimplicialObject Scheme.{u}) [∀ n, IsLocallyNoetherian (X.obj n)]

/-- **The bisimplicial rigid hypercover type** `S ↦ π₀ U_{•,•}`. -/
def PB : SimplicialRigidHypercover Ω X ⥤ SimplicialObject SSet.{u} :=
  SimplicialRigidHypercover.bisimplicialFunctor Ω X ⋙
    (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0)

/-- **The bisimplicial Čech type** `S ↦ π₀ Č(U_{•,0} → X_•)`. -/
def QB : SimplicialRigidHypercover Ω X ⥤ SimplicialObject SSet.{u} :=
  SimplicialRigidHypercover.cover₀ ⋙ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.arrowsFunctor ⋙
    (Functor.whiskeringRight _ _ _).obj SimplicialObject.cechNerve ⋙
    (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0)

/-- **The bisimplicial comparison** `π₀ U_{•,•} ⟶ π₀ Č(U_{•,0} → X_•)`. -/
def αB : PB Ω X ⟶ QB Ω X where
  app S := Functor.whiskerRight (SimplicialRigidHypercover.toCechBisimplicial S)
    ((Functor.whiskeringRight _ _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0)
  naturality S S' f := by
    change Functor.whiskerRight (SimplicialRigidHypercover.bisimplicialMap f) _ ≫
        Functor.whiskerRight (SimplicialRigidHypercover.toCechBisimplicial S') _ =
      Functor.whiskerRight (SimplicialRigidHypercover.toCechBisimplicial S) _ ≫
        Functor.whiskerRight (Functor.whiskerRight
          (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.arrowsMap (SimplicialRigidHypercover.cover₀.map f))
          SimplicialObject.cechNerve) _
    rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp,
      SimplicialRigidHypercover.toCechBisimplicial_naturality]

/-- The columns of `PB` are the rigid hypercover types of the evaluations. -/
lemma PB_col (S : SimplicialRigidHypercover Ω X) (p : ℕ) :
    (PB Ω X).obj S _⦋p⦌ = ColumnLift.Pf ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).obj S) := rfl

/-- The columns of `QB` are the Čech types of the degree-`0` covers of the evaluations. -/
lemma QB_col (S : SimplicialRigidHypercover Ω X) (p : ℕ) :
    (QB Ω X).obj S _⦋p⦌ = ColumnLift.Qf ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).obj S) := rfl

lemma αB_col (S : SimplicialRigidHypercover Ω X) (p : ℕ) :
    ((αB Ω X).app S).app (op ⦋p⦌) =
      ColumnLift.αf ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).obj S) := rfl

lemma PB_map_col {S S' : SimplicialRigidHypercover Ω X} (f : S' ⟶ S) (p : ℕ) :
    ((PB Ω X).map f).app (op ⦋p⦌) =
      (hypPro Ω (X.obj (op ⦋p⦌))).F.map ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).map f) := rfl

lemma QB_map_col {S S' : SimplicialRigidHypercover Ω X} (f : S' ⟶ S) (p : ℕ) :
    ((QB Ω X).map f).app (op ⦋p⦌) =
      (midPro Ω (X.obj (op ⦋p⦌))).F.map ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).map f) := rfl

section ColRel

variable {Ω X} [IsSepClosed Ω] {N : ℕ}

omit [IsSepClosed Ω] in
lemma αf_natural {Y : Scheme.{u}} [IsLocallyNoetherian Y] {R'' R' : PointedRigidHypercover Ω Y}
    (κ : R'' ⟶ R') :
    (hypPro Ω Y).F.map κ ≫ ColumnLift.αf R' = ColumnLift.αf R'' ≫ (midPro Ω Y).F.map κ :=
  (Functor.whiskerLeft (ObjectProperty.ι _) (RigidHypercover.toCech Ω Y)).naturality κ

include Ω in
/-- A refinement in `HRRₚ(X_p)` of an evaluation lifts to a refinement in `HRRₚ(X_•)`. -/
lemma exists_lift (p : ℕ) {S : SimplicialRigidHypercover Ω X}
    {R' : PointedRigidHypercover Ω (X.obj (op ⦋p⦌))}
    (k : R' ⟶ (SimplicialRigidHypercover.eval Ω X ⦋p⦌).obj S) :
    ∃ (T : SimplicialRigidHypercover Ω X) (t : T ⟶ S)
      (κ : (SimplicialRigidHypercover.eval Ω X ⦋p⦌).obj T ⟶ R'),
      κ ≫ k = (SimplicialRigidHypercover.eval Ω X ⦋p⦌).map t := by
  let S'' := SimplicialRigidHypercover.extend ⦋p⦌ R'
  let T := IsCofiltered.min S S''
  exact ⟨T, IsCofiltered.minToLeft S S'',
    (SimplicialRigidHypercover.eval Ω X ⦋p⦌).map (IsCofiltered.minToRight S S'') ≫
      ObjectProperty.homMk (SimplicialRigidHypercover.extendHom ⦋p⦌ R'), Subsingleton.elim _ _⟩

/-- **The column lifting property** for the bisimplicial comparison, in a degree `p` with
truncated Čech refinement. -/
theorem colRel (p : ℕ)
    (hΩ₀ : ∀ z : X.obj (op ⦋p⦌), Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
    (hT : TruncCechRefine Ω (X.obj (op ⦋p⦌)) N) (E : SSet.{u}) [KanComplex E]
    [SimplicialObject.IsCoskeletal E N] : Fat.ColRel (αB Ω X) p E := by
  intro S L K b a HK h0 h1
  obtain ⟨R', k, c, H, e1, e2, e3, e4⟩ := ColumnLift.relLift (E := E) (L := L) hΩ₀ hT K
    ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).obj S) b a HK h0 h1
  obtain ⟨T, t, κ, hκ⟩ := exists_lift p k
  have hκP : (hypPro Ω (X.obj (op ⦋p⦌))).F.map κ ≫ (hypPro Ω (X.obj (op ⦋p⦌))).F.map k =
      (hypPro Ω (X.obj (op ⦋p⦌))).F.map ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).map t) := by
    rw [← Functor.map_comp, hκ]
  have hκQ : (midPro Ω (X.obj (op ⦋p⦌))).F.map κ ≫ (midPro Ω (X.obj (op ⦋p⦌))).F.map k =
      (midPro Ω (X.obj (op ⦋p⦌))).F.map ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).map t) := by
    rw [← Functor.map_comp, hκ]
  refine ⟨T, t, ((midPro Ω (X.obj (op ⦋p⦌))).F.map κ ▷ L) ≫ c,
    (((hypPro Ω (X.obj (op ⦋p⦌))).F.map κ ▷ L) ▷ Δ[1]) ≫ H, ?_, ?_, ?_, ?_⟩
  · change (ColumnLift.Qf ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).obj T) ◁ K.ι) ≫
        ((midPro Ω (X.obj (op ⦋p⦌))).F.map κ ▷ L) ≫ c =
      ((midPro Ω (X.obj (op ⦋p⦌))).F.map ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).map t) ▷
        (K : SSet.{u})) ≫ a
    rw [whisker_exchange_assoc, e1, ← hκQ, comp_whiskerRight]
    exact (Category.assoc _ _ _).symm
  · change ι₀ ≫ (((hypPro Ω (X.obj (op ⦋p⦌))).F.map κ ▷ L) ▷ Δ[1]) ≫ H =
      ((hypPro Ω (X.obj (op ⦋p⦌))).F.map ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).map t) ▷ L) ≫ b
    rw [ι₀_comp_assoc, e2, ← hκP, comp_whiskerRight]
    exact (Category.assoc _ _ _).symm
  · change ι₁ ≫ (((hypPro Ω (X.obj (op ⦋p⦌))).F.map κ ▷ L) ▷ Δ[1]) ≫ H =
      (ColumnLift.αf ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).obj T) ▷ L) ≫
        ((midPro Ω (X.obj (op ⦋p⦌))).F.map κ ▷ L) ≫ c
    rw [ι₁_comp_assoc, e3, ← comp_whiskerRight_assoc, αf_natural κ, comp_whiskerRight_assoc]
  · change ((ColumnLift.Pf ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).obj T) ◁ K.ι) ▷ Δ[1]) ≫
        (((hypPro Ω (X.obj (op ⦋p⦌))).F.map κ ▷ L) ▷ Δ[1]) ≫ H =
      (((hypPro Ω (X.obj (op ⦋p⦌))).F.map ((SimplicialRigidHypercover.eval Ω X ⦋p⦌).map t) ▷
        (K : SSet.{u})) ▷ Δ[1]) ≫ HK
    rw [← comp_whiskerRight_assoc, whisker_exchange, comp_whiskerRight_assoc, e4, ← hκP,
      comp_whiskerRight, comp_whiskerRight]
    exact (Category.assoc _ _ _).symm

end ColRel

/-! ### Fat lifting for the simplicial-scheme comparison -/

section Main

open Fat

variable {Ω X} [IsSepClosed Ω] {N : ℕ}

/-- **Relative homotopy lifting for fat families over the bisimplicial comparison.** Only the
columns `X_p`, `p ≤ N`, need truncated Čech refinement. -/
theorem fatRelSimp
    (hΩ₀ : ∀ p ≤ N, ∀ z : X.obj (op ⦋p⦌),
      Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
    (hT : ∀ p ≤ N, TruncCechRefine Ω (X.obj (op ⦋p⦌)) N)
    {E : SSet.{u}} [KanComplex E] [SimplicialObject.IsCoskeletal E N] (e₀ : E _⦋0⦌)
    {L : SSet.{u}} (K : L.Subcomplex) {S : SimplicialRigidHypercover Ω X}
    {b : FatFam ((PB Ω X).obj S) L E} {a : FatFam ((QB Ω X).obj S) (K : SSet.{u}) E}
    {HK : FatFam ((PB Ω X).obj S) ((K : SSet.{u}) ⊗ Δ[1]) E}
    (hb : CompatAll b) (ha : CompatAll a) (hHK : CompatAll HK) (h0 : par ι₀ HK = par K.ι b)
    (h1 : par ι₁ HK = pull ((αB Ω X).app S) a) :
    ∃ (S' : SimplicialRigidHypercover Ω X) (h : S' ⟶ S) (c : FatFam ((QB Ω X).obj S') L E)
      (H : FatFam ((PB Ω X).obj S') (L ⊗ Δ[1]) E),
      CompatAll c ∧ CompatAll H ∧ par K.ι c = pull ((QB Ω X).map h) a ∧
      par ι₀ H = pull ((PB Ω X).map h) b ∧ par ι₁ H = pull ((αB Ω X).app S') c ∧
      par (K.ι ▷ Δ[1]) H = pull ((PB Ω X).map h) HK :=
  fatRel e₀ (fun p hp => colRel p (hΩ₀ p hp) (hT p hp) E) hb ha hHK h0 h1

end Main

end FatSimplicial

end StableAdams.EtaleHomotopyType
