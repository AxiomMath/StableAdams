module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.Window
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.CompressionBaseCase
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.EndpointAction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.NerveZigzag
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The parameterized backward identity insertion: functor, nerve zigzags, target

The parts of the backward identity insertion equivalence that concern the
actual insertion functor. Fix the stipulated simplicial model category `M`, `C = 𝓜_cf`
(`SimplicialModelFunctionComplex.McfS M`), `q`, bifibrant `X, Y`, and the strict constant marking `W_q`
(`FixedWordRoofCompression.RC.Wq' q`: the constant `q`-simplices of ordinary weak maps).

* `insEqF`: for every insertion `I : FixedWordRoofCompression.HD.Ins s' s` (word map missing one position), the
  actual word-map functor `wordMap W I.map` **equals** the identity-column insertion functor
  `FreeFactorHammockSplitting.Ins.insF I` (generic relative categories; `functor_eq_of_eqToHom_nat`);
* `Iins q i j X Y : 𝒲_q(- +^{i+j} -; X, Y) ⥤ 𝒲_q(- +^i - +^j -; X, Y)`, the actual insertion of
  the identity backward arrow (`FreeFactorHammockSplitting.NR.insIns i j`), for all `i, j ≥ 0` (zero-length runs
  included);
* the marked-only categories: `Iins` preserves marked-only hammocks (`Iins_markedOnly`), giving
  `IinsM` with `IinsM ⋙ ι = ι ⋙ Iins` strictly (`IinsM_incl`);
* `NatZigzag`: functors joined by a finite zigzag of natural transformations have nerve maps
  joined by a finite zigzag of actual `Δ[1]` cylinders (`zigzag_nerve_of_natZigzag`); hence a
  functor with an inverse up to such zigzags is a weak equivalence on nerves
  (`weak_of_natZigzag_inverse`, the all-component inference of the proof, via
  `RestrictedEndRoofComparison.NZ.weak_of_isZigzagInverse`);
* `BwdInsTarget`: the exact statement of the equivalence (not proved here).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial

universe v u w

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.BwdIns

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (ZigzagHomotopic IsZigzagInverse markedOnly WqMarked)

/-! ### Functors joined by `eqToHom` transformations are equal -/

section Generic

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

lemma heq_of_conj {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'} (h1 : a = a') (h2 : b = b')
    (h : f ≫ eqToHom h2 = eqToHom h1 ≫ g) : HEq f g := by
  subst h1 h2
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  subst h; rfl

/-- **A natural transformation of hammock functors whose components are all `eqToHom`s is an
equality of functors.** -/
theorem functor_eq_of_eqToHom_nat {𝒞 : Type*} [Category 𝒞] {s : SWord} {x y : C}
    {F G : 𝒞 ⥤ Ham W s x y} (α : F ⟶ G)
    (e : ∀ A k, (F.obj A).G.obj k = (G.obj A).G.obj k)
    (he : ∀ A k, ((α.app A : HamHom _ _).v k) = eqToHom (e A k)) : F = G := by
  have hobj : ∀ A, F.obj A = G.obj A := fun A => Ham.ext (pre_hext (e A) fun {i j} f => by
    refine heq_of_conj (e A i) (e A j) ?_
    have := (α.app A : HamHom _ _).nat f
    rwa [he, he] at this)
  fapply CategoryTheory.Functor.ext
  · exact hobj
  · intro A A' φ
    ext k
    rw [comp_v, comp_v, eqToHom_v (hobj A), eqToHom_v (hobj A').symm]
    have := congrArg (fun t => (t : HamHom _ _).v k) (α.naturality φ)
    simp only [comp_v, he] at this
    rw [← Category.assoc, ← this]
    simp

/-- **The actual word-map functor of an insertion is the identity-column insertion functor.** -/
theorem insEqF {s' s : SWord} (I : Ins s' s) (x y : C) : wordMap W I.map x y = insF I x y := by
  have h := functor_eq_of_eqToHom_nat (insHom I (dataOf (𝟭 (Ham W s' x y))))
    (fun A k => congrArg ((dataOf (𝟭 (Ham W s' x y))).ob A) (I.vmap_eq k)) (fun _ _ => rfl)
  rw [mkF_dataOf] at h
  exact h

/-! ### Word maps preserve all-marked hammocks -/

lemma insIns_m (i j : ℕ) : (insIns i j).m = i + 1 := rfl

/-- Word maps preserve hammocks all of whose columns are marked. -/
lemma lift_mem_all {s : SWord} (G : Vtx s ⥤q C) (hG : ∀ {i j : Vtx s} (e : i ⟶ j), W (G.map e))
    {i j : Vtx s} (p : Quiver.Path i j) : W ((Paths.lift G).map p) := by
  induction p with
  | nil => rw [Paths.lift_nil]; exact W.id_mem _
  | cons p e ih =>
    rw [Paths.lift_cons]
    exact W.comp_mem _ _ ih (hG e)

lemma wordMap_allMarked {a b : SWordCat} (α : a ⟶ b) {x y : C} (A : Ham W a x y)
    (hA : ∀ {i j : Vtx a} (e : i ⟶ j), W (A.G.map e)) {i j : Vtx b} (e : i ⟶ j) :
    W (((wordMap W α x y).obj A).G.map e) := by
  rw [wm_map]
  exact lift_mem_all A.G hA _

end Generic

/-! ### Functors joined by zigzags of natural transformations -/

section Zigzag

variable {𝒞 𝒟 : Type u} [Category.{v} 𝒞] [Category.{v} 𝒟]

/-- Two functors joined by a finite zigzag of natural transformations (directions may
alternate). -/
def NatZigzag (F G : 𝒞 ⥤ 𝒟) : Prop := Relation.EqvGen (fun F G => Nonempty (F ⟶ G)) F G

/-- **Nerves of a zigzag of natural transformations are a zigzag of actual `Δ[1]`
cylinders.** -/
theorem zigzag_nerve_of_natZigzag {F G : 𝒞 ⥤ 𝒟} (h : NatZigzag F G) :
    ZigzagHomotopic (nerveMap F) (nerveMap G) := by
  induction h with
  | rel F G hFG => exact Relation.EqvGen.rel _ _ (RestrictedEndRoofComparison.NZ.cyl_natHtpy hFG.some)
  | refl F => exact Relation.EqvGen.refl _
  | symm F G _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans F G H _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma nerveMap_comp' {ℰ : Type u} [Category.{v} ℰ] (F : 𝒞 ⥤ 𝒟) (G : 𝒟 ⥤ ℰ) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G := rfl

lemma nerveMap_id' : nerveMap (𝟭 𝒞) = 𝟙 (nerve 𝒞) := rfl

/-- **An inverse up to finite zigzags of natural transformations gives an inverse of the nerve
maps up to finite zigzags of actual simplicial homotopies; in particular the nerve map is a weak
equivalence** (using every component and basepoint, via `RestrictedEndRoofComparison.NZ.weak_of_isZigzagInverse`). -/
theorem weak_of_natZigzag_inverse {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (h1 : NatZigzag (F ⋙ G) (𝟭 𝒞))
    (h2 : NatZigzag (G ⋙ F) (𝟭 𝒟)) :
    IsZigzagInverse (nerveMap F) (nerveMap G) ∧ SSetW.IsWeakEquivalence (nerveMap F) ∧
      SSetW.IsWeakEquivalence (nerveMap G) := by
  have hi : IsZigzagInverse (nerveMap F) (nerveMap G) :=
    ⟨zigzag_nerve_of_natZigzag h1, zigzag_nerve_of_natZigzag h2⟩
  exact ⟨hi, RestrictedEndRoofComparison.NZ.weak_of_isZigzagInverse hi,
    RestrictedEndRoofComparison.NZ.weak_of_isZigzagInverse ⟨hi.2, hi.1⟩⟩

end Zigzag

/-! ### The parameterized insertion in `(𝓜_cf)_q` -/

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

/-- `𝒲_q(s; X, Y)` for `C = 𝓜_cf`. -/
abbrev Z (q : ℕ) (s : SWord) (X Y : McfS M) : Type _ :=
  Ham (Wq' (M := M) q) s (toDeg q X) (toDeg q Y)

/-- **The actual backward identity insertion**
`I : 𝒲_q(- +^{i+j} -; X, Y) ⥤ 𝒲_q(- +^i - +^j -; X, Y)`. -/
abbrev Iins (q i j : ℕ) (X Y : McfS M) : Z q (mpm (i + j)) X Y ⥤ Z q (mpm2 i j) X Y :=
  wordMap (Wq' q) (insIns i j).map (toDeg q X) (toDeg q Y)

lemma Iins_eq_insF (q i j : ℕ) (X Y : McfS M) :
    Iins q i j X Y = insF (insIns i j) (toDeg q X) (toDeg q Y) := insEqF _ _ _

/-- **The insertion preserves marked-only hammocks.** -/
theorem Iins_markedOnly (q i j : ℕ) (X Y : McfS M) (A : Z q (mpm (i + j)) X Y)
    (hA : markedOnly (Wc M) q (mpm (i + j)) (toDeg q X) (toDeg q Y) A) :
    markedOnly (Wc M) q (mpm2 i j) (toDeg q X) (toDeg q Y) ((Iins q i j X Y).obj A) :=
  fun e => wordMap_allMarked _ A hA e

/-- **The marked-only insertion.** -/
def IinsM (q i j : ℕ) (X Y : McfS M) :
    WqMarked (Wc M) q (mpm (i + j)) (toDeg q X) (toDeg q Y) ⥤
      WqMarked (Wc M) q (mpm2 i j) (toDeg q X) (toDeg q Y) :=
  ObjectProperty.lift _ ((markedOnly (Wc M) q _ _ _).ι ⋙ Iins q i j X Y)
    fun A => Iins_markedOnly q i j X Y A.obj A.property

/-- The marked-only insertion is the restriction of the ambient one. -/
theorem IinsM_incl (q i j : ℕ) (X Y : McfS M) :
    IinsM q i j X Y ⋙ (markedOnly (Wc M) q _ _ _).ι =
      (markedOnly (Wc M) q _ _ _).ι ⋙ Iins q i j X Y := rfl

/-! ### The exact target statement -/

/-- The target statement: for all
`q, i, j ≥ 0` and bifibrant `X, Y`, the actual insertion `I` has an inverse functor `R` (an
ordinary functor at fixed `q`) up to finite zigzags of natural transformations, whose nerves are
actual simplicial homotopies, and `N I` is a weak equivalence; the same holds in the marked-only
categories with an inverse `R_m`; and the two inverses are linked, after inclusion, by an actual
natural marked span `R_m ⋙ ι ← H → ι ⋙ R`. -/
def BwdInsTarget (M : Type u) [Category.{v} M] [ModelCategory M] [SimplicialCategory M] : Prop :=
  ∀ (q i j : ℕ) (X Y : McfS M),
    ∃ (R : Z q (mpm2 i j) X Y ⥤ Z q (mpm (i + j)) X Y)
      (Rm : WqMarked (Wc M) q (mpm2 i j) (toDeg q X) (toDeg q Y) ⥤
        WqMarked (Wc M) q (mpm (i + j)) (toDeg q X) (toDeg q Y))
      (H : WqMarked (Wc M) q (mpm2 i j) (toDeg q X) (toDeg q Y) ⥤ Z q (mpm (i + j)) X Y),
      NatZigzag (Iins q i j X Y ⋙ R) (𝟭 _) ∧ NatZigzag (R ⋙ Iins q i j X Y) (𝟭 _) ∧
      IsZigzagInverse (nerveMap (Iins q i j X Y)) (nerveMap R) ∧
      SSetW.IsWeakEquivalence (nerveMap (Iins q i j X Y)) ∧
      NatZigzag (IinsM q i j X Y ⋙ Rm) (𝟭 _) ∧ NatZigzag (Rm ⋙ IinsM q i j X Y) (𝟭 _) ∧
      IsZigzagInverse (nerveMap (IinsM q i j X Y)) (nerveMap Rm) ∧
      SSetW.IsWeakEquivalence (nerveMap (IinsM q i j X Y)) ∧
      Nonempty (H ⟶ Rm ⋙ (markedOnly (Wc M) q _ _ _).ι) ∧
      Nonempty (H ⟶ (markedOnly (Wc M) q _ _ _).ι ⋙ R)

/-- The weak-equivalence and homotopy-inverse clauses follow from the natural zigzags. -/
theorem target_of_natZigzags {q i j : ℕ} {X Y : McfS M}
    (R : Z q (mpm2 i j) X Y ⥤ Z q (mpm (i + j)) X Y)
    (h1 : NatZigzag (Iins q i j X Y ⋙ R) (𝟭 _)) (h2 : NatZigzag (R ⋙ Iins q i j X Y) (𝟭 _)) :
    IsZigzagInverse (nerveMap (Iins q i j X Y)) (nerveMap R) ∧
      SSetW.IsWeakEquivalence (nerveMap (Iins q i j X Y)) :=
  ⟨(weak_of_natZigzag_inverse h1 h2).1, (weak_of_natZigzag_inverse h1 h2).2.1⟩

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.BwdIns
