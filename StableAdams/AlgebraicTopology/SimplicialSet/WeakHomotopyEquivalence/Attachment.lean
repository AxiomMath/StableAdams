module

public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.LatchingUnion
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FilteredColimit
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Attaching along a preimage, and comparison of attachments

Generic, for simplicial sets in `SSet.{u}`.

* `att F φ`: for a subcomplex `F ⊆ S` and a map `φ : B ⟶ S`, the attaching locus `φ⁻¹ F ⊆ B`;
* **`attach_isPushout`**: if `F ≤ G`, `φ` lands in `G`, `G ≤ F ⊔ range φ`, and `φ` is
  injective off `φ⁻¹ F` (levelwise), then
  `φ⁻¹ F ⟶ B`, `φ⁻¹ F ⟶ F`, `B ⟶ G`, `F ⟶ G` is a pushout square;
* **`attach_weak`**: a map `g : S ⟶ S'` compatible with two such attachments (and a map
  `β : B ⟶ B'` over `g`) restricts to a weak equivalence `G ⟶ G'` as soon as it does so on
  `F ⟶ F'`, on the attaching loci, and `β` is weak (gluing lemma);
* **`weak_of_filtration`**: a map compatible with exhaustive increasing `ℕ`-filtrations by
  subcomplexes, weak on every stage, is weak (filtered unions).

These are the homotopy-theoretic steps of a word filtration in which stage `k + 1` is obtained
from stage `k` by attaching the products of blocks and new letters along the locus where some
letter lies in the boundary.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization

open StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch

section Attach

variable {S : SSet.{u}} (F : S.Subcomplex) {B : SSet.{u}} (φ : B ⟶ S)

/-- **The attaching locus** `φ⁻¹ F ⊆ B`. -/
abbrev att : B.Subcomplex := F.preimage φ

/-- `φ⁻¹ F ⟶ F`. -/
def attL : (att F φ : SSet.{u}) ⟶ (F : SSet.{u}) :=
  SSet.Subcomplex.lift ((att F φ).ι ≫ φ) (by rintro k _ ⟨x, rfl⟩; exact x.2)

@[reassoc (attr := simp)]
lemma attL_ι : attL F φ ≫ F.ι = (att F φ).ι ≫ φ := rfl

variable (G : S.Subcomplex)

/-- `B ⟶ G`. -/
def attR (hφ : SSet.Subcomplex.range φ ≤ G) : B ⟶ (G : SSet.{u}) :=
  SSet.Subcomplex.lift φ hφ

@[reassoc (attr := simp)]
lemma attR_ι (hφ : SSet.Subcomplex.range φ ≤ G) : attR φ G hφ ≫ G.ι = φ := rfl

/-- Levelwise pushout from levelwise pushouts. -/
lemma isPushout_of_app {A₁ A₂ A₃ A₄ : SSet.{u}} {t : A₁ ⟶ A₂} {l : A₁ ⟶ A₃} {r : A₂ ⟶ A₄}
    {b : A₃ ⟶ A₄} (w : t ≫ r = l ≫ b)
    (h : ∀ n, IsPushout (t.app n) (l.app n) (r.app n) (b.app n)) : IsPushout t l r b where
  w := w
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun n =>
    (PushoutCocone.isColimitMapCoconeEquiv _ _).2 (h n).isColimit⟩

/-- **Attaching along a preimage is a pushout.** -/
theorem attach_isPushout (hFG : F ≤ G) (hφ : SSet.Subcomplex.range φ ≤ G)
    (hcov : G ≤ F ⊔ SSet.Subcomplex.range φ)
    (hinj : ∀ (n : SimplexCategoryᵒᵖ) (b b' : B.obj n), b ∉ (att F φ).obj n →
      b' ∉ (att F φ).obj n → φ.app n b = φ.app n b' → b = b') :
    IsPushout (att F φ).ι (attL F φ) (attR φ G hφ) (SSet.Subcomplex.homOfLE hFG) := by
  refine isPushout_of_app ?_ fun n => ?_
  · rw [← cancel_mono G.ι]
    rfl
  refine IsPushout.flip ?_
  have hmono : Mono ((SSet.Subcomplex.homOfLE hFG).app n) :=
    (NatTrans.mono_iff_mono_app _).1 (SSet.Subcomplex.mono_homOfLE hFG) n
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext x
      rfl
    · rintro x y ⟨-, h⟩
      exact Subtype.ext h
    · intro x b hxb
      have hb : b ∈ (att F φ).obj n := by
        have h1 := congrArg Subtype.val hxb
        change x.1 = φ.app n b at h1
        change φ.app n b ∈ F.obj n
        rw [← h1]; exact x.2
      refine ⟨⟨b, hb⟩, ?_, rfl⟩
      apply Subtype.ext
      have h1 := congrArg Subtype.val hxb
      exact h1.symm
  · ext z
    simp only [Set.sup_eq_union, Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    have hz := hcov n z.2
    rcases hz with hz | ⟨b, hb⟩
    · exact Or.inl ⟨⟨z.1, hz⟩, rfl⟩
    · exact Or.inr ⟨b, Subtype.ext hb⟩
  · intro b b' hb hb' h
    refine hinj n b b' (fun hm => hb ⟨⟨b, hm⟩, rfl⟩) (fun hm => hb' ⟨⟨b', hm⟩, rfl⟩) ?_
    exact congrArg Subtype.val h

end Attach

section Compare

variable {S S' : SSet.{u}} (g : S ⟶ S') {F G : S.Subcomplex} {B : SSet.{u}} {φ : B ⟶ S}
  {F' G' : S'.Subcomplex} {B' : SSet.{u}} {φ' : B' ⟶ S'} (β : B ⟶ B')

lemma att_le (hβ : β ≫ φ' = φ ≫ g) (hF : F ≤ F'.preimage g) :
    att F φ ≤ (att F' φ').preimage β := by
  intro n b hb
  change φ'.app n (β.app n b) ∈ F'.obj n
  have h1 : φ'.app n (β.app n b) = g.app n (φ.app n b) := by
    have := congrArg (fun f => f.app n b) hβ
    exact this
  rw [h1]
  exact hF n hb

/-- **Comparison of attachments.** -/
theorem attach_weak (hFG : F ≤ G) (hφ : SSet.Subcomplex.range φ ≤ G)
    (hcov : G ≤ F ⊔ SSet.Subcomplex.range φ)
    (hinj : ∀ (n : SimplexCategoryᵒᵖ) (b b' : B.obj n), b ∉ (att F φ).obj n →
      b' ∉ (att F φ).obj n → φ.app n b = φ.app n b' → b = b')
    (hFG' : F' ≤ G') (hφ' : SSet.Subcomplex.range φ' ≤ G')
    (hcov' : G' ≤ F' ⊔ SSet.Subcomplex.range φ')
    (hinj' : ∀ (n : SimplexCategoryᵒᵖ) (b b' : B'.obj n), b ∉ (att F' φ').obj n →
      b' ∉ (att F' φ').obj n → φ'.app n b = φ'.app n b' → b = b')
    (hβ : β ≫ φ' = φ ≫ g) (hF : F ≤ F'.preimage g) (hG : G ≤ G'.preimage g)
    (wF : SSetW.IsWeakEquivalence (res g F F' hF))
    (wA : SSetW.IsWeakEquivalence (res β (att F φ) (att F' φ') (att_le g β hβ hF)))
    (wB : SSetW.IsWeakEquivalence β) :
    SSetW.IsWeakEquivalence (res g G G' hG) := by
  refine SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout (attach_isPushout F φ G hFG hφ hcov hinj)
    (attach_isPushout F' φ' G' hFG' hφ' hcov' hinj') (res β _ _ (att_le g β hβ hF)) β
    (res g F F' hF) (res g G G' hG) rfl ?_ ?_ (res_homOfLE g _ _ _ _) wA wB wF
  · rw [← cancel_mono F'.ι]
    simp only [Category.assoc, res_ι, attL_ι, res_ι_assoc]
    rw [attL_ι_assoc, hβ]
  · rw [← cancel_mono G'.ι]
    simp only [Category.assoc, res_ι, attR_ι, attR_ι_assoc]
    exact hβ.symm

end Compare

section Filtration

/-- **Exhaustive filtrations**: a map weak on every stage of compatible exhaustive increasing
`ℕ`-filtrations is weak. -/
theorem weak_of_filtration {S S' : SSet.{u}} (g : S ⟶ S') (F : ℕ → S.Subcomplex)
    (F' : ℕ → S'.Subcomplex) (hF : Monotone F) (hF' : Monotone F') (htop : ⨆ k, F k = ⊤)
    (htop' : ⨆ k, F' k = ⊤) (hle : ∀ k, F k ≤ (F' k).preimage g)
    (hw : ∀ k, SSetW.IsWeakEquivalence (res g (F k) (F' k) (hle k))) :
    SSetW.IsWeakEquivalence g := by
  let A : ULift.{u} ℕ → S.Subcomplex := fun i => F i.down
  let A' : ULift.{u} ℕ → S'.Subcomplex := fun i => F' i.down
  have hA : Monotone A := fun i j h => hF h
  have hA' : Monotone A' := fun i j h => hF' h
  have hU := PuncturedCellRetraction.isWeakEquivalence_unionMap A hA A' hA' (fun i => res g (A i) (A' i) (hle i.down))
    (fun i j h => res_homOfLE g _ _ _ _) (fun i => hw i.down)
  have eA : ⨆ i, A i = ⊤ := by
    rw [← htop]
    exact le_antisymm (iSup_le fun i => le_iSup F i.down) (iSup_le fun k => le_iSup A ⟨k⟩)
  have eA' : ⨆ i, A' i = ⊤ := by
    rw [← htop']
    exact le_antisymm (iSup_le fun i => le_iSup F' i.down) (iSup_le fun k => le_iSup A' ⟨k⟩)
  have hsup : (⨆ i, A i) ≤ (⨆ i, A' i).preimage g := by
    rw [eA, eA']; intro n x _; trivial
  have e1 : PuncturedCellRetraction.unionMap A hA A' hA' (fun i => res g (A i) (A' i) (hle i.down))
      (fun i j h => res_homOfLE g _ _ _ _) = res g _ _ hsup := by
    apply (PuncturedCellRetraction.isColimitUnionCocone A hA).hom_ext
    intro i
    refine (PuncturedCellRetraction.homOfLE_unionMap A hA A' hA' _ _ i).trans ?_
    rfl
  rw [e1] at hU
  have htopw : SSetW.IsWeakEquivalence (res g ⊤ ⊤ (by intro n x _; trivial)) :=
    res_congr g eA eA' _ _ hU
  have hsq : (⊤ : S.Subcomplex).ι ≫ g = res g ⊤ ⊤ (by intro n x _; trivial) ≫
      (⊤ : S'.Subcomplex).ι := rfl
  have hι : ∀ {T : SSet.{u}}, SSetW.IsWeakEquivalence (⊤ : T.Subcomplex).ι := fun {T} =>
    SSetW.isWeakEquivalence_of_isIso (SSet.Subcomplex.topIso T).hom
  have h2 : SSetW.IsWeakEquivalence ((⊤ : S.Subcomplex).ι ≫ g) := by
    rw [hsq]; exact htopw.comp hι
  exact SSetW.IsWeakEquivalence.of_comp_right hι h2

end Filtration

end StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization
