module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Reedy
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ConstantReedyFibrant
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Colimits of proper signed-word diagrams are homotopy invariant


* `mono_latchMap_of_isProper`: a proper diagram `P : Π ⥤ sSet` has monomorphic latching maps for
  the Reedy structure `piReedy` (surjections inverse, injections direct): two representatives
  over proper injections with the same image in `P(x)` both come from the intersection subword,
  by the intersection clause of properness and injectivity of the injection maps;
* `isWeakEquivalence_colimMap_of_isProper`: **a natural transformation of proper `Π` diagrams which
  is objectwise a weak equivalence induces a weak equivalence of their actual colimits.**

The proof does not use a length filtration `L_n P` by pushouts along
alternating words: it uses the Reedy structure of `Π`,
Reedy cofibrancy of proper diagrams, Reedy fibrancy of constant diagrams (the run contraction is
terminal in each nonempty matching index) and the homotopy invariance of Reedy colimits
(`SimplicialModelFunctionComplex.isWeakEquivalence_colimMap`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy
  StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.Diagonal

/-- A subset of the image of an injection lifts through it. -/
lemma exists_lift_subword {a x : SWordCat} (α : a ⟶ x) (hα : Function.Injective α.f)
    (S : Finset (Fin x.n)) (hS : S ⊆ img α) :
    ∃ β : (subword x S : SWordCat) ⟶ a, β ≫ α = subwordIncl x S ∧ Function.Injective β.f := by
  have hmem : ∀ k : Fin (subword x S).n, ∃ i, α.f i = (subwordIncl x S).f k := fun k => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hS (S.orderEmbOfFin_mem rfl (show Fin S.card from k)))
    exact ⟨i, hi⟩
  choose g hg using hmem
  have hsm : StrictMono α.f := α.mono.strictMono_of_injective hα
  refine ⟨⟨g, fun k k' hkk' => ?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [← hsm.le_iff_le, hg k, hg k']
    exact (subwordIncl x S).mono hkk'
  · rw [← α.sign (g k), hg k]
    rfl
  · apply SWord.Hom.ext
    funext k
    exact hg k
  · intro k k' h
    apply (subwordIncl_injective x S)
    rw [← hg k, ← hg k']
    exact congrArg α.f h

/-- The intersection subword of two proper injections, as a latching object. -/
lemma not_identities_subwordIncl {a x : SWordCat} (α : a ⟶ x) (hα : Function.Injective α.f)
    (hne : ¬ identities SWordCat α) (S : Finset (Fin x.n)) (hS : S ⊆ img α) :
    ¬ identities SWordCat (subwordIncl x S) := by
  apply not_identities_of_n_ne
  intro h
  have h1 : S.card ≤ (img α).card := Finset.card_le_card hS
  have h2 : (img α).card = a.n := by
    rw [Finset.card_image_of_injective _ hα]; simp
  have h3 := n_lt_of_inj α hα hne
  change S.card = x.n at h
  omega

/-- **Proper diagrams have monomorphic latching maps.** -/
theorem mono_latchMap_of_isProper {P : SWordCat ⥤ SSet.{u}} (hP : IsProper P) (x : SWordCat) :
    Mono (latchMap piReedy P x) := by
  rw [NatTrans.mono_iff_mono_app]
  intro q
  rw [mono_iff_injective]
  let G := latchDiag piReedy (le_refl (piReedy.deg x)) ⋙ restr piReedy P (piReedy.deg x)
  have hq : IsColimit (((evaluation _ _).obj q).mapCocone (colimit.cocone G)) :=
    isColimitOfPreserves _ (colimit.isColimit G)
  have hmono : ∀ {a b : SWordCat} (α : a ⟶ b), Function.Injective α.f →
      Function.Injective ((P.map α).app q) := fun α hα => by
    have := hP.1 α hα
    have : Mono ((P.map α).app q) := (NatTrans.mono_iff_mono_app _).1 this q
    exact (mono_iff_injective _).1 this
  -- every representative equals one at the intersection subword
  have key : ∀ (a : LatchObj inj x) (S : Finset (Fin x.n)) (hS : S ⊆ img a.hom)
      (y : (P.obj a.src).obj q) (y₀ : (P.obj (subword x S)).obj q),
      (P.map a.hom).app q y = (P.map (subwordIncl x S)).app q y₀ →
      (colimit.ι G a).app q y =
        (colimit.ι G ⟨_, subwordIncl x S, subwordIncl_injective x S,
          not_identities_subwordIncl a.hom a.dir a.ne S hS⟩).app q y₀ := by
    intro a S hS y y₀ hy
    obtain ⟨β, hβ, hβi⟩ := exists_lift_subword a.hom a.dir S hS
    have hy' : y = (P.map β).app q y₀ := by
      apply hmono a.hom a.dir
      rw [hy, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← P.map_comp, hβ]
    let s₀ : LatchObj inj x := ⟨_, subwordIncl x S, subwordIncl_injective x S,
      not_identities_subwordIncl a.hom a.dir a.ne S hS⟩
    let φ : s₀ ⟶ a := ⟨β, hβi, hβ⟩
    have hw := colimit.w G φ
    rw [hy']
    rw [← hw]
    rfl
  intro z₁ z₂ hz
  obtain ⟨a, y₁, rfl⟩ := Types.jointly_surjective_of_isColimit hq z₁
  obtain ⟨b, y₂, rfl⟩ := Types.jointly_surjective_of_isColimit hq z₂
  have e : ∀ (c : LatchObj inj x) (y : (P.obj c.src).obj q),
      (latchMap piReedy P x).app q ((colimit.ι G c).app q y) = (P.map c.hom).app q y := by
    intro c y
    have := congrArg (fun φ => (φ.app q) y) (latchι_latchMap piReedy P x c)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at this
    exact this
  change (latchMap piReedy P x).app q ((colimit.ι G a).app q y₁) =
    (latchMap piReedy P x).app q ((colimit.ι G b).app q y₂) at hz
  replace hz := (e a y₁).symm.trans (hz.trans (e b y₂))
  let S := img a.hom ∩ img b.hom
  have hmemS : (P.map a.hom).app q y₁ ∈ Set.range ((P.map (subwordIncl x S)).app q) := by
    rw [← hP.2 a.hom b.hom a.dir b.dir q]
    exact ⟨⟨y₁, rfl⟩, ⟨y₂, hz.symm⟩⟩
  obtain ⟨y₀, hy₀⟩ := hmemS
  change (colimit.ι G a).app q y₁ = (colimit.ι G b).app q y₂
  rw [key a S Finset.inter_subset_left y₁ y₀ hy₀.symm,
    key b S Finset.inter_subset_right y₂ y₀ (hz.symm.trans hy₀.symm)]

attribute [local instance] KanQuillen.modelCategory reedySSetModelCategory

/-- A natural transformation `P ⟶ P'` of
proper `Π` diagrams which is objectwise a simplicial weak equivalence induces a weak equivalence
of their actual colimits. -/
theorem isWeakEquivalence_colimMap_of_isProper {P P' : SWordCat ⥤ SSet.{u}} (hP : IsProper P)
    (hP' : IsProper P') (f : P ⟶ P') (hf : ∀ s, SSetW.IsWeakEquivalence (f.app s)) :
    SSetW.IsWeakEquivalence (colimMap f) := by
  let F : ReedyDiagram piReedy SSet.{u} := P
  let G : ReedyDiagram piReedy SSet.{u} := P'
  have : IsCofibrant F := isCofibrant_of_mono_latchMap piReedy F (mono_latchMap_of_isProper hP)
  have : IsCofibrant G := isCofibrant_of_mono_latchMap piReedy G (mono_latchMap_of_isProper hP')
  exact isWeakEquivalence_colimMap constReedyFibrant_piReedy (F := F) (G := G) f hf

end StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord
