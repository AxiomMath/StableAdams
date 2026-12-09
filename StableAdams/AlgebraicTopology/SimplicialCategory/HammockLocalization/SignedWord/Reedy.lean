module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.HammockDiagram
public import Mathlib.AlgebraicTopology.Reedy.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Reedy structure on the signed-word category `Π`

The category `Π` of
signed words (`SignedWordHammockDiagram.SignedWord.SWordCat`) is a Reedy category with degree the length, inverse
maps the surjections and direct maps the injections (`piReedy`): every word map factors uniquely
as a surjection onto its ordered image followed by the image inclusion (`piFact`, `piFact_uniq`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

/-- Surjective word maps. -/
def surj : MorphismProperty SWordCat := fun _ _ α => Function.Surjective (SWord.Hom.f α)

/-- Injective word maps. -/
def inj : MorphismProperty SWordCat := fun _ _ α => Function.Injective (SWord.Hom.f α)

instance : surj.IsMultiplicative where
  id_mem _ := Function.surjective_id
  comp_mem _ _ hf hg := hg.comp hf

instance : inj.IsMultiplicative where
  id_mem _ := Function.injective_id
  comp_mem _ _ hf hg := hg.comp hf

lemma strictMono_of_inj {a b : SWordCat} (α : a ⟶ b) (h : Function.Injective α.f) :
    StrictMono α.f :=
  α.mono.strictMono_of_injective h

/-- A bijective word map is an identity. -/
lemma identities_of_bijective {a b : SWordCat} (α : a ⟶ b) (h : Function.Bijective α.f) :
    identities SWordCat α := by
  have hn : a.n = b.n := by simpa using Fintype.card_congr (Equiv.ofBijective _ h)
  obtain ⟨n, s⟩ := a
  obtain ⟨m, t⟩ := b
  simp only at hn
  subst hn
  have hf : α.f = id := by
    have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ) (k := n) (by simp)
      (f := α.f) (fun _ => Finset.mem_univ _) (strictMono_of_inj α h.1)
    have h2 := Finset.orderEmbOfFin_unique (s := Finset.univ) (k := n) (by simp)
      (f := id) (fun _ => Finset.mem_univ _) strictMono_id
    rw [h1, h2]
  have hst : s = t := by
    funext i
    have := α.sign i
    rw [hf] at this
    exact this.symm
  subst hst
  have : α = 𝟙 _ := SWord.Hom.ext hf
  rw [this]
  exact MorphismProperty.ofHoms.mk _

lemma not_identities_of_n_ne {a b : SWordCat} (α : a ⟶ b) (h : a.n ≠ b.n) :
    ¬ identities SWordCat α := by
  intro hα
  cases hα
  exact h rfl

lemma n_lt_of_surj {a b : SWordCat} (α : a ⟶ b) (hα : surj α) (hne : ¬ identities _ α) :
    b.n < a.n := by
  have hle : b.n ≤ a.n := by simpa using Fintype.card_le_of_surjective _ hα
  refine lt_of_le_of_ne hle fun heq => hne (identities_of_bijective α ?_)
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨hα, by simp [heq]⟩

lemma n_lt_of_inj {a b : SWordCat} (α : a ⟶ b) (hα : inj α) (hne : ¬ identities _ α) :
    a.n < b.n := by
  have hle : a.n ≤ b.n := by simpa using Fintype.card_le_of_injective _ hα
  refine lt_of_le_of_ne hle fun heq => hne (identities_of_bijective α ?_)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hα, by simp [heq]⟩

/-! ### Image factorization -/

section Fact

variable {a b : SWordCat} (α : a ⟶ b)

/-- The image positions of a word map. -/
abbrev img : Finset (Fin b.n) := Finset.univ.image α.f

lemma mem_img (i : Fin a.n) : α.f i ∈ img α := Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The surjection onto the image subword. -/
noncomputable def toImg : a ⟶ (subword b (img α) : SWordCat) where
  f i := ((img α).orderIsoOfFin rfl).symm ⟨α.f i, mem_img α i⟩
  mono i j hij := ((img α).orderIsoOfFin rfl).symm.monotone (by
    change α.f i ≤ α.f j
    exact α.mono hij)
  sign i := by
    change b.s ((img α).orderEmbOfFin rfl (((img α).orderIsoOfFin rfl).symm ⟨α.f i, _⟩)) = _
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    exact α.sign i

lemma toImg_comp : toImg α ≫ subwordIncl b (img α) = α := by
  apply SWord.Hom.ext
  funext i
  change ((img α).orderEmbOfFin rfl (((img α).orderIsoOfFin rfl).symm ⟨α.f i, _⟩)) = α.f i
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

lemma toImg_surj : surj (toImg α) := by
  intro j
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((img α).orderEmbOfFin_mem rfl j)
  refine ⟨i, ?_⟩
  change ((img α).orderIsoOfFin rfl).symm ⟨α.f i, _⟩ = (show Fin (img α).card from j)
  apply ((img α).orderIsoOfFin rfl).injective
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  rw [Finset.coe_orderIsoOfFin_apply]
  exact hi

/-- The image factorization. -/
noncomputable def piFact : surj.MapFactorizationData inj α where
  Z := subword b (img α)
  i := toImg α
  p := subwordIncl b (img α)
  fac := toImg_comp α
  hi := toImg_surj α
  hp := subwordIncl_injective b _

/-- **The image factorization is unique.** -/
lemma piFact_uniq (F : surj.MapFactorizationData inj α) : F = piFact α := by
  obtain ⟨⟨n', s'⟩, i', p', fac', hi', hp'⟩ := F
  have hrange : ∀ q, p'.f q ∈ img α := fun q => by
    obtain ⟨j, rfl⟩ := hi' q
    have : p'.f (i'.f j) = α.f j := congrArg (fun γ => SWord.Hom.f γ j) fac'
    rw [this]
    exact mem_img α j
  have hcard : n' = (img α).card := by
    have h1 : Finset.univ.image p'.f = img α := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
        exact hrange q
      · intro x hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        have : p'.f (i'.f j) = α.f j := congrArg (fun γ => SWord.Hom.f γ j) fac'
        rw [← this]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h2 := Finset.card_image_of_injective Finset.univ hp'
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    rw [← h1, h2]
  subst hcard
  have hp'f : p'.f = (img α).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique (s := img α) (k := (img α).card) rfl (f := p'.f) hrange
      (p'.mono.strictMono_of_injective hp')
  have hs' : s' = fun q => b.s ((img α).orderEmbOfFin rfl q) := by
    funext q
    have := p'.sign q
    rw [hp'f] at this
    exact this.symm
  subst hs'
  have hp : p' = subwordIncl b (img α) := SWord.Hom.ext hp'f
  subst hp
  have hi : i' = toImg α := by
    apply SWord.Hom.ext
    funext j
    apply (subwordIncl_injective b (img α))
    have e1 : (subwordIncl b (img α)).f (i'.f j) = α.f j := congrArg (fun γ => SWord.Hom.f γ j) fac'
    have e2 : (subwordIncl b (img α)).f ((toImg α).f j) = α.f j :=
      congrArg (fun γ => SWord.Hom.f γ j) (toImg_comp α)
    exact e1.trans e2.symm
  subst hi
  rfl

end Fact

/-- **The Reedy structure on `Π`**: degree the length, inverse maps the surjections, direct maps
the injections. -/
noncomputable def piReedy : ReedyStructure surj inj ℕ where
  deg a := a.n
  lt₁ f hf hf' := n_lt_of_surj f hf hf'
  lt₂ f hf hf' := n_lt_of_inj f hf hf'
  nonempty_unique f := ⟨{ default := piFact f, uniq := piFact_uniq f }⟩

end StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord
