module

public import StableAdams.CategoryTheory.Sites.Hypercover.Basic
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Basic
import StableAdams.CategoryTheory.Sites.Hypercover.CoveringPermanence

/- Adapted from the Stacks Project Lean formalization (AxiomMath/stacks-project, revision
   cb8adde2807a287278af6fc53e566f57d64789a2), file `StacksDraft/CategoryTheory/Sites/Hypercovering/Cech.lean`. -/

/-!
# Čech hypercoverings

Let `C` be a site given by a pretopology `J`, let `C` have fibre products and let `X : C`. Let
`{U_i → X}_{i ∈ I}` be a covering family of `X`, viewed as an object `A` of
`SR(C, X) = FormalCoproduct (Over X)`, and let `K_0` be the zero-truncated simplicial object it
gives. The source forms `K = cosk₀ K_0` and shows that `K` is a hypercovering of `X`: its
degree-zero family is the covering family one started with, and all its matching morphisms
`K_{n + 1} ⟶ (cosk_n sk_n K)_{n + 1}` are isomorphisms, hence covering, by Simplicial Tag 018B.
A hypercovering of this form is a *Čech hypercovering* of `X`, and its degree-`n` term is
`{U_{i_0} ×_X ⋯ ×_X U_{i_n} → X}` indexed by `(i_0, …, i_n) ∈ I^{n + 1}`.

## Main definitions

* `IsCechHypercovering`: a simplicial object of `SR(C, X)` is a Čech hypercovering of `X` when
  its degree-zero family covers `X` and it is the zeroth coskeleton of that family, i.e. it is
  isomorphic to `cosk₀ U` for a zero-truncated simplicial object `U` (Tag 01G6).

## Main results

* `isCoveringOver_terminal_from_of_mem`: a family of objects over `X` covers `X` as soon as the
  presieve of its structure morphisms is a covering presieve of `X`.
* `IsCechHypercovering.isHypercovering`: a Čech hypercovering is a hypercovering, the matching
  clauses holding because `cosk₀` is `n`-coskeletal for every `n` (Tag 018B).

## Implementation notes

The degree-zero covering clause is part of `IsCechHypercovering` rather than a consequence of
the remaining data. The reason is a genuine feature of `CategoryTheory.Pretopology`: its
transitivity axiom is stated for `Presieve.bind`, which refines each *arrow* of a covering
presieve, and not for an indexed family. Consequently a covering family of `X` need not stay
covering after replacing its members by isomorphic objects over `X`, because `Presieve.ofArrows`
forgets the index set entirely. A witness, using Mathlib's own `Pretopology.trivial` (coverings
are the singleton presieves of isomorphisms): the two-member family constantly `𝟙 X` has
presieve `{𝟙 X}` and so covers `X`, while an isomorphic family whose two members are distinct
isomorphisms `u₁, u₂ → X` has a two-arrow presieve and does not. Note the two arrows may even
share a domain, so this is not merely about collapsing repeated indices. In the source's indexed
formulation none of this arises, and `K_0` is *equal* to the covering family one started with,
so requiring that `K`'s own degree-zero family covers `X` is the faithful rendering of the
hypothesis of Tag 01G6.

The covering families here are recorded as objects of `SR(C, X)`, their covering `X` being
`IsCoveringOver J (terminal.from ·)` as in `IsHypercovering`.

## References

* [Stacks Project, Tag 01G6](https://stacks.math.columbia.edu/tag/01G6)
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

namespace Stacks.CategoryTheory.Hypercovering

variable {C : Type u} [Category.{v} C]

section Plumbing

/-- Two families of arrows whose objects agree and whose arrows agree up to that identification
generate the same presieve. -/
private theorem ofArrows_congr {T : C} {ι : Type*} {A B : ι → C} (gA : ∀ i, A i ⟶ T)
    (gB : ∀ i, B i ⟶ T) (e : ∀ i, A i = B i) (h : ∀ i, gA i = eqToHom (e i) ≫ gB i) :
    Presieve.ofArrows A gA = Presieve.ofArrows B gB := by
  funext W
  ext k
  constructor
  · rintro ⟨i⟩
    exact Presieve.ofArrows.mk' i (e i) (h i)
  · rintro ⟨i⟩
    refine Presieve.ofArrows.mk' i (e i).symm ?_
    rw [h i]
    simp

/-- The underlying morphism of an `eqToHom` between components of a family of objects
over `X`. -/
private theorem eqToHom_left_congr {X : C} {β : Type*} (Q : β → Over X) {k l : β} (h : k = l) :
    eqToHom (congrArg (fun k ↦ (Q k).left) h) = (eqToHom (congrArg Q h) : Q k ⟶ Q l).left := by
  subst h
  simp

end Plumbing

variable [HasPullbacks C]

section Terminal

variable {X : C}

/-- The terminal object of `SR(C, X)` is the one-member family of a terminal object of
`Over X`. -/
private noncomputable def inclTerminalIso :
    (FormalCoproduct.incl (Over X)).obj (⊤_ (Over X)) ≅ ⊤_ FormalCoproduct.{w} (Over X) :=
  (FormalCoproduct.isTerminalIncl (⊤_ (Over X)) terminalIsTerminal).uniqueUpToIso
    terminalIsTerminal

/-- The terminal object of `SR(C, X)` has at most one index. -/
private instance subsingleton_terminal_I :
    Subsingleton (⊤_ FormalCoproduct.{w} (Over X)).I := by
  have hP : Subsingleton ((FormalCoproduct.incl (Over X)).obj (⊤_ (Over X))).I := by
    dsimp [FormalCoproduct.incl]
    infer_instance
  refine ⟨fun i₁ i₂ ↦ ?_⟩
  calc i₁ = inclTerminalIso.hom.f ((inv inclTerminalIso.hom).f i₁) :=
        (f_inv_f inclTerminalIso.hom i₁).symm
    _ = inclTerminalIso.hom.f ((inv inclTerminalIso.hom).f i₂) :=
        congrArg _ (Subsingleton.elim _ _)
    _ = i₂ := f_inv_f inclTerminalIso.hom i₂

/-- Every component of the terminal object of `SR(C, X)` is a terminal object of `Over X`. -/
private noncomputable def isTerminalTerminalObj (j : (⊤_ FormalCoproduct.{w} (Over X)).I) :
    IsTerminal ((⊤_ FormalCoproduct.{w} (Over X)).obj j) :=
  have : IsIso (inclTerminalIso.{w} (X := X)).inv := inferInstance
  IsTerminal.ofIso terminalIsTerminal (asIso ((inclTerminalIso.{w} (X := X)).inv.φ j)).symm

omit [HasPullbacks C] in
/-- The component over `i` of the morphism to the terminal object of `SR(C, X)`, as the terminal
morphism of `Over X` out of the component. -/
private theorem left_from_eq_eqToHom (Z : FormalCoproduct.{w} (Over X))
    {j : (⊤_ FormalCoproduct.{w} (Over X)).I}
    (hT : IsTerminal ((⊤_ FormalCoproduct.{w} (Over X)).obj j))
    (i : Z.I) (h : (terminal.from Z).f i = j) :
    (hT.from (Z.obj i)).left = ((terminal.from Z).φ i).left ≫
      eqToHom (congrArg (fun k ↦ ((⊤_ FormalCoproduct.{w} (Over X)).obj k).left) h) := by
  rw [eqToHom_left_congr (fun k ↦ (⊤_ FormalCoproduct.{w} (Over X)).obj k) h, ← Over.comp_left]
  exact congrArg Over.Hom.left (hT.hom_ext _ _)

omit [HasPullbacks C] in
/-- A family of objects over `X` covers `X` exactly when the presieve of the terminal morphisms
of `Over X` out of its components is a covering presieve: the index of the terminal object of
`SR(C, X)` being unique, the covering presieve of `terminal.from Z` over it is that one. -/
private theorem ofArrows_terminal_eq (Z : FormalCoproduct.{w} (Over X))
    (j : (⊤_ FormalCoproduct.{w} (Over X)).I)
    (hT : IsTerminal ((⊤_ FormalCoproduct.{w} (Over X)).obj j)) :
    Presieve.ofArrows (fun i : Z.I ↦ (Z.obj i).left) (fun i ↦ (hT.from (Z.obj i)).left) =
      Presieve.ofArrows (fun i : {i : Z.I // (terminal.from Z).f i = j} ↦ (Z.obj i.1).left)
        (fun i ↦ ((terminal.from Z).φ i.1).left ≫
          eqToHom (congrArg (fun k ↦ ((⊤_ FormalCoproduct.{w} (Over X)).obj k).left) i.2)) := by
  have ha : Function.Surjective (fun i : Z.I ↦ (⟨i, Subsingleton.elim _ _⟩ :
      {i : Z.I // (terminal.from Z).f i = j})) := fun i ↦ ⟨i.1, Subtype.ext rfl⟩
  rw [← Presieve.ofArrows_comp_eq_of_surjective _ ha]
  refine ofArrows_congr _ _ (fun i ↦ rfl) (fun i ↦ ?_)
  rw [eqToHom_refl, Category.id_comp]
  exact left_from_eq_eqToHom Z hT i (Subsingleton.elim _ _)

end Terminal

/-- **A family of objects over `X` covers `X` as soon as the presieve of its structure morphisms
is a covering presieve of `X`.** This gives `IsCoveringOver J (terminal.from A)` from a
covering family of a pretopology as it is given: the covering clause of `IsHypercovering` is stated
over the component of the terminal object of `SR(C, X)`, whose structure morphism to `X` is an
isomorphism because that component is terminal in `Over X`, and composing a covering family with
a fixed isomorphism of the target keeps it covering (`mem_coverings_comp_isIso`). -/
theorem isCoveringOver_terminal_from_of_mem (J : Pretopology C) {X : C}
    (A : FormalCoproduct.{w} (Over X))
    (hA : Presieve.ofArrows (fun i ↦ (A.obj i).left) (fun i ↦ (A.obj i).hom) ∈ J X) :
    IsCoveringOver J (terminal.from A) := by
  intro j
  have hT := isTerminalTerminalObj.{w} (X := X) j
  rw [← ofArrows_terminal_eq A j hT]
  have he : ((Over.forget X).map (hT.uniqueUpToIso Over.mkIdTerminal).hom) =
      ((⊤_ FormalCoproduct.{w} (Over X)).obj j).hom :=
    Over.mkIdTerminal_from_left _
  have : IsIso ((Over.forget X).map (hT.uniqueUpToIso Over.mkIdTerminal).hom) := inferInstance
  rw [he] at this
  rw [ofArrows_congr (fun i ↦ (hT.from (A.obj i)).left)
    (fun i ↦ (A.obj i).hom ≫ inv ((⊤_ FormalCoproduct.{w} (Over X)).obj j).hom)
    (fun _ ↦ rfl) (fun i ↦ by
      rw [eqToHom_refl, Category.id_comp, ← Over.w (hT.from (A.obj i))]
      simp)]
  exact mem_coverings_comp_isIso J _ _ hA _

/-- **Stacks Project, Tag 01G6.** A simplicial object `K` of `SR(C, X)` is a *Čech
hypercovering* of `X` when its degree-zero family `K_0` covers `X` and `K` is the zeroth
coskeleton of `K_0`, that is, when `K` is isomorphic to `cosk₀ U` for a zero-truncated
simplicial object `U` of `SR(C, X)`. -/
@[stacks 01G6 "the definition of a Čech hypercovering"]
abbrev IsCechHypercovering (J : Pretopology C) {X : C}
    (K : SimplicialObject (FormalCoproduct.{w} (Over X))) : Prop :=
  IsCoveringOver J (terminal.from (K.obj (op ⦋0⦌))) ∧
    ∃ U : SimplicialObject.Truncated (FormalCoproduct.{w} (Over X)) 0,
      Nonempty (K ≅ (SimplicialObject.Truncated.cosk 0).obj U)

/-- **Stacks Project, Tag 01G6**, condition (2) of Definition 01G5 and the hypercovering
property. A Čech hypercovering of `X` is a hypercovering of `X`: its degree-zero family covers
`X` by definition, and each of its matching morphisms is an isomorphism, hence covering, because
`cosk₀ U` is `n`-coskeletal for every `n` (Tag 018B). -/
@[stacks 01G6 "condition (2) of Definition 01G5 by Tag 018B, hence the hypercovering property"]
theorem IsCechHypercovering.isHypercovering {J : Pretopology C} {X : C}
    {K : SimplicialObject (FormalCoproduct.{w} (Over X))} (hK : IsCechHypercovering J K) :
    IsHypercovering J K := by
  obtain ⟨h0, U, ⟨e⟩⟩ := hK
  refine ⟨h0, fun n ↦ ?_⟩
  have hcosk : IsIso ((SimplicialObject.coskAdj 0).unit.app
      ((SimplicialObject.Truncated.cosk 0).obj U)) :=
    (SimplicialObject.nonempty_truncCoskAdj_and_isIso_coskAdj_unit_app (le_refl 0)).2.1 U
  have hnat := (SimplicialObject.coskAdj 0).unit.naturality e.hom
  have hmap : IsIso ((SimplicialObject.truncation 0 ⋙
      SimplicialObject.Truncated.cosk 0).map e.hom) := inferInstance
  have hzero : IsIso ((SimplicialObject.coskAdj 0).unit.app K) := by
    have hcomp : IsIso ((SimplicialObject.coskAdj 0).unit.app K ≫
        (SimplicialObject.truncation 0 ⋙ SimplicialObject.Truncated.cosk 0).map e.hom) := by
      rw [← hnat]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((SimplicialObject.truncation 0 ⋙
      SimplicialObject.Truncated.cosk 0).map e.hom)
  have hn : IsIso ((SimplicialObject.coskAdj n).unit.app K) :=
    (SimplicialObject.nonempty_truncCoskAdj_and_isIso_coskAdj_unit_app
      (Nat.zero_le n)).2.2 K hzero
  exact IsCoveringOver.of_isIso J _

end Stacks.CategoryTheory.Hypercovering

end
