module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.TreeContractible
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CostructuredArrow
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.RetractionWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FiniteTreeContractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nerves of path categories of oriented trees are weakly contractible

For an oriented tree quiver `T` (`DegreewiseHammockComparison.SignedPath.IsOrientedTree`; `T : Type u`,
`Quiver.{v}`), the nerve of the free category `Paths T` is weakly contractible:

* `wcontr_nerve_paths_finite`: the finite case, by induction on the number of vertices, collapsing
  a leaf (the collapse functor is a retraction up to a natural transformation, so its nerve
  is a homotopy equivalence);
* **`wcontr_nerve_paths_tree`**: the general case (arbitrary, not locally finite trees), as a
  filtered union of the nerves of the finite connected induced subtrees.
-/

open CategoryTheory Limits Opposite Simplicial

universe w v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

section Finite

lemma isTerminal_paths_of_subsingleton {T : Type u} [Quiver.{v} T] [Subsingleton T]
    (htree : IsOrientedTree T) (a : Paths T) : Nonempty (IsTerminal a) := by
  have := MappingComplexComponents.Tree.path_subsingleton htree
  exact ⟨IsTerminal.ofUniqueHom (fun b => eqToHom (Subsingleton.elim (α := T) b a))
    (fun b m => Subsingleton.elim _ _)⟩

theorem wcontr_nerve_paths_aux (n : ℕ) : ∀ (T : Type u) [Quiver.{v} T] [Finite T],
    Nat.card T = n → IsOrientedTree T → WContr (nerve (Paths T)) := by
  induction n with
  | zero =>
    intro T _ _ hn htree
    have : IsEmpty T :=
      (Nat.card_eq_zero.1 hn).resolve_right (not_infinite_iff_finite.2 inferInstance)
    obtain ⟨a⟩ := htree.isTree.connected.nonempty
    exact isEmptyElim a
  | succ n ih =>
    intro T _ _ hn htree
    by_cases hT : n = 0
    · subst hT
      have : Subsingleton T := (Nat.card_eq_one_iff_unique.1 hn).1
      obtain ⟨a⟩ := htree.isTree.connected.nonempty
      obtain ⟨hterm⟩ := isTerminal_paths_of_subsingleton htree (a : Paths T)
      exact wcontr_nerve_of_terminalU hterm
    · classical
      have : Fintype T := Fintype.ofFinite T
      have : Nontrivial T := by
        rw [← Finite.one_lt_card_iff_nontrivial]
        omega
      obtain ⟨lf, hdeg⟩ := htree.isTree.exists_vert_degree_one_of_nontrivial
      obtain ⟨nb, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hdeg
      have hleaf : ∀ z, (undirected T).Adj lf z → z = nb := fun z hz => huniq z hz
      have hcard : Nat.card (SimplicialIndexBarEvaluation.LeafCollapse.Del lf) = n := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          ← Nat.card_eq_fintype_card, hn]
        omega
      have hrest := ih (SimplicialIndexBarEvaluation.LeafCollapse.Del lf) hcard
        (MappingComplexComponents.Tree.isOrientedTree_del htree hdeg)
      have hr : SSetW.IsWeakEquivalence
          (nerveMap (SimplicialIndexBarEvaluation.LeafCollapse.collapse htree hadj hleaf)) := by
        refine nerveMap_weak_of_retractionU _ (SimplicialIndexBarEvaluation.LeafCollapse.incl lf)
          (SimplicialIndexBarEvaluation.LeafCollapse.incl_collapse htree hadj hleaf) ?_
        rcases hadj.2 with ⟨⟨e₀⟩⟩ | ⟨⟨e₀⟩⟩
        · exact nerveMap_weak_of_natTransU (SimplicialIndexBarEvaluation.LeafCollapse.transOut htree hadj hleaf e₀)
            (SSetW.isWeakEquivalence_id _)
        · exact (nerveMap_weak_iff_of_natTransU
            (SimplicialIndexBarEvaluation.LeafCollapse.transIn htree hadj hleaf e₀)).2 (SSetW.isWeakEquivalence_id _)
      exact (GadgetBarConstruction.weak_iff_of_weak_source _ hr).2 hrest

/-- **The nerve of the path category of a finite oriented tree is weakly contractible.** -/
theorem wcontr_nerve_paths_finite {T : Type u} [Quiver.{v} T] [Finite T]
    (htree : IsOrientedTree T) : WContr (nerve (Paths T)) :=
  wcontr_nerve_paths_aux _ T rfl htree

end Finite

section Infinite

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.TreeInf

variable {T : Type u} [Quiver.{v} T]

/-- A chain of `Paths T` all of whose objects and arrows are supported in `S`. -/
def ChainS (S : Set T) {k : ℕ} (G : ComposableArrows (Paths T) k) : Prop :=
  ∀ ⦃i j : Fin (k + 1)⦄ (f : i ⟶ j), PathIn S (G.map f)

/-- An object of `Paths T`, as a vertex. -/
abbrev unP (x : Paths T) : T := x

lemma chainS_obj (S : Set T) {k : ℕ} {G : ComposableArrows (Paths T) k} (h : ChainS S G)
    (i : Fin (k + 1)) : unP (G.obj i) ∈ S :=
  pathIn_src S _ (h (𝟙 i))

lemma chainS_mono {S S' : Set T} (hS : S ⊆ S') {k : ℕ} {G : ComposableArrows (Paths T) k}
    (h : ChainS S G) : ChainS S' G := fun _ _ f => pathIn_mono hS _ (h f)

/-- The nerve of `incl S` is a monomorphism. -/
lemma nerveMap_incl_injective (S : Set T) {k : ℕ} (G₀ G₁ : ComposableArrows (Paths (SignedWordHammockColimit.TreeInf.Sub S)) k)
    (h : G₀ ⋙ incl S = G₁ ⋙ incl S) : G₀ = G₁ := by
  have hobj : ∀ i, G₀.obj i = G₁.obj i := fun i =>
    incl_obj_injective S (Functor.congr_obj h i)
  refine CategoryTheory.Functor.ext hobj fun i j f => (incl S).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- The lift of a chain supported in `S`. -/
def liftChain (S : Set T) {k : ℕ} (G : ComposableArrows (Paths T) k) (h : ChainS S G) :
    ComposableArrows (Paths (SignedWordHammockColimit.TreeInf.Sub S)) k where
  obj i := (⟨unP (G.obj i), chainS_obj S h i⟩ : SignedWordHammockColimit.TreeInf.Sub S)
  map {i _} f := liftPath S (chainS_obj S h i) (G.map f) (h f)
  map_id i := (incl S).map_injective
    ((mapPath_liftPath S _ _ _).trans ((G.map_id i).trans
      ((incl S).map_id (⟨unP (G.obj i), chainS_obj S h i⟩ : SignedWordHammockColimit.TreeInf.Sub S)).symm))
  map_comp f g := (incl S).map_injective
    ((mapPath_liftPath S _ _ _).trans ((G.map_comp f g).trans
      ((congrArg₂ (· ≫ ·) (mapPath_liftPath S _ _ (h f)).symm
        (mapPath_liftPath S _ _ (h g)).symm).trans ((incl S).map_comp _ _).symm)))

lemma liftChain_incl (S : Set T) {k : ℕ} (G : ComposableArrows (Paths T) k) (h : ChainS S G) :
    liftChain S G h ⋙ incl S = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
    (mapPath_liftPath S _ (G.map f) (h f)).trans
      (by erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id])

/-- The stage `N(Paths S) ⊆ N(Paths T)`. -/
def nStage (S : Set T) : (nerve (Paths T)).Subcomplex := SSet.Subcomplex.range (nerveMap (incl S))

lemma mem_nStage_iff (S : Set T) (n : SimplexCategoryᵒᵖ) (G : (nerve (Paths T)).obj n) :
    G ∈ (nStage S).obj n ↔ ChainS S (G : ComposableArrows (Paths T) n.unop.len) := by
  constructor
  · rintro ⟨G₀, rfl⟩ i j f
    exact pathIn_mapPath S _
  · intro h
    exact ⟨liftChain S G h, liftChain_incl S G h⟩

omit [Quiver T] in
lemma weak_terminal_of_wcontr {X : SSet.{w}} (h : WContr X) :
    SSetW.IsWeakEquivalence (terminal.from X) := by
  have e : terminal.from X =
      toPt X ≫ (SSet.stdSimplex.isTerminalObj₀.{w}.uniqueUpToIso terminalIsTerminal).hom :=
    terminal.hom_ext _ _
  rw [e]
  exact h.comp (SSetW.isWeakEquivalence_of_isIso _)

instance mono_nerveMap_incl (S : Set T) : Mono (nerveMap (incl S)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro G₀ G₁ h
  exact nerveMap_incl_injective S G₀ G₁ h

lemma exists_chainS {k : ℕ} (G : ComposableArrows (Paths T) k) :
    ∃ S : Set T, S.Finite ∧ ChainS S G := by
  obtain ⟨S, hS, hR⟩ := exists_finite_forall (ι := Fin (k + 1) × Fin (k + 1))
    (R := fun ij A => ∀ h : ij.1 ⟶ ij.2, PathIn A (G.map h))
    (fun ij A B hAB hA h => pathIn_mono hAB _ (hA h)) (fun ij => by
      by_cases hij : ij.1 ≤ ij.2
      · obtain ⟨A, hA, hp⟩ := exists_pathIn (G.map (homOfLE hij))
        exact ⟨A, hA, fun h => by rwa [Subsingleton.elim h (homOfLE hij)]⟩
      · exact ⟨∅, Set.finite_empty, fun h => (hij (leOfHom h)).elim⟩)
  exact ⟨S, hS, fun i j f => hR (i, j) f⟩

variable (htree : IsOrientedTree T) (t : T)

/-- The stages, indexed by the finite connected vertex sets containing `t`. -/
def nStageI (S : Idx (T := T) t t) : (nerve (Paths T)).Subcomplex := nStage S.down.1

lemma nStageI_mono : Monotone (nStageI (T := T) t) := by
  intro S S' hSS' n G hG
  rw [nStageI, mem_nStage_iff] at hG ⊢
  exact chainS_mono hSS' hG

include htree in
lemma iSup_nStageI : (⨆ S, nStageI (T := T) t S) = ⊤ := by
  refine le_antisymm le_top (fun n G _ => ?_)
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  obtain ⟨F, hF, hG⟩ := exists_chainS (G : ComposableArrows (Paths T) n.unop.len)
  obtain ⟨S, hS, hFS⟩ := exists_good_superset t t htree.isTree.connected hF
  exact ⟨⟨⟨S, hS⟩⟩, (mem_nStage_iff S n G).2 (chainS_mono hFS hG)⟩

include htree in
lemma nStageI_wcontr (S : Idx (T := T) t t) :
    SSetW.IsWeakEquivalence (terminal.from (nStageI t S).toSSet) := by
  obtain ⟨⟨S, hSf, h1, h2, hcS⟩⟩ := S
  have : Finite (SignedWordHammockColimit.TreeInf.Sub S) := hSf.to_subtype
  have hfin := weak_terminal_of_wcontr (wcontr_nerve_paths_finite (isOrientedTree_sub htree hcS))
  have hiso : IsIso (SSet.Subcomplex.toRange (nerveMap (incl S))) := isIso_of_mono_of_epi _
  let i := asIso (SSet.Subcomplex.toRange (nerveMap (incl S)))
  have e : terminal.from (nStageI t ⟨⟨S, hSf, h1, h2, hcS⟩⟩).toSSet =
      i.inv ≫ terminal.from _ := terminal.hom_ext _ _
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso i.inv).comp hfin

lemma nStageI_compat ⦃S S' : Idx (T := T) t t⦄ (h : S ≤ S') :
    SSet.Subcomplex.homOfLE (nStageI_mono t h) ≫ SignedWordHammockColimit.TreeInf.toPt.{v, u} _ =
      SignedWordHammockColimit.TreeInf.toPt.{v, u} _ ≫ SSet.Subcomplex.homOfLE (ptDiag_mono t t h) :=
  SignedWordHammockColimit.TreeInf.toPt_ext _ _

include htree t in
/-- **The nerve of the path category of an oriented tree is weakly contractible** (arbitrary,
not necessarily finite or locally finite, trees), with a chosen vertex. -/
theorem wcontr_nerve_paths_tree' : WContr (nerve (Paths T)) := by
  have : Nonempty (Idx (T := T) t t) := idx_nonempty htree t t
  have hU := PuncturedCellRetraction.isWeakEquivalence_unionMap (nStageI (T := T) t) (nStageI_mono t)
    (ptDiag (T := T) t t) (ptDiag_mono t t) (fun _ => SignedWordHammockColimit.TreeInf.toPt.{v, u} _)
    (nStageI_compat t) (fun S => SignedWordHammockColimit.TreeInf.toPt_weak (nStageI_wcontr htree t S))
  have e : terminal.from (nerve (Paths T)) =
      (SSet.Subcomplex.topIso _).inv ≫ SSet.Subcomplex.homOfLE (iSup_nStageI htree t).symm.le ≫
        PuncturedCellRetraction.unionMap (nStageI (T := T) t) (nStageI_mono t) (ptDiag (T := T) t t)
          (ptDiag_mono t t) (fun _ => SignedWordHammockColimit.TreeInf.toPt.{v, u} _) (nStageI_compat t) ≫
          SSet.Subcomplex.homOfLE (iSup_ptDiag htree t t).le ≫ (SSet.Subcomplex.topIso _).hom :=
    terminal.hom_ext _ _
  have h1 := isIso_homOfLE_of_eq (iSup_nStageI htree t).symm
  have h2 := isIso_homOfLE_of_eq (iSup_ptDiag htree t t)
  have hT : SSetW.IsWeakEquivalence (terminal.from (nerve (Paths T))) := by
    rw [e]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp ((SSetW.isWeakEquivalence_of_isIso _).comp
      (hU.comp ((SSetW.isWeakEquivalence_of_isIso _).comp
        (SSetW.isWeakEquivalence_of_isIso _))))
  have e2 : toPt (nerve (Paths T)) = terminal.from _ ≫
      (terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀.{max u v}).hom :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold WContr
  rw [e2]
  exact hT.comp (SSetW.isWeakEquivalence_of_isIso _)

end Infinite

/-- **The nerve of the path category of an oriented tree is weakly contractible.** -/
theorem wcontr_nerve_paths_tree {T : Type u} [Quiver.{v} T] (htree : IsOrientedTree T) :
    WContr (nerve (Paths T)) := by
  obtain ⟨t⟩ := htree.isTree.connected.nonempty
  exact wcontr_nerve_paths_tree' htree t

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
