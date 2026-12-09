module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Embedding
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FilteredColimit
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.Combinatorics.Quiver.SignedWalk
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FiniteTreeContractible
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hammock mapping objects of arbitrary trees are contractible

For a nonempty oriented tree quiver `T`
(`DegreewiseHammockComparison.SignedPath.IsOrientedTree`; the tree need not be finite or locally finite), with every
arrow of `Paths T` marked, every hammock mapping object `H(Paths T)(a, b) ⟶ *` is a weak
equivalence (`tree_hammock_contractible`).

Proof: the finite case is `MappingComplexComponents.Tree.finite_tree_hammock_contractible`.
For general `T` consider the finite vertex sets `S ∋ a, b` inducing a connected subgraph (a
filtered poset: two of them meet at `a`). The inclusion `Paths S ⥤ Paths T` of the induced
subquiver is faithful and injective on objects, so `H(S)(a,b) ⟶ H(T)(a,b)` is an actual simplicial
subobject (`SignedWordHammockColimit.HEmb.mono_homMap`, no new reduction appears); its image consists exactly of the
hammocks all of whose positive paths lie in `S` (`mem_range_iff`). Each finite hammock uses
finitely many vertices, contained in some such `S` (`exists_good_superset`), so these subobjects
exhaust `H(T)(a,b)`; each stage is weakly contractible by the finite case, and filtered union weak
invariance (`PuncturedCellRetraction.isWeakEquivalence_unionMap`) concludes. (Any
connected finite vertex set containing all vertices of the hammock's paths works, and no
convexity is needed.)
-/

open CategoryTheory Limits Quiver

universe v u w

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.TreeInf

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.HEmb

variable {T : Type u} [Quiver.{v} T]

/-! ### Induced subquivers and their path categories -/

/-- The quiver induced on a vertex set `S`. -/
abbrev Sub (S : Set T) : Type u := {x : T // x ∈ S}

instance (S : Set T) : Quiver.{v} (Sub S) where
  Hom a b := a.val ⟶ b.val

/-- The inclusion prefunctor `S → T`. -/
def φ (S : Set T) : Sub S ⥤q T where
  obj x := x.val
  map e := e

lemma φ_mapPath_injective (S : Set T) {a b : Sub S} (p p' : Path a b)
    (h : (φ S).mapPath p = (φ S).mapPath p') : p = p' :=
  mapPath_injective (φ S) Subtype.val_injective (fun _ _ h => h) p p' h

/-- **The inclusion functor** `Paths S ⥤ Paths T`. -/
def incl (S : Set T) : Paths (Sub S) ⥤ Paths T where
  obj x := (x : Sub S).val
  map p := (φ S).mapPath p
  map_id _ := rfl
  map_comp p r := Prefunctor.mapPath_comp (φ S) p r

instance (S : Set T) : (incl S).Faithful where
  map_injective h := φ_mapPath_injective S _ _ h

lemma incl_obj_injective (S : Set T) : Function.Injective (incl S).obj :=
  fun _ _ h => Subtype.val_injective h

lemma hincl (S : Set T) :
    (⊤ : MorphismProperty (Paths (Sub S))) ≤ (⊤ : MorphismProperty (Paths T)).inverseImage (incl S) :=
  fun _ _ _ _ => trivial

/-! ### Paths supported in a vertex set -/

/-- All vertices of a path of `T` lie in `S`. -/
def PathIn (S : Set T) {x : T} : ∀ {y : T}, Path x y → Prop
  | _, Path.nil => x ∈ S
  | y, Path.cons p _ => PathIn S p ∧ y ∈ S

@[simp] lemma pathIn_nil (S : Set T) {x : T} : PathIn S (Path.nil : Path x x) ↔ x ∈ S := Iff.rfl

@[simp] lemma pathIn_cons (S : Set T) {x y z : T} (p : Path x y) (e : y ⟶ z) :
    PathIn S (p.cons e) ↔ PathIn S p ∧ z ∈ S := Iff.rfl

lemma pathIn_src (S : Set T) {x : T} : ∀ {y : T} (p : Path x y), PathIn S p → x ∈ S
  | _, Path.nil, h => h
  | _, Path.cons p _, h => pathIn_src S p ((pathIn_cons S p _).1 h).1

lemma pathIn_tgt (S : Set T) {x : T} : ∀ {y : T} (p : Path x y), PathIn S p → y ∈ S
  | _, Path.nil, h => h
  | _, Path.cons p _, h => ((pathIn_cons S p _).1 h).2

lemma pathIn_mono {S S' : Set T} (hS : S ⊆ S') {x : T} : ∀ {y : T} (p : Path x y),
    PathIn S p → PathIn S' p
  | _, Path.nil, h => hS h
  | _, Path.cons p _, h => by
    rw [pathIn_cons] at h ⊢
    exact ⟨pathIn_mono hS p h.1, hS h.2⟩

lemma exists_pathIn {x : T} : ∀ {y : T} (p : Path x y), ∃ S : Set T, S.Finite ∧ PathIn S p
  | _, Path.nil => ⟨{x}, Set.finite_singleton x, rfl⟩
  | y, Path.cons p _ => by
    obtain ⟨S, hS, hp⟩ := exists_pathIn p
    refine ⟨S ∪ {y}, hS.union (Set.finite_singleton y), ?_⟩
    rw [pathIn_cons]
    exact ⟨pathIn_mono Set.subset_union_left p hp, Or.inr rfl⟩

lemma pathIn_mapPath (S : Set T) {a : Sub S} : ∀ {b : Sub S} (p : Path a b),
    PathIn S ((φ S).mapPath p)
  | _, Path.nil => a.2
  | b, Path.cons p _ => by
    rw [Prefunctor.mapPath_cons, pathIn_cons]
    exact ⟨pathIn_mapPath S p, b.2⟩

/-- Lift of a path of `T` all of whose vertices lie in `S`. -/
def liftPath (S : Set T) {x : T} (hx : x ∈ S) : ∀ {y : T} (p : Path x y) (h : PathIn S p),
    Path (⟨x, hx⟩ : Sub S) ⟨y, pathIn_tgt S p h⟩
  | _, Path.nil, _ => Path.nil
  | _, Path.cons p e, h => Path.cons (liftPath S hx p ((pathIn_cons S p e).1 h).1) e

lemma mapPath_liftPath (S : Set T) {x : T} (hx : x ∈ S) : ∀ {y : T} (p : Path x y)
    (h : PathIn S p), (φ S).mapPath (liftPath S hx p h) = p
  | _, Path.nil, _ => rfl
  | _, Path.cons p e, h => by
    exact congrArg (fun r => Path.cons r e) (mapPath_liftPath S hx p _)

/-! ### Chains and columns supported in a vertex set -/

variable {q : ℕ}

/-- All vertical paths of a chain lie in `S`. -/
def ChainIn (S : Set T) (c : VChain (⊤ : MorphismProperty (Paths T)) q) : Prop :=
  ∀ (i j : Fin (q + 1)) (h : i ⟶ j), PathIn S (c.F.map h)

/-- All component paths of a column lie in `S`. -/
def ColIn (S : Set T) {c d : VChain (⊤ : MorphismProperty (Paths T)) q} : Column c d → Prop
  | Column.fwd α => ∀ i, PathIn S (α.app i)
  | Column.bwd β _ => ∀ i, PathIn S (β.app i)

lemma chainIn_mono {S S' : Set T} (hS : S ⊆ S') {c : VChain (⊤ : MorphismProperty (Paths T)) q}
    (h : ChainIn S c) : ChainIn S' c :=
  fun i j f => pathIn_mono hS _ (h i j f)

lemma colIn_mono {S S' : Set T} (hS : S ⊆ S') {c d : VChain (⊤ : MorphismProperty (Paths T)) q}
    (e : Column c d) (h : ColIn S e) : ColIn S' e := by
  cases e with
  | fwd α => exact fun i => pathIn_mono hS _ (h i)
  | bwd β _ => exact fun i => pathIn_mono hS _ (h i)

omit [Quiver T] in
lemma exists_finite_forall {ι : Type*} [Finite ι] {R : ι → Set T → Prop}
    (hmono : ∀ i (A B : Set T), A ⊆ B → R i A → R i B)
    (h : ∀ i, ∃ A : Set T, A.Finite ∧ R i A) : ∃ A : Set T, A.Finite ∧ ∀ i, R i A := by
  choose A hA hR using h
  exact ⟨⋃ i, A i, Set.finite_iUnion hA, fun i => hmono i _ _ (Set.subset_iUnion A i) (hR i)⟩

lemma exists_chainIn (c : VChain (⊤ : MorphismProperty (Paths T)) q) :
    ∃ S : Set T, S.Finite ∧ ChainIn S c := by
  obtain ⟨S, hS, hR⟩ := exists_finite_forall (ι := Fin (q + 1) × Fin (q + 1))
    (R := fun ij A => ∀ h : ij.1 ⟶ ij.2, PathIn A (c.F.map h))
    (fun _ _ _ hAB hA h => pathIn_mono hAB _ (hA h)) (fun ij => by
      by_cases hij : ij.1 ≤ ij.2
      · obtain ⟨A, hA, hp⟩ := exists_pathIn (c.F.map (homOfLE hij))
        exact ⟨A, hA, fun h => by rwa [Subsingleton.elim h (homOfLE hij)]⟩
      · exact ⟨∅, Set.finite_empty, fun h => (hij (leOfHom h)).elim⟩)
  exact ⟨S, hS, fun i j h => hR (i, j) h⟩

lemma exists_colIn {c d : VChain (⊤ : MorphismProperty (Paths T)) q} (e : Column c d) :
    ∃ S : Set T, S.Finite ∧ ColIn S e := by
  cases e with
  | fwd α =>
    exact exists_finite_forall (R := fun i A => PathIn A (α.app i))
      (fun _ _ _ hAB hA => pathIn_mono hAB _ hA) (fun i => exists_pathIn _)
  | bwd β _ =>
    exact exists_finite_forall (R := fun i A => PathIn A (β.app i))
      (fun _ _ _ hAB hA => pathIn_mono hAB _ hA) (fun i => exists_pathIn _)

/-- The support predicate of a word. -/
abbrev WordIn (S : Set T) {a b : VChain (⊤ : MorphismProperty (Paths T)) q} (p : Path a b) : Prop :=
  AllIn (ChainIn S) (fun e => ColIn S e) p

lemma wordIn_mono {S S' : Set T} (hS : S ⊆ S') {a b : VChain (⊤ : MorphismProperty (Paths T)) q}
    (p : Path a b) (h : WordIn S p) : WordIn S' p :=
  allIn_mono (fun _ => chainIn_mono hS) (fun e => colIn_mono hS e) p h

lemma exists_wordIn {a : VChain (⊤ : MorphismProperty (Paths T)) q} :
    ∀ {b : VChain (⊤ : MorphismProperty (Paths T)) q} (p : Path a b),
      ∃ S : Set T, S.Finite ∧ WordIn S p
  | _, Path.nil => ⟨∅, Set.finite_empty, (allIn_nil _ _).2 trivial⟩
  | b, Path.cons p e => by
    obtain ⟨S₁, h₁, hp⟩ := exists_wordIn p
    obtain ⟨S₂, h₂, he⟩ := exists_colIn e
    obtain ⟨S₃, h₃, hb⟩ := exists_chainIn b
    refine ⟨S₁ ∪ S₂ ∪ S₃, (h₁.union h₂).union h₃, ?_⟩
    rw [WordIn, allIn_cons]
    refine ⟨wordIn_mono (fun x hx => Or.inl (Or.inl hx)) p hp,
      colIn_mono (fun x hx => Or.inl (Or.inr hx)) e he, chainIn_mono (fun x hx => Or.inr hx) hb⟩

/-! ### Lifting chains and columns -/

section Lift

variable (S : Set T)

lemma mem_of_chainIn {c : VChain (⊤ : MorphismProperty (Paths T)) q} (h : ChainIn S c)
    (i : Fin (q + 1)) : c.F.obj i ∈ S := by
  have := h i i (𝟙 i)
  rw [c.F.map_id] at this
  exact this

/-- The lift of a chain supported in `S`. -/
def liftChainF (c : VChain (⊤ : MorphismProperty (Paths T)) q) (h : ChainIn S c) :
    Fin (q + 1) ⥤ Paths (Sub S) where
  obj i := (⟨c.F.obj i, mem_of_chainIn S h i⟩ : Sub S)
  map {i j} f := liftPath S (mem_of_chainIn S h i) (c.F.map f) (h i j f)
  map_id i := φ_mapPath_injective S _ _ ((mapPath_liftPath S _ _ _).trans (c.F.map_id i))
  map_comp {i j k} f g := φ_mapPath_injective S _ _ (by
    refine (mapPath_liftPath S _ _ _).trans ((c.F.map_comp f g).trans ?_)
    refine Eq.trans ?_ (Prefunctor.mapPath_comp (φ S) (liftPath S _ _ (h i j f))
      (liftPath S _ _ (h j k g))).symm
    exact (congrArg₂ (fun x y => Path.comp x y) (mapPath_liftPath S _ _ (h i j f))
      (mapPath_liftPath S _ _ (h j k g))).symm)

lemma liftChain_spec (c : VChain (⊤ : MorphismProperty (Paths T)) q) (h : ChainIn S c) :
    ∃ c₀ : VChain (⊤ : MorphismProperty (Paths (Sub S))) q,
      chainMap (incl S) (hincl S) c₀ = c := by
  refine ⟨⟨liftChainF S c h, fun _ => trivial⟩, VChain.ext ?_⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  change _ = 𝟙 _ ≫ c.F.map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact mapPath_liftPath S _ (c.F.map f) (h i j f)

lemma liftCol_spec {a b : VChain (⊤ : MorphismProperty (Paths (Sub S))) q}
    (e : Column (chainMap (incl S) (hincl S) a) (chainMap (incl S) (hincl S) b))
    (he : ColIn S e) : ∃ e₀, colMap (incl S) (hincl S) e₀ = e := by
  cases e with
  | fwd α =>
    let α₀ : a.F ⟶ b.F :=
      { app := fun i => liftPath S (a.F.obj i).2 (α.app i) (he i)
        naturality := fun i j f => (incl S).map_injective (by
          refine ((incl S).map_comp _ _).trans ?_
          refine Eq.trans ?_ ((incl S).map_comp _ _).symm
          refine (congrArg (_ ≫ ·) (mapPath_liftPath S _ (α.app j) (he j))).trans ?_
          refine Eq.trans ?_ (congrArg (· ≫ _) (mapPath_liftPath S _ (α.app i) (he i))).symm
          exact α.naturality f) }
    refine ⟨Column.fwd α₀, ?_⟩
    change Column.fwd (Functor.whiskerRight α₀ (incl S)) = Column.fwd α
    congr 1
    exact NatTrans.ext (funext fun i => mapPath_liftPath S _ (α.app i) (he i))
  | bwd β hβ =>
    let β₀ : b.F ⟶ a.F :=
      { app := fun i => liftPath S (b.F.obj i).2 (β.app i) (he i)
        naturality := fun i j f => (incl S).map_injective (by
          refine ((incl S).map_comp _ _).trans ?_
          refine Eq.trans ?_ ((incl S).map_comp _ _).symm
          refine (congrArg (_ ≫ ·) (mapPath_liftPath S _ (β.app j) (he j))).trans ?_
          refine Eq.trans ?_ (congrArg (· ≫ _) (mapPath_liftPath S _ (β.app i) (he i))).symm
          exact β.naturality f) }
    refine ⟨Column.bwd β₀ (fun _ => trivial), ?_⟩
    change Column.bwd (Functor.whiskerRight β₀ (incl S)) _ = Column.bwd β hβ
    have : Functor.whiskerRight β₀ (incl S) = β :=
      NatTrans.ext (funext fun i => mapPath_liftPath S _ (β.app i) (he i))
    have key : ∀ (γ : (chainMap (incl S) (hincl S) b).F ⟶ (chainMap (incl S) (hincl S) a).F)
        (hγ : ∀ i, (⊤ : MorphismProperty (Paths T)) (γ.app i)), γ = β →
          Column.bwd γ hγ = Column.bwd β hβ := by
      rintro γ hγ rfl; rfl
    exact key _ _ this

lemma chainIn_chainMap (c₀ : VChain (⊤ : MorphismProperty (Paths (Sub S))) q) :
    ChainIn S (chainMap (incl S) (hincl S) c₀) :=
  fun _ _ _ => pathIn_mapPath S _

lemma colIn_colMap {a b : VChain (⊤ : MorphismProperty (Paths (Sub S))) q} (e₀ : Column a b) :
    ColIn S (colMap (incl S) (hincl S) e₀) := by
  cases e₀ with
  | fwd α => exact fun _ => pathIn_mapPath S _
  | bwd β _ => exact fun _ => pathIn_mapPath S _

/-- **The image of `H(S)(a,b)` in `H(T)(a,b)`** is exactly the set of hammocks supported in
`S`. -/
theorem mem_range_iff {a b : T} (ha : a ∈ S) (hb : b ∈ S)
    (w : RWord (⊤ : MorphismProperty (Paths T)) q a b) :
    (∃ w₀ : RWord (⊤ : MorphismProperty (Paths (Sub S))) q (⟨a, ha⟩ : Sub S) ⟨b, hb⟩,
      RWord.map (incl S) (hincl S) w₀ = w) ↔ WordIn S w.1 := by
  constructor
  · rintro ⟨w₀, rfl⟩
    exact allIn_RWord_map (incl S) (hincl S) (incl_obj_injective S) _ _
      (chainIn_chainMap S) (fun e => colIn_colMap S e) w₀
  · intro hw
    exact exists_RWord_map_eq (incl S) (hincl S) (incl_obj_injective S)
      (X := (⟨a, ha⟩ : Sub S)) (Y := ⟨b, hb⟩) _ _
      (fun c hc => liftChain_spec S c hc) (fun e he => liftCol_spec S e he) w hw

end Lift

/-! ### Finite connected vertex sets -/

section Good

variable (a b : T)

/-- The index poset: finite vertex sets containing `a, b` inducing a connected subgraph. -/
def Good (S : Set T) : Prop :=
  S.Finite ∧ a ∈ S ∧ b ∈ S ∧ ((undirected T).induce S).Connected

lemma exists_connected_superset (hconn : (undirected T).Connected) (s : Finset T) :
    ∃ S : Set T, S.Finite ∧ a ∈ S ∧ ((undirected T).induce S).Connected ∧ (s : Set T) ⊆ S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{v | v ∈ (SimpleGraph.Walk.nil : (undirected T).Walk a a).support},
      (List.finite_toSet _), SimpleGraph.Walk.start_mem_support _,
      SimpleGraph.Walk.connected_induce_support _, by simp⟩
  | insert x s _ ih =>
    obtain ⟨S, hS, haS, hcS, hsS⟩ := ih
    obtain ⟨p⟩ := hconn.preconnected a x
    refine ⟨S ∪ {v | v ∈ p.support}, hS.union (List.finite_toSet _), Or.inl haS,
      SimpleGraph.induce_union_connected hcS.preconnected
        (SimpleGraph.Walk.connected_induce_support p).preconnected
        ⟨a, haS, SimpleGraph.Walk.start_mem_support p⟩, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨Or.inr (SimpleGraph.Walk.end_mem_support p), hsS.trans Set.subset_union_left⟩

lemma exists_good_superset (hconn : (undirected T).Connected) {F : Set T} (hF : F.Finite) :
    ∃ S, Good a b S ∧ F ⊆ S := by
  classical
  obtain ⟨S, hS, haS, hcS, hsS⟩ := exists_connected_superset a hconn (insert b hF.toFinset)
  rw [Finset.coe_insert, Set.insert_subset_iff, Set.Finite.coe_toFinset] at hsS
  exact ⟨S, ⟨hS, haS, hsS.1, hcS⟩, hsS.2⟩

lemma good_union {S S' : Set T} (h : Good a b S) (h' : Good a b S') : Good a b (S ∪ S') :=
  ⟨h.1.union h'.1, Or.inl h.2.1, Or.inl h.2.2.1,
    SimpleGraph.induce_union_connected h.2.2.2.preconnected h'.2.2.2.preconnected
      ⟨a, h.2.1, h'.2.1⟩⟩

lemma undirected_sub (S : Set T) (x y : Sub S) :
    (undirected (Sub S)).Adj x y ↔ ((undirected T).induce S).Adj x y := by
  change (x ≠ y ∧ _) ↔ (x.val ≠ y.val ∧ _)
  rw [Ne, Subtype.ext_iff]
  rfl

lemma isOrientedTree_sub (htree : IsOrientedTree T) {S : Set T}
    (hc : ((undirected T).induce S).Connected) : IsOrientedTree (Sub S) where
  no_loops x e := htree.no_loops x.val e
  no_parallel x y e e' := htree.no_parallel x.val y.val e e'
  no_antiparallel x y e e' := htree.no_antiparallel x.val y.val e e'
  isTree := by
    have hG : undirected (Sub S) = (undirected T).induce S :=
      SimpleGraph.ext (funext fun x => funext fun y => propext (undirected_sub S x y))
    rw [hG]
    exact ⟨hc, htree.isTree.isAcyclic.induce _⟩

end Good

/-! ### The theorem -/

section Main

variable (htree : IsOrientedTree T) (a b : T)

/-- The index poset in the universe of the hammock simplicial sets. -/
abbrev Idx : Type (max u v) := ULift.{v} {S : Set T // Good a b S}

instance : IsDirectedOrder (Idx (T := T) a b) :=
  ⟨fun S S' => ⟨⟨⟨S.down.1 ∪ S'.down.1, good_union a b S.down.2 S'.down.2⟩⟩,
    Set.subset_union_left, Set.subset_union_right⟩⟩

include htree in
lemma idx_nonempty : Nonempty (Idx (T := T) a b) := by
  obtain ⟨S, hS, -⟩ := exists_good_superset a b htree.isTree.connected Set.finite_empty
  exact ⟨⟨⟨S, hS⟩⟩⟩

/-- The stage `H(S)(a,b) ⊆ H(T)(a,b)`. -/
noncomputable def stage (S : Idx (T := T) a b) :
    (hom (⊤ : MorphismProperty (Paths T)) a b).Subcomplex :=
  SSet.Subcomplex.range (homMap (incl S.down.1) (hincl S.down.1)
    (⟨a, S.down.2.2.1⟩ : Sub S.down.1) (⟨b, S.down.2.2.2.1⟩ : Sub S.down.1))

lemma mem_stage_iff (S : Idx (T := T) a b) (n : SimplexCategoryᵒᵖ)
    (w : (hom (⊤ : MorphismProperty (Paths T)) a b).obj n) :
    w ∈ (stage a b S).obj n ↔ WordIn S.down.1 w.1 := by
  exact mem_range_iff S.down.1 S.down.2.2.1 S.down.2.2.2.1 (q := n.unop.len) w

lemma stage_mono : Monotone (stage (T := T) a b) := by
  intro S S' hSS' n w hw
  rw [mem_stage_iff] at hw ⊢
  exact wordIn_mono hSS' _ hw

include htree in
lemma iSup_stage : (⨆ S, stage (T := T) a b S) = ⊤ := by
  refine le_antisymm le_top (fun n w _ => ?_)
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  obtain ⟨F, hF, hw⟩ := exists_wordIn w.1
  obtain ⟨S, hS, hFS⟩ := exists_good_superset a b htree.isTree.connected hF
  exact ⟨⟨⟨S, hS⟩⟩, (mem_stage_iff a b _ n w).2 (wordIn_mono hFS _ hw)⟩

include htree in
lemma stage_weak (S : Idx (T := T) a b) :
    SSetW.IsWeakEquivalence (terminal.from (stage a b S).toSSet) := by
  obtain ⟨⟨S, hSf, haS, hbS, hcS⟩⟩ := S
  have : Finite (Sub S) := hSf.to_subtype
  have hfin := MappingComplexComponents.Tree.finite_tree_hammock_contractible (isOrientedTree_sub htree hcS)
    (⟨a, haS⟩ : Sub S) (⟨b, hbS⟩ : Sub S)
  have := mono_homMap (incl S) (hincl S) (incl_obj_injective S)
    (⟨a, haS⟩ : Sub S) (⟨b, hbS⟩ : Sub S)
  have hiso : IsIso (SSet.Subcomplex.toRange (homMap (incl S) (hincl S)
      (⟨a, haS⟩ : Sub S) (⟨b, hbS⟩ : Sub S))) := isIso_of_mono_of_epi _
  let i := asIso (SSet.Subcomplex.toRange (homMap (incl S) (hincl S)
      (⟨a, haS⟩ : Sub S) (⟨b, hbS⟩ : Sub S)))
  have e : terminal.from (stage a b ⟨⟨S, hSf, haS, hbS, hcS⟩⟩).toSSet =
      i.inv ≫ terminal.from _ := terminal.hom_ext _ _
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso i.inv).comp hfin

lemma isIso_homOfLE_of_eq {X : SSet.{w}} {A B : X.Subcomplex} (h : A = B) :
    IsIso (SSet.Subcomplex.homOfLE h.le) := by
  subst h
  exact ⟨⟨𝟙 _, rfl, rfl⟩⟩

/-- The point, as the top subcomplex of the terminal simplicial set. -/
noncomputable abbrev Pt : (⊤_ SSet.{max u v}).Subcomplex := ⊤

/-- The unique map to the point. -/
noncomputable def toPt (X : SSet.{max u v}) : X ⟶ (Pt.{v, u}).toSSet :=
  terminal.from X ≫ (SSet.Subcomplex.topIso _).inv

lemma toPt_ext {X : SSet.{max u v}} (f g : X ⟶ (Pt.{v, u}).toSSet) : f = g :=
  (cancel_mono (SSet.Subcomplex.topIso _).hom).1 (terminal.hom_ext _ _)

lemma toPt_weak {X : SSet.{max u v}} (h : SSetW.IsWeakEquivalence (terminal.from X)) :
    SSetW.IsWeakEquivalence (toPt.{v, u} X) :=
  h.comp (SSetW.isWeakEquivalence_of_isIso _)

/-- The constant point diagram. -/
noncomputable abbrev ptDiag (_ : Idx (T := T) a b) : (⊤_ SSet.{max u v}).Subcomplex := Pt.{v, u}

lemma ptDiag_mono : Monotone (ptDiag (T := T) a b) := fun _ _ _ => le_rfl

lemma stage_compat ⦃S S' : Idx (T := T) a b⦄ (h : S ≤ S') :
    SSet.Subcomplex.homOfLE (stage_mono a b h) ≫ toPt _ =
      toPt _ ≫ SSet.Subcomplex.homOfLE (ptDiag_mono a b h) := toPt_ext _ _

include htree in
lemma union_weak [Nonempty (Idx (T := T) a b)] : SSetW.IsWeakEquivalence (PuncturedCellRetraction.unionMap (stage (T := T) a b) (stage_mono a b)
    (ptDiag a b) (ptDiag_mono a b) (fun _ => toPt _) (stage_compat a b)) := PuncturedCellRetraction.isWeakEquivalence_unionMap _ _ _ _ _ _ fun S => toPt_weak (stage_weak htree a b S)

include htree in
lemma iSup_ptDiag : (⨆ S, ptDiag (T := T) a b S) = ⊤ := by
  have : Nonempty (Idx (T := T) a b) := idx_nonempty htree a b
  exact iSup_const

end Main

/-- For any nonempty oriented tree quiver
`T` (not necessarily finite or locally finite), with every arrow of `Paths T` marked, every hammock
mapping object `H(Paths T, Paths T)(a, b) ⟶ *` is a weak equivalence. -/
theorem tree_hammock_contractible (htree : IsOrientedTree T) (a b : T) :
    SSetW.IsWeakEquivalence (terminal.from (hom (⊤ : MorphismProperty (Paths T)) a b)) := by
  have : Nonempty (Idx (T := T) a b) := idx_nonempty htree a b
  have h1 := isIso_homOfLE_of_eq (iSup_stage htree a b).symm
  have h2 := isIso_homOfLE_of_eq (iSup_ptDiag htree a b)
  have e : terminal.from (hom (⊤ : MorphismProperty (Paths T)) a b) =
      (SSet.Subcomplex.topIso _).inv ≫ SSet.Subcomplex.homOfLE (iSup_stage htree a b).symm.le ≫
        PuncturedCellRetraction.unionMap (stage (T := T) a b) (stage_mono (T := T) a b) (ptDiag (T := T) a b) (ptDiag_mono (T := T) a b)
          (fun S => toPt _) (stage_compat (T := T) a b) ≫
          SSet.Subcomplex.homOfLE (iSup_ptDiag htree a b).le ≫ (SSet.Subcomplex.topIso _).hom :=
    terminal.hom_ext _ _
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp ((SSetW.isWeakEquivalence_of_isIso _).comp
    ((union_weak htree a b).comp ((SSetW.isWeakEquivalence_of_isIso _).comp
      (SSetW.isWeakEquivalence_of_isIso _))))

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.TreeInf
