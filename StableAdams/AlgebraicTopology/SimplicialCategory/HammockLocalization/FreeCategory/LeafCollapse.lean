module

public import StableAdams.Combinatorics.Quiver.SignedWalk
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeFunctor
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeRetraction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Collapsing a leaf of a finite tree quiver is a weak hammock map

Let `T` be a finite nonempty oriented tree quiver
(`DegreewiseHammockComparison.SignedPath.IsOrientedTree`), mark every arrow of `Paths T`, and let `lf` be a leaf with
neighbor `nb` (the only vertex adjacent to `lf` in the underlying undirected graph). With
`T' = Del lf` (the vertices `≠ lf`, with all generating edges between them):

* `collapse : Paths T ⥤ Paths T'` fixes the retained vertices and edges and sends `lf` to `nb` and
  every edge at `lf` to an identity (`collapse_obj_of_ne`,
  `collapse_map_leaf`, `collapse_map_of_ne`); `incl : Paths T' ⥤ Paths T` and
  `incl ⋙ collapse = 𝟭` (`incl_collapse`);
* the leaf edge gives a marked natural transformation `collapse ⋙ incl ⇒ 𝟭` (edge `nb → lf`) or
  `𝟭 ⇒ collapse ⋙ incl` (edge `lf → nb`) with that edge as its component at `lf`;
* `finite_tree_hammock_leaf_collapse`: `H(r) : H(T)(a, b) ⟶ H(T')(ra, rb)` is a weak equivalence
  for every pair of vertices, including pairs containing the collapsed leaf.
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.LeafCollapse

open StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath

variable {T : Type u} [Quiver.{v} T]

/-- The quiver `T'` obtained by deleting the vertex `lf`. -/
abbrev Del (lf : T) : Type u := {x : T // x ≠ lf}

instance (lf : T) : Quiver.{v} (Del lf) where
  Hom a b := a.val ⟶ b.val

section Leaf

variable (htree : IsOrientedTree T) {lf nb : T} (hadj : (undirected T).Adj lf nb)
  (hleaf : ∀ z, (undirected T).Adj lf z → z = nb)

include hadj in
lemma nb_ne : nb ≠ lf := hadj.ne.symm

/-- The vertex map of the collapse. -/
noncomputable def ρo (x : T) : Del lf := by
  classical
  exact if h : x = lf then ⟨nb, nb_ne hadj⟩ else ⟨x, h⟩

lemma ρo_leaf : ρo hadj lf = ⟨nb, nb_ne hadj⟩ := by
  unfold ρo; rw [dite_eq_left rfl]

lemma ρo_of_ne {x : T} (h : x ≠ lf) : ρo hadj x = ⟨x, h⟩ := by
  unfold ρo; rw [dite_eq_right h]

lemma val_ρo_of_ne {x : T} (h : x ≠ lf) : (ρo hadj x).val = x := by
  rw [ρo_of_ne hadj h]

lemma ρo_val_leaf : (ρo hadj lf).val = nb := by rw [ρo_leaf]

/-- `ρo x` as an object of `Paths T'`. -/
noncomputable abbrev ρP (x : T) : Paths (Del lf) := (Paths.of (Del lf)).obj (ρo hadj x)

lemma ρP_of_ne {x : T} (h : x ≠ lf) :
    ρP hadj x = (Paths.of (Del lf)).obj (⟨x, h⟩ : Del lf) := ρo_of_ne hadj h

/-- An edge between retained vertices, as an edge of `T'`. -/
def delEdge {a b : T} (ha : a ≠ lf) (hb : b ≠ lf) (e : a ⟶ b) :
    (⟨a, ha⟩ : Del lf) ⟶ (⟨b, hb⟩ : Del lf) := e

/-- The inclusion prefunctor. -/
def ι (lf : T) : Del lf ⥤q Paths T where
  obj x := x.val
  map e := (Paths.of T).map e

/-- **The inclusion** `j : Paths T' ⥤ Paths T`. -/
def incl (lf : T) : Paths (Del lf) ⥤ Paths T := Paths.lift (ι lf)

lemma incl_map_of (lf : T) {a b : Del lf} (e : a ⟶ b) :
    (incl lf).map ((Paths.of (Del lf)).map e) = (Paths.of T).map (show a.val ⟶ b.val from e) := by
  change (Paths.lift (ι lf)).map e.toPath = _
  rw [Paths.lift_toPath]; rfl

/-- The far end of an edge at the leaf is the neighbor. -/
lemma other_of_src (htree : IsOrientedTree T) (hleaf : ∀ z, (undirected T).Adj lf z → z = nb)
    {b : T} (e : lf ⟶ b) : b = nb :=
  hleaf b ⟨fun h => by subst h; exact htree.no_loops _ e, Or.inl ⟨e⟩⟩

lemma other_of_tgt (htree : IsOrientedTree T) (hleaf : ∀ z, (undirected T).Adj lf z → z = nb)
    {a : T} (e : a ⟶ lf) : a = nb :=
  hleaf a ⟨fun h => by subst h; exact htree.no_loops _ e, Or.inr ⟨e⟩⟩

include htree hleaf in
lemma ρP_eq_of_edge {a b : T} (e : a ⟶ b) (h : a = lf ∨ b = lf) : ρP hadj a = ρP hadj b := by
  rcases h with rfl | rfl
  · change ρo hadj a = ρo hadj b
    rw [other_of_src htree hleaf e, ρo_leaf, ρo_of_ne hadj (nb_ne hadj)]
  · change ρo hadj a = ρo hadj b
    rw [other_of_tgt htree hleaf e, ρo_leaf, ρo_of_ne hadj (nb_ne hadj)]

/-- The edge map of the collapse: edges at the leaf become identities. -/
noncomputable def ρmap {a b : T} (e : a ⟶ b) : ρP hadj a ⟶ ρP hadj b := by
  classical
  exact if h : a = lf ∨ b = lf then eqToHom (ρP_eq_of_edge htree hadj hleaf e h) else
    eqToHom (ρP_of_ne hadj (fun h' => h (Or.inl h'))) ≫
      (Paths.of (Del lf)).map (delEdge (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h')) e) ≫
      eqToHom (ρP_of_ne hadj (fun h' => h (Or.inr h'))).symm

lemma ρmap_leaf {a b : T} (e : a ⟶ b) (h : a = lf ∨ b = lf) :
    ρmap htree hadj hleaf e = eqToHom (ρP_eq_of_edge htree hadj hleaf e h) := by
  unfold ρmap; rw [dite_eq_left h]

lemma ρmap_of_ne {a b : T} (e : a ⟶ b) (ha : a ≠ lf) (hb : b ≠ lf) :
    ρmap htree hadj hleaf e = eqToHom (ρP_of_ne hadj ha) ≫
      (Paths.of (Del lf)).map (delEdge ha hb e) ≫ eqToHom (ρP_of_ne hadj hb).symm := by
  unfold ρmap
  rw [dite_eq_right (by rintro (h | h) <;> contradiction)]

/-- The collapse prefunctor `T ⥤q Paths T'`. -/
noncomputable def ρ : T ⥤q Paths (Del lf) where
  obj := ρo hadj
  map e := ρmap htree hadj hleaf e

/-- **The collapse** `r : Paths T ⥤ Paths T'`. -/
noncomputable def collapse : Paths T ⥤ Paths (Del lf) := Paths.lift (ρ htree hadj hleaf)

theorem collapse_obj_of_ne {x : T} (h : x ≠ lf) :
    (collapse htree hadj hleaf).obj ((Paths.of T).obj x) = (Paths.of (Del lf)).obj ⟨x, h⟩ :=
  ρo_of_ne hadj h

theorem collapse_map_leaf {a b : T} (e : a ⟶ b) (h : a = lf ∨ b = lf) :
    (collapse htree hadj hleaf).map ((Paths.of T).map e) =
      eqToHom (show (collapse htree hadj hleaf).obj ((Paths.of T).obj a) =
        (collapse htree hadj hleaf).obj ((Paths.of T).obj b) from
        ρP_eq_of_edge htree hadj hleaf e h) := by
  change (Paths.lift (ρ htree hadj hleaf)).map e.toPath = _
  rw [Paths.lift_toPath]
  exact ρmap_leaf htree hadj hleaf e h

theorem collapse_map_of_ne {a b : T} (e : a ⟶ b) (ha : a ≠ lf) (hb : b ≠ lf) :
    (collapse htree hadj hleaf).map ((Paths.of T).map e) =
      eqToHom (collapse_obj_of_ne htree hadj hleaf ha) ≫
      (Paths.of (Del lf)).map (delEdge ha hb e) ≫
      eqToHom (collapse_obj_of_ne htree hadj hleaf hb).symm := by
  change (Paths.lift (ρ htree hadj hleaf)).map e.toPath = _
  rw [Paths.lift_toPath]
  exact ρmap_of_ne htree hadj hleaf e ha hb

/-- **`r j = 1`.** -/
theorem incl_collapse : incl lf ⋙ collapse htree hadj hleaf = 𝟭 (Paths (Del lf)) := by
  have hobj : (incl lf ⋙ collapse htree hadj hleaf).obj = (𝟭 (Paths (Del lf))).obj := by
    funext x
    exact ρo_of_ne hadj x.2
  refine Paths.ext_functor hobj fun a b e => ?_
  change (collapse htree hadj hleaf).map ((incl lf).map ((Paths.of (Del lf)).map e)) = _
  rw [incl_map_of]
  exact collapse_map_of_ne htree hadj hleaf (show a.val ⟶ b.val from e) a.2 b.2

/-! ### The comparison transformation -/

lemma jr_obj_of_ne {x : T} (h : x ≠ lf) :
    (collapse htree hadj hleaf ⋙ incl lf).obj ((Paths.of T).obj x) = (Paths.of T).obj x :=
  val_ρo_of_ne hadj h

lemma jr_obj_leaf :
    (collapse htree hadj hleaf ⋙ incl lf).obj ((Paths.of T).obj lf) = (Paths.of T).obj nb :=
  ρo_val_leaf hadj

lemma jr_map_of_ne {a b : T} (q : a ⟶ b) (ha : a ≠ lf) (hb : b ≠ lf) :
    (collapse htree hadj hleaf ⋙ incl lf).map ((Paths.of T).map q) =
      eqToHom (jr_obj_of_ne htree hadj hleaf ha) ≫ (Paths.of T).map q ≫
        eqToHom (jr_obj_of_ne htree hadj hleaf hb).symm := by
  change (incl lf).map ((collapse htree hadj hleaf).map ((Paths.of T).map q)) = _
  rw [collapse_map_of_ne htree hadj hleaf q ha hb, Functor.map_comp, Functor.map_comp,
    eqToHom_map, eqToHom_map]
  rfl

section Inward

variable (e₀ : nb ⟶ lf)

/-- The component at `x` of `α : j r ⇒ 1`: the leaf edge at `lf`, identities elsewhere. -/
noncomputable def αIn (x : Paths T) : (collapse htree hadj hleaf ⋙ incl lf).obj x ⟶ x := by
  classical
  exact if h : x = (Paths.of T).obj lf then
      eqToHom (show (collapse htree hadj hleaf ⋙ incl lf).obj x = (Paths.of T).obj nb by
        rw [h]; exact jr_obj_leaf htree hadj hleaf) ≫ (Paths.of T).map e₀ ≫ eqToHom h.symm
    else eqToHom (jr_obj_of_ne htree hadj hleaf h)

lemma αIn_leaf : αIn htree hadj hleaf e₀ ((Paths.of T).obj lf) =
    eqToHom (jr_obj_leaf htree hadj hleaf) ≫ (Paths.of T).map e₀ ≫
      eqToHom (rfl : (Paths.of T).obj lf = (Paths.of T).obj lf) := by
  unfold αIn; rw [dite_eq_left rfl]

lemma αIn_of_ne {x : T} (h : x ≠ lf) :
    αIn htree hadj hleaf e₀ ((Paths.of T).obj x) = eqToHom (jr_obj_of_ne htree hadj hleaf h) := by
  unfold αIn; rw [dite_eq_right (show (Paths.of T).obj x ≠ (Paths.of T).obj lf from h)]

lemma gen_naturality_in {a b : T} (q : a ⟶ b) :
    (collapse htree hadj hleaf ⋙ incl lf).map ((Paths.of T).map q) ≫
        αIn htree hadj hleaf e₀ ((Paths.of T).obj b) =
      αIn htree hadj hleaf e₀ ((Paths.of T).obj a) ≫ (Paths.of T).map q := by
  by_cases ha : a = lf
  · subst a
    have hb := other_of_src htree hleaf q
    subst b
    exact (htree.no_antiparallel _ _ q e₀).elim
  by_cases hb : b = lf
  · subst b
    have ha' := other_of_tgt htree hleaf q
    subst a
    obtain rfl : q = e₀ := htree.no_parallel _ _ q e₀
    change (incl lf).map ((collapse htree hadj hleaf).map ((Paths.of T).map q)) ≫ _ = _
    rw [collapse_map_leaf htree hadj hleaf q (Or.inr rfl), eqToHom_map, αIn_leaf,
      αIn_of_ne htree hadj hleaf q ha]
    simp only [eqToHom_trans_assoc]
    rfl
  · rw [jr_map_of_ne htree hadj hleaf q ha hb, αIn_of_ne htree hadj hleaf e₀ ha,
      αIn_of_ne htree hadj hleaf e₀ hb]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **`α : j r ⇒ 1`** for a leaf edge `nb → lf`. -/
noncomputable def transIn : collapse htree hadj hleaf ⋙ incl lf ⟶ 𝟭 (Paths T) where
  app := αIn htree hadj hleaf e₀
  naturality := by
    intro x y f
    induction f using Paths.induction with
    | id => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | comp p q ih =>
      refine (congrArg (· ≫ _) (Functor.map_comp _ p _)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (gen_naturality_in htree hadj hleaf e₀ q)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) ih).trans ?_
      exact Category.assoc _ _ _

end Inward

section Outward

variable (e₀ : lf ⟶ nb)

/-- The component at `x` of `α : 1 ⇒ j r`: the leaf edge at `lf`, identities elsewhere. -/
noncomputable def αOut (x : Paths T) : x ⟶ (collapse htree hadj hleaf ⋙ incl lf).obj x := by
  classical
  exact if h : x = (Paths.of T).obj lf then
      eqToHom h ≫ (Paths.of T).map e₀ ≫
        eqToHom (show (Paths.of T).obj nb = (collapse htree hadj hleaf ⋙ incl lf).obj x by
          rw [h]; exact (jr_obj_leaf htree hadj hleaf).symm)
    else eqToHom (jr_obj_of_ne htree hadj hleaf h).symm

lemma αOut_leaf : αOut htree hadj hleaf e₀ ((Paths.of T).obj lf) =
    eqToHom (rfl : (Paths.of T).obj lf = (Paths.of T).obj lf) ≫ (Paths.of T).map e₀ ≫
      eqToHom (jr_obj_leaf htree hadj hleaf).symm := by
  unfold αOut; rw [dite_eq_left rfl]

lemma αOut_of_ne {x : T} (h : x ≠ lf) :
    αOut htree hadj hleaf e₀ ((Paths.of T).obj x) =
      eqToHom (jr_obj_of_ne htree hadj hleaf h).symm := by
  unfold αOut; rw [dite_eq_right (show (Paths.of T).obj x ≠ (Paths.of T).obj lf from h)]

lemma gen_naturality_out {a b : T} (q : a ⟶ b) :
    (Paths.of T).map q ≫ αOut htree hadj hleaf e₀ ((Paths.of T).obj b) =
      αOut htree hadj hleaf e₀ ((Paths.of T).obj a) ≫
        (collapse htree hadj hleaf ⋙ incl lf).map ((Paths.of T).map q) := by
  by_cases hb : b = lf
  · subst b
    have ha := other_of_tgt htree hleaf q
    subst a
    exact (htree.no_antiparallel _ _ e₀ q).elim
  by_cases ha : a = lf
  · subst a
    have hb' := other_of_src htree hleaf q
    subst b
    obtain rfl : q = e₀ := htree.no_parallel _ _ q e₀
    change _ = _ ≫ (incl lf).map ((collapse htree hadj hleaf).map ((Paths.of T).map q))
    rw [collapse_map_leaf htree hadj hleaf q (Or.inl rfl), eqToHom_map, αOut_leaf,
      αOut_of_ne htree hadj hleaf q hb]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  · rw [jr_map_of_ne htree hadj hleaf q ha hb, αOut_of_ne htree hadj hleaf e₀ ha,
      αOut_of_ne htree hadj hleaf e₀ hb]
    simp

/-- **`α : 1 ⇒ j r`** for a leaf edge `lf → nb`. -/
noncomputable def transOut : 𝟭 (Paths T) ⟶ collapse htree hadj hleaf ⋙ incl lf where
  app := αOut htree hadj hleaf e₀
  naturality := by
    intro x y f
    induction f using Paths.induction with
    | id => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | comp p q ih =>
      refine (congrArg (· ≫ _) ((𝟭 (Paths T)).map_comp p _)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (gen_naturality_out htree hadj hleaf e₀ q)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) ih).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg (_ ≫ ·) (Functor.map_comp _ p _).symm

end Outward

/-! ### The theorem -/

/-- For a finite nonempty oriented tree quiver
`T`, all arrows of `Paths T` marked, a leaf `lf` with neighbor `nb`, the collapse
`r : Paths T ⥤ Paths T'` induces weak equivalences `H(T)(a, b) ⟶ H(T')(ra, rb)` for every pair
of vertices. -/
theorem finite_tree_hammock_leaf_collapse [Finite T] [Nonempty T] (a b : Paths T) :
    SSetW.IsWeakEquivalence (homMap (collapse htree hadj hleaf)
      (W := (⊤ : MorphismProperty (Paths T))) (W' := ⊤) (fun _ _ _ _ => trivial) a b) := by
  rcases hadj.2 with ⟨⟨e₀⟩⟩ | ⟨⟨e₀⟩⟩
  · exact weak_homMap_of_retraction' (W := ⊤) (W' := ⊤) (collapse htree hadj hleaf) _ (incl lf)
      (fun _ _ _ _ => trivial) (incl_collapse htree hadj hleaf)
      (transOut htree hadj hleaf e₀) (fun _ => trivial) a b
  · exact weak_homMap_of_retraction (W := ⊤) (W' := ⊤) (collapse htree hadj hleaf) _ (incl lf)
      (fun _ _ _ _ => trivial) (incl_collapse htree hadj hleaf)
      (transIn htree hadj hleaf e₀) (fun _ => trivial) a b

end Leaf

end StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.LeafCollapse
