module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.Basic
public import Mathlib.Data.Fintype.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Shuffle
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Reindexing forward May data along pointed maps

The reindexing `d^𝒜` of the forward May category. A pointed map `d : {0, …, m} ⟶ {0, …, n}` is
encoded by `d : Fin m → Option (Fin n)` (`none` is the basepoint). For a subset `S ⊆ {1, …, n}` put
`d^*S = d⁻¹(S)`; this preserves `∅`, unions and disjointness. Reindexing all subset objects,
comparisons and arrow components along `d^*` maps `𝒜(m)` to `𝒜(n)`, preserves identities and
composition, is functorial in `d`, and commutes with strict functors of `𝒜`.
-/

universe u

namespace StableAdams.AlgebraicPermutativeCategories

/-- Pointed maps `{0, …, m} ⟶ {0, …, n}`, with `none` the basepoint. -/
abbrev PtMap (m n : ℕ) : Type := Fin m → Option (Fin n)

namespace PtMap

/-- The identity pointed map. -/
abbrev id (n : ℕ) : PtMap n n := some

/-- Composition of pointed maps. -/
abbrev comp {m n p : ℕ} (d : PtMap m n) (e : PtMap n p) : PtMap m p := fun t => (d t).bind e

/-- The inverse image `d^*S = d⁻¹(S)` of a subset of nonzero elements. -/
def pre {m n : ℕ} (d : PtMap m n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun t => ∃ x ∈ S, d t = some x

variable {m n p : ℕ} (d : PtMap m n)

@[simp] lemma mem_pre {S : Finset (Fin n)} {t : Fin m} : t ∈ d.pre S ↔ ∃ x ∈ S, d t = some x := by
  simp [pre]

@[simp] lemma pre_empty : d.pre ∅ = ∅ := by ext t; simp

lemma pre_union (S T : Finset (Fin n)) : d.pre (S ∪ T) = d.pre S ∪ d.pre T := by
  ext t; simp only [mem_pre, Finset.mem_union]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, Or.inl hx, h⟩
    · exact ⟨x, Or.inr hx, h⟩

lemma pre_disjoint {S T : Finset (Fin n)} (h : Disjoint S T) : Disjoint (d.pre S) (d.pre T) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  rw [mem_pre] at ht ht'
  obtain ⟨x, hx, hd⟩ := ht
  obtain ⟨y, hy, hd'⟩ := ht'
  rw [hd] at hd'
  cases Option.some.inj hd'
  exact Finset.disjoint_left.mp h hx hy

@[simp] lemma pre_id (S : Finset (Fin n)) : (PtMap.id n).pre S = S := by ext t; simp

/-- The pointed map `{0, …, m} → {0, …, n}` itself, basepoint `0`. -/
def toFin (d : PtMap m n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 fun t => (d t).elim 0 Fin.succ

@[simp] lemma toFin_zero : d.toFin 0 = 0 := rfl

lemma toFin_comp (e : PtMap n p) : (d.comp e).toFin = e.toFin ∘ d.toFin := by
  funext t
  induction t using Fin.cases with
  | zero => rfl
  | succ t => cases h : d t <;> simp [toFin, h, comp]

/-- **`d^*` is the module's inverse image** `FinPt.pre`, shifted by `Fin.succ`. -/
lemma map_pre (S : Finset (Fin n)) :
    (d.pre S).map (Fin.succEmb m) =
      GammaSpaceHomotopyTheory.FinPt.pre d.toFin (S.map (Fin.succEmb n)) := by
  ext t
  induction t using Fin.cases with
  | zero => simp
  | succ t =>
    simp only [Finset.mem_map, mem_pre, Fin.coe_succEmb, Fin.succ_inj, exists_eq_right,
      GammaSpaceHomotopyTheory.FinPt.mem_pre, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
      true_and, Finset.mem_erase]
    cases h : d t <;> simp [toFin, h]

lemma pre_comp (e : PtMap n p) (S : Finset (Fin p)) : (d.comp e).pre S = d.pre (e.pre S) :=
  Finset.map_injective (Fin.succEmb m) <| by
    rw [map_pre, map_pre, map_pre, toFin_comp, GammaSpaceHomotopyTheory.FinPt.pre_comp _ rfl]

end PtMap

variable {𝒜 : StrictPermCat.{u}} {m n p : ℕ}

namespace MayOb

lemma i_congr (a : MayOb 𝒜 n) {S S' T T' : Finset (Fin n)} (hS : S = S') (hT : T = T') (h : Disjoint S T)
    (h' : Disjoint S' T') : a.i S T h = a.i S' T' h' := by
  subst hS hT; rfl

/-- Reindexing a May object along a pointed map. -/
def reindex (d : PtMap m n) (a : MayOb 𝒜 m) : MayOb 𝒜 n where
  a S := a.a (d.pre S)
  i S T h := a.i (d.pre S) (d.pre T) (d.pre_disjoint h)
  src_i S T h := by rw [a.src_i, d.pre_union]
  tgt_i S T h := a.tgt_i _ _ _
  a_empty := by rw [d.pre_empty, a.a_empty]
  i_empty_left T := by
    rw [a.i_congr d.pre_empty rfl _ (Finset.disjoint_empty_left _), a.i_empty_left]
  i_empty_right S := by
    rw [a.i_congr rfl d.pre_empty _ (Finset.disjoint_empty_right _), a.i_empty_right]
  iso_i S T h := a.iso_i _ _ _
  coh R S T hRS hRT hST := by
    have := a.coh (d.pre R) (d.pre S) (d.pre T) (d.pre_disjoint hRS) (d.pre_disjoint hRT) (d.pre_disjoint hST)
    rw [𝒜.comp_eq (a.i_congr (d.pre_union R S).symm rfl _ _) rfl,
      𝒜.comp_eq (a.i_congr rfl (d.pre_union S T).symm _ _) rfl] at this
    exact this
  symm_i S T h := a.symm_i _ _ _

@[simp] lemma reindex_a (d : PtMap m n) (a : MayOb 𝒜 m) (S : Finset (Fin n)) :
    (a.reindex d).a S = a.a (d.pre S) := rfl

lemma reindex_id (a : MayOb 𝒜 n) : a.reindex (PtMap.id n) = a :=
  MayOb.ext' n (funext fun S => by simp) (fun S T h => a.i_congr (by simp) (by simp) _ _)

lemma reindex_comp (d : PtMap m n) (e : PtMap n p) (a : MayOb 𝒜 m) :
    a.reindex (d.comp e) = (a.reindex d).reindex e :=
  MayOb.ext' p (funext fun S => by simp [PtMap.pre_comp])
    (fun S T h => a.i_congr (d.pre_comp e S) (d.pre_comp e T) _ _)

lemma map_reindex {𝒜' : StrictPermCat.{u}} (F : StrictPermFunctor 𝒜 𝒜') (d : PtMap m n) (a : MayOb 𝒜 m) :
    (a.reindex d).map n F = (a.map m F).reindex d :=
  MayOb.ext' n rfl fun _ _ _ => rfl

end MayOb

namespace MayHom

variable {a b c : MayOb 𝒜 m}

lemma α_congr (f : MayHom a b) {S S' : Finset (Fin m)} (h : S = S') : f.α S = f.α S' := by subst h; rfl

/-- Reindexing a May arrow along a pointed map. -/
def reindex (d : PtMap m n) (f : MayHom a b) : MayHom (a.reindex d) (b.reindex d) where
  α S := f.α (d.pre S)
  src_α S := f.src_α _
  tgt_α S := f.tgt_α _
  α_empty := by rw [f.α_congr d.pre_empty, f.α_empty]
  nat S T h := by
    have := f.nat (d.pre S) (d.pre T) (d.pre_disjoint h)
    rw [𝒜.comp_eq (f.α_congr (d.pre_union S T).symm) rfl] at this
    exact this

end MayHom

namespace MayMor

/-- Reindexing a May arrow with its endpoints. -/
def reindex (d : PtMap m n) (f : MayMor 𝒜 m) : MayMor 𝒜 n :=
  ⟨f.src.reindex d, f.tgt.reindex d, f.hom.reindex d⟩

@[simp] lemma reindex_src (d : PtMap m n) (f : MayMor 𝒜 m) : (reindex d f).src = f.src.reindex d := rfl

@[simp] lemma reindex_tgt (d : PtMap m n) (f : MayMor 𝒜 m) : (reindex d f).tgt = f.tgt.reindex d := rfl

lemma reindex_ident (d : PtMap m n) (a : MayOb 𝒜 m) :
    reindex d ((mayCat 𝒜 m).ident a) = (mayCat 𝒜 n).ident (a.reindex d) :=
  ext' n rfl rfl rfl

lemma reindex_comp (d : PtMap m n) (f g : MayMor 𝒜 m) (h : (mayCat 𝒜 m).tgt f = (mayCat 𝒜 m).src g) :
    reindex d ((mayCat 𝒜 m).comp f g h) =
      (mayCat 𝒜 n).comp (reindex d f) (reindex d g) (by
        show f.tgt.reindex d = g.src.reindex d
        exact congrArg (MayOb.reindex d) h) := by
  refine ext' n rfl rfl (funext fun S => ?_)
  show 𝒜.comp (f.hom.α (d.pre S)) ((MayHom.castL h g.hom).α (d.pre S)) _ =
    𝒜.comp (f.hom.α (d.pre S)) ((MayHom.castL _ (g.hom.reindex d)).α S) _
  exact 𝒜.comp_eq rfl (by
    rw [MayHom.castL_α]; exact (congrFun (MayHom.castL_α (congrArg (MayOb.reindex d) h) (g.hom.reindex d)) S).symm) _

lemma reindex_id' (f : MayMor 𝒜 n) : reindex (PtMap.id n) f = f :=
  ext' n (MayOb.reindex_id _) (MayOb.reindex_id _) (funext fun S => f.hom.α_congr (by simp))

lemma reindex_comp' (d : PtMap m n) (e : PtMap n p) (f : MayMor 𝒜 m) :
    reindex (d.comp e) f = reindex e (reindex d f) :=
  ext' p (MayOb.reindex_comp _ _ _) (MayOb.reindex_comp _ _ _) (funext fun S => f.hom.α_congr (d.pre_comp e S))

lemma map_reindex {𝒜' : StrictPermCat.{u}} (F : StrictPermFunctor 𝒜 𝒜') (d : PtMap m n) (f : MayMor 𝒜 m) :
    map n F (reindex d f) = reindex d (map m F f) :=
  ext' n (MayOb.map_reindex _ _ _) (MayOb.map_reindex _ _ _) rfl

end MayMor

end StableAdams.AlgebraicPermutativeCategories
