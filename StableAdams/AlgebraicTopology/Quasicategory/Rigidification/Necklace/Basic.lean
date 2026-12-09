module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Adjunction
public import Aesop.Main
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.MappingSpaceComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Necklaces, the necklace category `𝒩_K(x, y)` and flagged necklaces `ℱ_q(K; x, y)`

A **necklace shape** is `N` together with a set of joints `J ⊆ [N]` containing `0` and `N`; the
necklace `neck S ⊆ Δ[N]` is the union of the bead faces, i.e. its `k`-simplices are the ordinal
maps `[k] → [N]` whose image does not straddle a joint. Its endpoints are `α = 0` and `ω = N`.
The one-vertex necklace is `N = 0`; beads are the intervals between consecutive joints (of
dimension `≥ 1`). Necklace maps are all endpoint-preserving simplicial maps.

* `NecO K x y`: necklaces `t : T → K` with `t α = x`, `t ω = y`; **`𝒩_K(x, y)`** is the category
  of these with commuting endpoint-preserving necklace maps (a small category in `Type u`);
* `rH g ha hb`: the hom map `𝔖K(a, b) → 𝔖K'(a', b')` of `𝔖 g` transported along `g a = a'`,
  `g b = b'`; `rH_comp` (functoriality);
* **`ℱ_q(K; x, y)`** (`FN K q x y`): flagged necklaces `(T → K, z ∈ 𝔖T(α, ω)_q)`, with morphisms the
  necklace maps carrying `z` to `z'`. Under the necklace presentation `𝔖T(α, ω) = N P_T` a `q`-simplex of `𝔖T(α, ω)` is a
  flag `J_T ⊆ U_0 ⊆ ⋯ ⊆ U_q ⊆ V_T` and the morphism condition is `f(U_i) = U'_i`; here the category
  is the category of elements of `T ↦ 𝔖T(α, ω)_q` over `𝒩_K(x, y)`, so its `p`-simplices are the
  bidegree `(p, q)` simplices of the necklace bar `B_K(x, y)`;
* **`fnComp`**: the component functor `ℱ_q(K; x, y) ⥤ Discrete 𝔖K(x, y)_q`, `(t, z) ↦ 𝔖t(z)`
  (well defined by functoriality of `𝔖`), and the forgetful functor `ℱ_q ⥤ 𝒩_K`.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone

/-! ### Necklace shapes and necklaces -/

/-- **A necklace shape**: `N` and joints `J ⊆ [N]` with `0, N ∈ J`. -/
structure NShape where
  /-- the number of edges of the spine -/
  N : ℕ
  /-- the joints -/
  J : Finset (Fin (N + 1))
  h0 : (0 : Fin (N + 1)) ∈ J
  hN : Fin.last N ∈ J

/-- An ordinal map into `[N]` does not straddle a joint, i.e. lies in one bead. -/
def NOk (S : NShape) {U : SimplexCategory} (g : U ⟶ ⦋S.N⦌) : Prop :=
  ∀ j ∈ S.J, ¬ (g.toOrderHom 0 < j ∧ j < g.toOrderHom (Fin.last U.len))

lemma NOk.comp {S : NShape} {U V : SimplexCategory} (θ : V ⟶ U) {g : U ⟶ ⦋S.N⦌} (hg : NOk S g) :
    NOk S (θ ≫ g) := by
  intro j hj ⟨h1, h2⟩
  refine hg j hj ⟨lt_of_le_of_lt (g.toOrderHom.monotone (Fin.zero_le _)) h1,
    lt_of_lt_of_le h2 (g.toOrderHom.monotone (Fin.le_last _))⟩

/-- The simplices of a necklace. -/
structure NSx (S : NShape) (U : SimplexCategory) : Type u where
  /-- the ordinal map into the spine -/
  g : U ⟶ ⦋S.N⦌
  ok : NOk S g

lemma NSx.ext {S : NShape} {U : SimplexCategory} {a b : NSx.{u} S U} (h : a.g = b.g) : a = b := by
  cases a; cases b; cases h; rfl

/-- **The necklace** `neck S ⊆ Δ[N]`. -/
abbrev neck (S : NShape) : SSet.{u} where
  obj U := NSx.{u} S U.unop
  map θ := ↾fun a => ⟨θ.unop ≫ a.g, a.ok.comp θ.unop⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun a => NSx.ext (Category.id_comp a.g)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun a => NSx.ext (Category.assoc _ _ _)

lemma neck_map_g {S : NShape} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (a : (neck.{u} S).obj U) :
    ((neck.{u} S).map θ a).g = θ.unop ≫ a.g := rfl

/-- A vertex of the necklace. -/
def nv (S : NShape) (i : Fin (S.N + 1)) : (neck.{u} S) _⦋0⦌ :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋S.N⦌ i, fun _ _ h => (lt_irrefl _ (h.1.trans h.2)).elim⟩

/-- The initial endpoint `α`. -/
abbrev nα (S : NShape) : (neck.{u} S) _⦋0⦌ := nv S 0

/-- The final endpoint `ω`. -/
abbrev nω (S : NShape) : (neck.{u} S) _⦋0⦌ := nv S (Fin.last _)

lemma nv_ext {S : NShape} {a b : (neck.{u} S) _⦋0⦌} (h : a.g.toOrderHom 0 = b.g.toOrderHom 0) :
    a = b := by
  refine NSx.ext ?_
  ext t : 3
  obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact h

/-! ### The necklace category over `K` -/

variable (K : SSet.{u}) (x y : K _⦋0⦌)

/-- **Necklaces in `K` from `x` to `y`.** -/
structure NecO where
  /-- the shape -/
  S : NShape
  /-- the map to `K` -/
  t : neck.{u} S ⟶ K
  hx : t.app _ (nα S) = x
  hy : t.app _ (nω S) = y

variable {K x y}

/-- Necklace maps over `K`: endpoint-preserving maps commuting with the maps to `K`. -/
def NecHom (A B : NecO K x y) : Type u :=
  {g : neck.{u} A.S ⟶ neck.{u} B.S //
    g.app _ (nα A.S) = nα B.S ∧ g.app _ (nω A.S) = nω B.S ∧ g ≫ B.t = A.t}

/-- **The necklace category `𝒩_K(x, y)`.** -/
instance necCat : Category (NecO K x y) where
  Hom := NecHom
  id A := ⟨𝟙 _, rfl, rfl, Category.id_comp _⟩
  comp f g := ⟨f.1 ≫ g.1, by
      change g.1.app _ (f.1.app _ _) = _
      rw [f.2.1, g.2.1], by
      change g.1.app _ (f.1.app _ _) = _
      rw [f.2.2.1, g.2.2.1], by
      rw [Category.assoc, g.2.2.2, f.2.2.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

lemma necHom_ext {A B : NecO K x y} {f g : A ⟶ B} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp] lemma nec_id_val (A : NecO K x y) : (𝟙 A : A ⟶ A).1 = 𝟙 _ := rfl

@[simp] lemma nec_comp_val {A B C : NecO K x y} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-! ### Transported hom maps of `𝔖` -/

section RH

variable {K' K'' : SSet.{u}}

/-- `𝔖 g` on homs, transported along `g a = a'`, `g b = b'`. -/
noncomputable def rH (g : K ⟶ K') {a b : K _⦋0⦌} {a' b' : K' _⦋0⦌} (ha : g.app _ a = a')
    (hb : g.app _ b = b') :
    (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk a : Rig K) (Rig.mk b) : SSet.{u}) ⟶
      EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk a' : Rig K') (Rig.mk b') :=
  (rigMap g).map (Rig.mk a) (Rig.mk b) ≫ eqToHom (hom_transport2 K' ha hb)

lemma rH_id {a b : K _⦋0⦌} : rH (𝟙 K) (a := a) (b := b) rfl rfl = 𝟙 _ := by
  unfold rH
  refine (efun_transport (rigMap_id K) (Rig.mk a) (Rig.mk b) _ rfl).trans ?_
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- **Functoriality of the transported hom maps.** -/
lemma rH_comp (g : K ⟶ K') (g' : K' ⟶ K'') {a b : K _⦋0⦌} {a' b' : K' _⦋0⦌} {a'' b'' : K'' _⦋0⦌}
    (ha : g.app _ a = a') (hb : g.app _ b = b') (ha' : g'.app _ a' = a'') (hb' : g'.app _ b' = b'')
    (ha'' : (g ≫ g').app _ a = a'') (hb'' : (g ≫ g').app _ b = b'') :
    rH (g ≫ g') ha'' hb'' = rH g ha hb ≫ rH g' ha' hb' := by
  subst ha hb ha' hb'
  unfold rH
  refine (efun_transport (rigMap_comp g g') (Rig.mk a) (Rig.mk b) _ rfl).trans ?_
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- `rH` only depends on the map (transport along an equality of maps). -/
lemma rH_congr {g g' : K ⟶ K'} (h : g = g') {a b : K _⦋0⦌} {a' b' : K' _⦋0⦌}
    (ha : g.app _ a = a') (hb : g.app _ b = b') (ha' : g'.app _ a = a') (hb' : g'.app _ b = b') :
    rH g ha hb = rH g' ha' hb' := by
  subst h; rfl

end RH

/-! ### Flagged necklaces -/

/-- **Flagged necklaces** of degree `q`: a necklace `t : T → K` and `z ∈ 𝔖T(α, ω)_q`. -/
structure FN (K : SSet.{u}) (q : ℕ) (x y : K _⦋0⦌) where
  /-- the necklace over `K` -/
  A : NecO K x y
  /-- the flag, as a `q`-simplex of `𝔖T(α, ω)` -/
  z : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk (nα A.S) : Rig (neck.{u} A.S))
    (Rig.mk (nω A.S))).obj (op ⦋q⦌)

variable {q : ℕ}

/-- The hom map of a necklace map on `𝔖T(α, ω)`. -/
noncomputable def necRH {A B : NecO K x y} (f : A ⟶ B) :
    (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk (nα A.S) : Rig (neck.{u} A.S))
      (Rig.mk (nω A.S)) : SSet.{u}) ⟶
    EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk (nα B.S) : Rig (neck.{u} B.S)) (Rig.mk (nω B.S)) :=
  rH f.1 f.2.1 f.2.2.1

lemma necRH_id (A : NecO K x y) : necRH (𝟙 A) = 𝟙 _ := rH_id

lemma necRH_comp {A B C : NecO K x y} (f : A ⟶ B) (g : B ⟶ C) :
    necRH (f ≫ g) = necRH f ≫ necRH g :=
  rH_comp f.1 g.1 _ _ _ _ _ _

/-- **The category `ℱ_q(K; x, y)` of flagged necklaces.** -/
instance fnCat : Category (FN K q x y) where
  Hom P P' := {f : P.A ⟶ P'.A // (necRH f).app _ P.z = P'.z}
  id P := ⟨𝟙 _, by rw [necRH_id]; rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    rw [necRH_comp]
    change (necRH g.1).app _ ((necRH f.1).app _ _) = _
    rw [f.2, g.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The forgetful functor `ℱ_q(K; x, y) ⥤ 𝒩_K(x, y)`. -/
def fnForget : FN K q x y ⥤ NecO K x y where
  obj P := P.A
  map f := f.1

/-- The value of a flagged necklace in `𝔖K(x, y)_q`: `𝔖t(z)`. -/
noncomputable def fnVal (P : FN K q x y) :
    (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).obj (op ⦋q⦌) :=
  (rH P.A.t P.A.hx P.A.hy).app _ P.z

/-- **Necklace maps preserve the value**, i.e. the value is constant on components. -/
lemma fnVal_hom {P P' : FN K q x y} (f : P ⟶ P') : fnVal P = fnVal P' := by
  unfold fnVal
  rw [← f.2]
  change _ = (necRH f.1 ≫ rH P'.A.t P'.A.hx P'.A.hy).app _ P.z
  unfold necRH
  rw [← rH_comp f.1.1 P'.A.t f.1.2.1 f.1.2.2.1 P'.A.hx P'.A.hy
    ((congrArg (fun g => g.app _ (nα P.A.S)) f.1.2.2.2).trans P.A.hx)
    ((congrArg (fun g => g.app _ (nω P.A.S)) f.1.2.2.2).trans P.A.hy)]
  rw [rH_congr f.1.2.2.2 _ _ P.A.hx P.A.hy]

/-- **The component functor** `ℱ_q(K; x, y) ⥤ Discrete 𝔖K(x, y)_q`. -/
noncomputable def fnComp :
    FN K q x y ⥤ Discrete ((EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K)
      (Rig.mk y)).obj (op ⦋q⦌)) where
  obj P := ⟨fnVal P⟩
  map f := eqToHom (congrArg Discrete.mk (fnVal_hom f))

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
