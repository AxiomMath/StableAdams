module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.Strings
public import StableAdams.AlgebraicTopology.SimplicialCategory.DwyerKanFree
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.AttachingMap
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.LatchingUnion
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cube filtration of `S(𝔖K, 𝔖L)(x, y)`

For a monomorphism `i : L ⟶ K` surjective on vertices, with `S = S(𝔖K, 𝔖L)` (`SCatM`
of `markL i hs`) and `ℓ = lFun`:

* `HS a b = S(a, b)`, `ellH a b = ℓ : 𝔖K(a, b) ⟶ S(a, b)`, `μH` (total cube dimension of the
  letters), `FS a b d = {μH < d}` (`FS 0 = ⊥`, increasing, exhaustive);
* `HVS a b ⊆ S(a, b)`: the letter-free simplices (closed under faces and degeneracies);
* `PrS`, `φS`, `QS`: the products of letter-free factors and cubes `κS c = ℓ ∘ κ c`;
* **`muS_φS_le`**: `μH (φS p) ≤ Σ mᵢ`, and `p ∈ QS ↔ μH (φS p) < Σ mᵢ`;
* `βH : PrB ⟶ PrS` (`ℓ` on the `L`-word factors, identity on cubes), **`βH_φS`**:
  `βH ≫ φS = φB ≫ ℓ`; `QB ≤ βH⁻¹ QS`;
* **`cover_S`**: every simplex of `S(a, b)` is `φS α p` with `Σ mᵢ = μH`.
-/

open CategoryTheory Limits Opposite MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open _root_.SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
  StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch

variable {K L : SSet.{u}} (i : L ⟶ K) [Mono i]
  (hs : Function.Surjective (i.app (op (SimplexCategory.mk 0))))

/-- The vertices of `K`. -/
abbrev KV (K : SSet.{u}) : Type u := K.obj (op (SimplexCategory.mk 0))

/-- **The hom simplicial sets of `S(𝔖K, 𝔖L)`.** -/
abbrev HS (a b : KV K) : SSet.{u} := sHomL (markL i hs) (rob a) (rob b)

/-- **`ℓ` on homs.** -/
abbrev ellH (a b : KV K) : HB a b ⟶ HS i hs a b := (lFun (markL i hs)).map (rob a) (rob b)

/-- A simplex of `S(a, b)` as a morphism of the degree-`q` localization. -/
abbrev toL {a b : KV K} {q : ℕ} (g : (HS i hs a b).obj (op (SimplexCategory.mk q))) :
    (markLq i q).Q.obj (toDeg q (rob a)) ⟶ (markLq i q).Q.obj (toDeg q (rob b)) := g

/-- The measure of a simplex of `S(a, b)`. -/
abbrev μH {a b : KV K} {q : ℕ} (g : (HS i hs a b).obj (op (SimplexCategory.mk q))) : ℕ :=
  μS (toL i hs g)

/-- The letters of a simplex of `S(a, b)`. -/
abbrev letsH {a b : KV K} {q : ℕ} (g : (HS i hs a b).obj (op (SimplexCategory.mk q))) :
    List (Ltr (Ex i q)) :=
  lets (toL i hs g)

lemma ellH_app {a b : KV K} {q : ℕ} (f : (HB a b).obj (op (SimplexCategory.mk q))) :
    (ellH i hs a b).app _ f = (markLq i q).Q.map (f : toDeg q (rob a) ⟶ toDeg q (rob b)) := rfl

lemma μH_ell {a b : KV K} {q : ℕ} (f : (HB a b).obj (op (SimplexCategory.mk q))) :
    μH i hs ((ellH i hs a b).app _ f) = muL i (nfh f) :=
  μS_Q (X := toDeg q (rob a)) (Y := toDeg q (rob b)) f

lemma letsH_ell {a b : KV K} {q : ℕ} (f : (HB a b).obj (op (SimplexCategory.mk q))) :
    letsH i hs ((ellH i hs a b).app _ f) = [] ↔ ∀ b' ∈ nfh f, InL i b' :=
  lets_Q_nil (X := toDeg q (rob a)) (Y := toDeg q (rob b)) f

lemma HS_map {a b : KV K} {q k : ℕ} (θ : SimplexCategory.mk k ⟶ SimplexCategory.mk q)
    (g : (HS i hs a b).obj (op (SimplexCategory.mk q))) :
    (HS i hs a b).map θ.op g = (LopL hs θ).map (toL i hs g) := rfl

/-- **The filtration of `S(a, b)` by the measure.** -/
def FS (a b : KV K) (d : ℕ) : (HS i hs a b).Subcomplex where
  obj U := {g | μH (q := U.unop.len) i hs g < d}
  map {U _} f := fun g hg => lt_of_le_of_lt (μS_face hs f.unop (toL i hs (q := U.unop.len) g)) hg

lemma FS_zero (a b : KV K) : FS i hs a b 0 = ⊥ := by
  ext U f
  exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => h.elim⟩

lemma FS_mono (a b : KV K) : Monotone (FS i hs a b) :=
  fun _ _ h _ _ hf => lt_of_lt_of_le hf h

lemma FS_top (a b : KV K) : ⨆ d, FS i hs a b d = ⊤ := by
  ext U f
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.top_eq_univ,
    Set.mem_univ, iff_true]
  exact ⟨_, Nat.lt_succ_self (μH (q := U.unop.len) i hs f)⟩

/-- **The letter-free simplices.** -/
def HVS (a b : KV K) : (HS i hs a b).Subcomplex where
  obj U := {g | letsH (q := U.unop.len) i hs g = []}
  map {U _} f := fun g hg => letterFree_face hs f.unop (toL i hs (q := U.unop.len) g) hg

lemma μH_HVS {a b : KV K} {q : ℕ} (g : (HS i hs a b).obj (op (SimplexCategory.mk q)))
    (hg : g ∈ (HVS i hs a b).obj _) : μH i hs g = 0 := by
  change mS (lets (toL i hs g)) = 0
  rw [show lets (toL i hs g) = [] from hg]
  rfl

/-- `ℓ` carries `L`-words to letter-free simplices. -/
lemma HV_le_HVS (a b : KV K) : HV i a b ≤ (HVS i hs a b).preimage (ellH i hs a b) := by
  intro U f hf
  exact (letsH_ell i hs (q := U.unop.len) f).2 hf

/-- `ℓ` restricted to `L`-words. -/
abbrev ellV (a b : KV K) : (HV i a b : SSet.{u}) ⟶ (HVS i hs a b : SSet.{u}) :=
  res (ellH i hs a b) (HV i a b) (HVS i hs a b) (HV_le_HVS i hs a b)

/-! ### Composition maps -/

/-- Composition of three hom maps of `S(𝔖K, 𝔖L)`. -/
def cmp3S {P₁ P₂ P₃ : SSet.{u}} {a b c d : KV K} (g₁ : P₁ ⟶ HS i hs a b) (g₂ : P₂ ⟶ HS i hs b c)
    (g₃ : P₃ ⟶ HS i hs c d) : P₁ ⊗ (P₂ ⊗ P₃) ⟶ HS i hs a d where
  app U := ↾fun t =>
    (g₁.app U t.1 : ((markL i hs).U U.unop.len).Q.obj (toDeg _ (rob a)) ⟶ _) ≫
    (g₂.app U t.2.1 : ((markL i hs).U U.unop.len).Q.obj (toDeg _ (rob b)) ⟶ _) ≫
    (g₃.app U t.2.2 : ((markL i hs).U U.unop.len).Q.obj (toDeg _ (rob c)) ⟶ _)
  naturality U V φ := by
    ext t
    have n1 := NatTrans.naturality_apply g₁ φ t.1
    have n2 := NatTrans.naturality_apply g₂ φ t.2.1
    have n3 := NatTrans.naturality_apply g₃ φ t.2.2
    have e := ((Lop (markL i hs) φ.unop).map_comp
      (g₁.app U t.1 : ((markL i hs).U U.unop.len).Q.obj (toDeg _ (rob a)) ⟶ _)
      ((g₂.app U t.2.1 : ((markL i hs).U U.unop.len).Q.obj (toDeg _ (rob b)) ⟶ _) ≫
        (g₃.app U t.2.2 : ((markL i hs).U U.unop.len).Q.obj (toDeg _ (rob c)) ⟶ _))).trans
      (congrArg _ ((Lop (markL i hs) φ.unop).map_comp
        (g₂.app U t.2.1 : ((markL i hs).U U.unop.len).Q.obj (toDeg _ (rob b)) ⟶ _)
        (g₃.app U t.2.2 : ((markL i hs).U U.unop.len).Q.obj (toDeg _ (rob c)) ⟶ _)))
    refine Eq.trans ?_ e.symm
    change (g₁.app V ((P₁.map φ) t.1) : ((markL i hs).U V.unop.len).Q.obj (toDeg _ (rob a)) ⟶ _) ≫
      (g₂.app V ((P₂.map φ) t.2.1) : ((markL i hs).U V.unop.len).Q.obj (toDeg _ (rob b)) ⟶ _) ≫
      (g₃.app V ((P₃.map φ) t.2.2) : ((markL i hs).U V.unop.len).Q.obj (toDeg _ (rob c)) ⟶ _) = _
    rw [n1, n2, n3]
    rfl

/-- **The cube map into `S`.** -/
abbrev κS (c : Cell i) : c.Cub ⟶ HS i hs c.s0 c.s1 := c.κ ≫ ellH i hs c.s0 c.s1

/-- **The products for `S`.** -/
def PrS : KV K → KV K → List (Cell i) → SSet.{u}
  | x, y, [] => (HVS i hs x y : SSet.{u})
  | x, y, c :: α => PrS x c.s0 α ⊗ (c.Cub ⊗ (HVS i hs c.s1 y : SSet.{u}))

/-- **The composition map for `S`.** -/
def φS : (x y : KV K) → (α : List (Cell i)) → (PrS i hs x y α ⟶ HS i hs x y)
  | x, y, [] => (HVS i hs x y).ι
  | x, y, c :: α => cmp3S i hs (φS x c.s0 α) (κS i hs c) (HVS i hs c.s1 y).ι

/-- **The boundary part for `S`.** -/
def QS : (x y : KV K) → (α : List (Cell i)) → (PrS i hs x y α).Subcomplex
  | _, _, [] => ⊥
  | x, y, c :: α => (QS x c.s0 α).unionProd
      (c.bd.unionProd (⊥ : (HVS i hs c.s1 y : SSet.{u}).Subcomplex))

lemma φS_nil_app (x y : KV K) {q : ℕ} (p : (PrS i hs x y []).obj (op (SimplexCategory.mk q))) :
    (φS i hs x y []).app _ p = (p : (HVS i hs x y : SSet.{u}).obj (op (SimplexCategory.mk q))).1 :=
  rfl

lemma φS_cons_app (x y : KV K) (c : Cell i) (α : List (Cell i)) {q : ℕ}
    (p : (PrS i hs x c.s0 α).obj (op (SimplexCategory.mk q)))
    (k : c.Cub.obj (op (SimplexCategory.mk q)))
    (v : (HVS i hs c.s1 y : SSet.{u}).obj (op (SimplexCategory.mk q))) :
    toL i hs ((φS i hs x y (c :: α)).app _
      ((p, k, v) : (PrS i hs x y (c :: α)).obj (op (SimplexCategory.mk q)))) =
      toL i hs ((φS i hs x c.s0 α).app _ p) ≫ toL i hs ((κS i hs c).app _ k) ≫ toL i hs v.1 := rfl

lemma mem_QS_cons (x y : KV K) (c : Cell i) (α : List (Cell i)) {U : SimplexCategoryᵒᵖ}
    (p : (PrS i hs x y (c :: α)).obj U) :
    p ∈ (QS i hs x y (c :: α)).obj U ↔ p.1 ∈ (QS i hs x c.s0 α).obj U ∨ p.2.1 ∈ c.bd.obj U := by
  change p ∈ ((QS i hs x c.s0 α).unionProd
    (c.bd.unionProd (⊥ : (HVS i hs c.s1 y : SSet.{u}).Subcomplex))).obj U ↔ _
  constructor
  · rintro (⟨-, (⟨-, h⟩ | ⟨h, -⟩)⟩ | ⟨h, -⟩)
    · exact h.elim
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr ⟨h, trivial⟩
    · exact Or.inl ⟨trivial, Or.inr ⟨h, trivial⟩⟩

lemma μH_κS (c : Cell i) {q : ℕ} (k : c.Cub.obj (op (SimplexCategory.mk q))) :
    μH i hs ((κS i hs c).app _ k) = muL i (nfh (c.κ.app _ k)) :=
  μH_ell i hs (c.κ.app _ k)

/-- **The measure of a product point of `S`.** -/
theorem muS_φS_le : ∀ (x y : KV K) (α : List (Cell i)) {q : ℕ}
    (p : (PrS i hs x y α).obj (op (SimplexCategory.mk q))),
    μH i hs ((φS i hs x y α).app _ p) ≤ sumM i α ∧
      (p ∈ (QS i hs x y α).obj _ ↔ μH i hs ((φS i hs x y α).app _ p) < sumM i α)
  | x, y, [], q, p => by
    rw [φS_nil_app, μH_HVS i hs _ p.2]
    exact ⟨le_rfl, ⟨fun h => h.elim, fun h => absurd h (Nat.lt_irrefl _)⟩⟩
  | x, y, c :: α, q, ⟨p, k, v⟩ => by
    have ih := muS_φS_le x c.s0 α p
    have e : μH i hs ((φS i hs x y (c :: α)).app _ ((p, k, v) :
        (PrS i hs x y (c :: α)).obj (op (SimplexCategory.mk q)))) =
        μH i hs ((φS i hs x c.s0 α).app _ p) + (muL i (nfh (c.κ.app _ k)) + 0) := by
      unfold μH
      rw [φS_cons_app, μS_comp, μS_comp]
      exact congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (μH_κS i hs c k) (μH_HVS i hs _ v.2))
    rw [e, sumM_cons]
    have h1 := c.muL_κ_le k
    refine ⟨by omega, (mem_QS_cons i hs x y c α _).trans ⟨?_, ?_⟩⟩
    · rintro (h | h)
      · have := ih.2.1 h; omega
      · have := c.muL_κ_bd k ((c.mem_bd _).1 h); omega
    · intro h
      by_cases hb : k ∈ c.bd.obj _
      · exact Or.inr hb
      · refine Or.inl (ih.2.2 ?_)
        have := c.muL_κ_int k (not_not.1 ((c.mem_bd _).not.1 hb))
        omega

/-! ### The comparison map `PrB ⟶ PrS` -/

/-- **`ℓ` on the `L`-word factors, identity on the cubes.** -/
def βH : (x y : KV K) → (α : List (Cell i)) → (PrB i x y α ⟶ PrS i hs x y α)
  | x, y, [] => ellV i hs x y
  | x, y, c :: α => βH x c.s0 α ⊗ₘ (𝟙 c.Cub ⊗ₘ ellV i hs c.s1 y)

/-- **`βH ≫ φS = φB ≫ ℓ`.** -/
theorem βH_φS : ∀ (x y : KV K) (α : List (Cell i)),
    βH i hs x y α ≫ φS i hs x y α = φB i x y α ≫ ellH i hs x y
  | x, y, [] => rfl
  | x, y, c :: α => by
    have ih := βH_φS x c.s0 α
    ext U ⟨p, k, v⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, U = op (SimplexCategory.mk q) := ⟨U.unop.len, rfl⟩
    have h1 := congrArg (fun f => f.app (op (SimplexCategory.mk q)) p) ih
    simp only at h1
    change toL i hs ((φS i hs x y (c :: α)).app _ (((βH i hs x c.s0 α).app _ p, k,
        (ellV i hs c.s1 y).app _ v) : (PrS i hs x y (c :: α)).obj (op (SimplexCategory.mk q)))) =
      (markLq i q).Q.map (toM ((φB i x c.s0 α).app _ p) ≫ toM (c.κ.app _ k) ≫ toM v.1)
    rw [φS_cons_app]
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact congrArg₂ (· ≫ ·) h1 rfl

/-- `βH` preserves the boundary parts. -/
theorem QB_le_QS : ∀ (x y : KV K) (α : List (Cell i)),
    QB i x y α ≤ (QS i hs x y α).preimage (βH i hs x y α)
  | _, _, [] => fun _ _ h => h.elim
  | x, y, c :: α => by
    intro U p hp
    change (βH i hs x y (c :: α)).app U p ∈ (QS i hs x y (c :: α)).obj U
    rw [mem_QS_cons]
    rcases (mem_QB_cons i x y c α p).1 hp with h | h
    · exact Or.inl (QB_le_QS x c.s0 α U h)
    · exact Or.inr h

/-! ### Every simplex of `S(a, b)` is a product point -/

/-- Append a letter-free factor. -/
def appS {x y' y : KV K} {q : ℕ} : (α : List (Cell i)) →
    (PrS i hs x y' α).obj (op (SimplexCategory.mk q)) →
      (HVS i hs y' y : SSet.{u}).obj (op (SimplexCategory.mk q)) →
        (PrS i hs x y α).obj (op (SimplexCategory.mk q))
  | [], p, v => ⟨toL i hs (a := x) (b := y') p.1 ≫ toL i hs v.1, by
      change lets (_ ≫ _) = []
      rw [lets_comp, show lets (toL i hs v.1) = [] from v.2,
        show lets (toL i hs (a := x) (b := y') p.1) = [] from p.2]
      rfl⟩
  | c :: _, p, v => (p.1, p.2.1, ⟨toL i hs (a := c.s1) (b := y') p.2.2.1 ≫ toL i hs v.1, by
      change lets (_ ≫ _) = []
      rw [lets_comp, show lets (toL i hs v.1) = [] from v.2,
        show lets (toL i hs (a := c.s1) (b := y') p.2.2.1) = [] from p.2.2.2]
      rfl⟩)

lemma φS_appS {x y' y : KV K} {q : ℕ} :
    ∀ (α : List (Cell i)) (p : (PrS i hs x y' α).obj (op (SimplexCategory.mk q)))
      (v : (HVS i hs y' y : SSet.{u}).obj (op (SimplexCategory.mk q))),
      toL i hs ((φS i hs x y α).app _ (appS i hs α p v)) =
        toL i hs ((φS i hs x y' α).app _ p) ≫ toL i hs v.1
  | [], p, v => rfl
  | c :: α, p, v => by
    show toL i hs ((φS i hs x c.s0 α).app _ p.1) ≫ toL i hs ((κS i hs c).app _ p.2.1) ≫
        (toL i hs (a := c.s1) (b := y') p.2.2.1 ≫ toL i hs v.1) =
      (toL i hs ((φS i hs x c.s0 α).app _ p.1) ≫ toL i hs ((κS i hs c).app _ p.2.1) ≫
        toL i hs (a := c.s1) (b := y') p.2.2.1) ≫ toL i hs v.1
    simp only [Category.assoc]

/-- Composition of product points. -/
def compP {x y z : KV K} {q : ℕ} (α : List (Cell i)) :
    (α' : List (Cell i)) → (PrS i hs x y α).obj (op (SimplexCategory.mk q)) →
      (PrS i hs y z α').obj (op (SimplexCategory.mk q)) →
        (PrS i hs x z (α' ++ α)).obj (op (SimplexCategory.mk q))
  | [], p, p' => appS i hs α p p'
  | _ :: α', p, p' => (compP α α' p p'.1, p'.2.1, p'.2.2)

lemma φS_compP {x y z : KV K} {q : ℕ} (α : List (Cell i)) :
    ∀ (α' : List (Cell i)) (p : (PrS i hs x y α).obj (op (SimplexCategory.mk q)))
      (p' : (PrS i hs y z α').obj (op (SimplexCategory.mk q))),
      toL i hs ((φS i hs x z (α' ++ α)).app _ (compP i hs α α' p p')) =
        toL i hs ((φS i hs x y α).app _ p) ≫ toL i hs ((φS i hs y z α').app _ p')
  | [], p, p' => φS_appS i hs α p p'
  | c :: α', p, p' => by
    have ih := φS_compP α α' p p'.1
    change toL i hs ((φS i hs x c.s0 (α' ++ α)).app _ (compP i hs α α' p p'.1)) ≫ _ ≫ _ =
      _ ≫ (_ ≫ _ ≫ _)
    rw [ih]
    exact Category.assoc _ _ _

omit [Mono i] in
lemma sumM_append (α α' : List (Cell i)) : sumM i (α' ++ α) = sumM i α + sumM i α' := by
  unfold sumM; rw [List.map_append, List.sum_append, Nat.add_comm]

/-- **Every simplex of `S(a, b)` is a product point**, with total cube dimension its measure. -/
theorem cover_S {q : ℕ} : ∀ {X Y : (markLq i q).Localization} (g : X ⟶ Y),
    ∃ (α : List (Cell i))
      (p : (PrS i hs (dv X.as.obj) (dv Y.as.obj) α).obj (op (SimplexCategory.mk q))),
      toL i hs ((φS i hs _ _ α).app _ p) = g ∧ sumM i α = μS g := by
  let P : MorphismProperty (markLq i q).Localization := fun X Y g =>
    ∃ (α : List (Cell i))
      (p : (PrS i hs (dv X.as.obj) (dv Y.as.obj) α).obj (op (SimplexCategory.mk q))),
      toL i hs ((φS i hs _ _ α).app _ p) = g ∧ sumM i α = μS g
  have hc : P.IsStableUnderComposition := ⟨fun {X Y Z} f g hf hg => by
    obtain ⟨α, p, hp, hs1⟩ := hf
    obtain ⟨α', p', hp', hs2⟩ := hg
    refine ⟨α' ++ α, compP i hs α α' p p', ?_, ?_⟩
    · rw [φS_compP, hp, hp']
      rfl
    · rw [sumM_append, hs1, hs2, μS_comp]⟩
  have hP : P = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top' P (fun X Y f => ?_)
      (fun X Y e _ => ?_)
    · obtain ⟨α, p, hp, hs'⟩ := cover_B' i (q := q) (x := dv X) (y := dv Y) f
      refine ⟨α, (βH i hs (dv X) (dv Y) α).app _ p, ?_, ?_⟩
      · have := congrArg (fun h => h.app (op (SimplexCategory.mk q)) p) (βH_φS i hs (dv X) (dv Y) α)
        simp only at this
        refine this.trans ?_
        change (markLq i q).Q.map ((φB i (dv X) (dv Y) α).app _ p) = _
        rw [hp]
        rfl
      · rw [hs']
        exact (μS_Q (X := X) (Y := Y) f).symm
    · refine ⟨[], ⟨e.inv, (lets_iso e).2⟩, rfl, ?_⟩
      change 0 = mS (lets e.inv)
      rw [(lets_iso e).2]
      rfl
  intro X Y g
  have : P g := by rw [hP]; trivial
  exact this

/-- **Every simplex of `S(a, b)` is a product point** (vertex form). -/
theorem cover_S' {a b : KV K} {q : ℕ} (g : (HS i hs a b).obj (op (SimplexCategory.mk q))) :
    ∃ (α : List (Cell i)) (p : (PrS i hs a b α).obj (op (SimplexCategory.mk q))),
      (φS i hs a b α).app _ p = g ∧ sumM i α = μH i hs g :=
  cover_S i hs (toL i hs g)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
