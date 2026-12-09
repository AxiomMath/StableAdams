module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.EnrichedHomComparison
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.Naturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!

# The parametrized edge `e_D : C(x, y) × Δ[1] → D(C)`

For objects `x, y` and `K = C(x, y)`, `e_D(a, t)` (for `a ∈ K_n`, `t : [n] → [1]`) is the chain of
`D(C)_n` with objects `x` on `t⁻¹(0)` and `y` on `t⁻¹(1)`, whose arrows are the identities except the
sole crossing arrow, which is `a`. It is the reindexing along `t` of the one-arrow chain `x →a y`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification.Univ

universe u v

namespace CohCmpU

open SSet StableAdams.GammaSpaceHomotopyTheory CoherentMapRes MappingSpace Binerve FreeChain CoherentCmpU CoherentMapResU PinchedU PinchedKanU

section Arr

variable {O : Type u} [EnrichedCategory SSet.{u} O]

/-- The one-arrow chain `p →a q` in the level category `C_n`. -/
def arr1 {p q : O} {n : ℕ} (a : (EnrichedCategory.Hom (V := SSet.{u}) p q).obj (op ⦋n⦌)) :
    ComposableArrows (Lvl O n) 1 :=
  ComposableArrows.mk₁ (X₀ := (⟨p⟩ : Lvl O n)) (X₁ := ⟨q⟩) a

lemma arr1_map01 {p q : O} {n : ℕ} (a : (EnrichedCategory.Hom (V := SSet.{u}) p q).obj (op ⦋n⦌))
    (h : (0 : Fin 2) ≤ 1) : (arr1 a).map (homOfLE h) = a := rfl

lemma arr1_obj {p q : O} {n n' : ℕ} (a : (EnrichedCategory.Hom (V := SSet.{u}) p q).obj (op ⦋n⦌))
    (a' : (EnrichedCategory.Hom (V := SSet.{u}) p q).obj (op ⦋n'⦌)) (j : Fin 2) :
    (⟨((arr1 a).obj j).as⟩ : Lvl O n') = (arr1 a').obj j := by
  fin_cases j <;> rfl

lemma arr1_lvlMap {p q : O} {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌)
    (a : (EnrichedCategory.Hom (V := SSet.{u}) p q).obj (op ⦋n⦌)) :
    arr1 a ⋙ lvlMap θ = arr1 ((EnrichedCategory.Hom (V := SSet.{u}) p q).map θ.op a) := by
  refine ComposableArrows.ext (fun j => arr1_obj a _ j) fun r hr => ?_
  obtain rfl : r = 0 := by omega
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- A chain functor with equal endpoints sends the arrow to the identity, after any restriction. -/
lemma map_eq_of_eq {n p : ℕ} (S : ComposableArrows (Lvl O n) 1) (i j : Fin 2) (h : i ≤ j) (hij : i = j)
    (σ σ' : ⦋p⦌ ⟶ ⦋n⦌) : (lvlMap σ).map (S.map (homOfLE h)) = (lvlMap σ').map (S.map (homOfLE h)) := by
  subst hij
  rw [show homOfLE h = 𝟙 i from rfl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- The reindexing `t^*` of a one-arrow chain. -/
def reidx {n : ℕ} (t : ⦋n⦌ ⟶ ⦋1⦌) (S : ComposableArrows (Lvl O n) 1) : ComposableArrows (Lvl O n) n :=
  (SimplexCategory.toCat.map t).toFunctor ⋙ S

lemma reidx_map {n : ℕ} (t : ⦋n⦌ ⟶ ⦋1⦌) (S : ComposableArrows (Lvl O n) 1) {i j : Fin (n + 1)} (h : i ≤ j) :
    (reidx t S).map (homOfLE h) = S.map (homOfLE (t.toOrderHom.monotone h)) := rfl

lemma reidx_obj {n : ℕ} (t : ⦋n⦌ ⟶ ⦋1⦌) (S : ComposableArrows (Lvl O n) 1) (i : Fin (n + 1)) :
    (reidx t S).obj i = S.obj (t.toOrderHom i) := rfl

/-- **Restriction of a reindexed chain** (the face/degeneracy compatibility of `e_D`). -/
lemma pull_reidx {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋n⦌ ⟶ ⦋1⦌) {p q : O}
    (a : (EnrichedCategory.Hom (V := SSet.{u}) p q).obj (op ⦋n⦌)) :
    pullChain θ (reidx t (arr1 a)) = reidx (θ ≫ t) (arr1 ((EnrichedCategory.Hom (V := SSet.{u}) p q).map θ.op a)) := by
  refine CategoryTheory.Functor.ext (fun j => arr1_obj a ((EnrichedCategory.Hom (V := SSet.{u}) p q).map θ.op a) _)
    fun i j f => ?_
  exact Functor.congr_hom (arr1_lvlMap θ a)
    ((SimplexCategory.toCat.map t).toFunctor.map ((SimplexCategory.toCat.map θ).toFunctor.map f))

end Arr

variable {O : Type u} [EnrichedCategory SSet.{u} O] (x y : (hcNerve.{u, u} O) _⦋0⦌)

/-- The chain `e_D(a, t)`. -/
def eDfun {n : ℕ} (a : (KH x y).obj (op ⦋n⦌)) (t : ⦋n⦌ ⟶ ⦋1⦌) : ComposableArrows (Lvl O n) n :=
  reidx t (arr1 a)

/-- **`e_D : C(x, y) × Δ[1] → D(C)`.** -/
def eD : KH x y ⊗ Δ[1] ⟶ D O where
  app U := ↾fun at' => eDfun x y (n := U.unop.len) at'.1 (stdSimplex.objEquiv at'.2)
  naturality U V θ := by
    ext ⟨a, t⟩
    exact (pull_reidx θ.unop (stdSimplex.objEquiv t) a).symm

lemma eD_app {U : SimplexCategoryᵒᵖ} (a : (KH x y).obj U) (t : (Δ[1] : SSet.{u}).obj U) :
    (eD x y).app U (a, t) = eDfun x y (n := U.unop.len) a (stdSimplex.objEquiv t) := rfl

/-! ### The formulas for `e_D` -/

section Formulas

variable {n : ℕ} (a : (KH x y).obj (op ⦋n⦌)) (t : ⦋n⦌ ⟶ ⦋1⦌)

lemma arr1_obj_zero {p q : O} {m : ℕ} (b : (EnrichedCategory.Hom (V := SSet.{u}) p q).obj (op ⦋m⦌)) :
    (arr1 b).obj 0 = ⟨p⟩ := rfl

lemma arr1_obj_one {p q : O} {m : ℕ} (b : (EnrichedCategory.Hom (V := SSet.{u}) p q).obj (op ⦋m⦌)) :
    (arr1 b).obj 1 = ⟨q⟩ := rfl

/-- On a constant ordinal map `e_D` is the constant identity chain. -/
lemma eDfun_const (e : Fin 2) : eDfun x y a (SimplexCategory.const _ _ e) = constChain ((arr1 a).obj e).as n := by
  refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (arr1 a).map (homOfLE (le_refl e)) = 𝟙 _
  rw [show homOfLE (le_refl e) = 𝟙 e from rfl, CategoryTheory.Functor.map_id]

end Formulas

/-! ### Vertices of the coherent nerve -/

section Vertices

variable {P : Type u} [EnrichedCategory SSet.{u} P]

/-- **A vertex of `N_hc C` is the constant simplex at its object.** -/
lemma vertex_eq_mixed {Q : Type v} [EnrichedCategory SSet.{u} Q]
    (z : (hcNerve.{u, v} Q) _⦋0⦌) : z = constSimplex (vo z) 0 := by
  refine EnrichedFunctor.ext SSet.{u} (fun a => ?_) fun a b => ?_
  · obtain ⟨⟨i⟩⟩ := a
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · obtain ⟨⟨i⟩⟩ := a
    obtain ⟨⟨j⟩⟩ := b
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    erw [eqToHom_refl, Category.comp_id]
    let a0 : Binerve.T.{u} 0 := SimplicialThickening.mk (ULift.up 0)
    have hid : 𝟙 (EnrichedCategory.Hom (V := SSet.{u}) a0 a0) = toUnit _ ≫ eId SSet.{u} a0 :=
      CubeNerve.hom_ext_path_self _ _ _
    change z.map a0 a0 = toUnit _ ≫ eId SSet.{u} (z.obj a0)
    rw [← Category.id_comp (z.map a0 a0), hid, Category.assoc, z.map_id]

lemma vertex_eq (z : (hcNerve.{u, u} P) _⦋0⦌) : z = constSimplex (vo z) 0 :=
  vertex_eq_mixed z

lemma constSimplex_map (p : P) {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) :
    (hcNerve.{u, u} P).map θ.op (constSimplex p k) = constSimplex p m :=
  EnrichedFunctor.ext SSet.{u} (fun _ => rfl) fun a b => by
    erw [eqToHom_refl, Category.comp_id]
    change _ ≫ toUnit _ ≫ eId SSet.{u} p = toUnit _ ≫ eId SSet.{u} p
    rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]

/-- **The constant simplices at a vertex.** -/
lemma const_vertex (z : (hcNerve.{u, u} P) _⦋0⦌) (m : ℕ) :
    (hcNerve.{u, u} P).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op z = constSimplex (vo z) m := by
  conv_lhs => rw [vertex_eq z]
  exact constSimplex_map _ _

end Vertices

/-! ### Adjoints of prism maps -/

section Adjoint

variable {K N : SSet.{u}} (g : K ⊗ Δ[1] ⟶ N) (u v : N _⦋0⦌)
  (h0 : ∀ (U : SimplexCategoryᵒᵖ) (k : K.obj U), g.app U (k, CubeNerve.cst 0 U) = N.map (U.unop.const ⦋0⦌ 0).op u)
  (h1 : ∀ (U : SimplexCategoryᵒᵖ) (k : K.obj U), g.app U (k, CubeNerve.cst 1 U) = N.map (U.unop.const ⦋0⦌ 0).op v)

include h0 h1 in
lemma adj_ends (U : SimplexCategoryᵒᵖ) (k : K.obj U) :
    endIncl U.unop 0 ≫ (SSet.yonedaEquiv.symm k ▷ Δ[1]) ≫ g = SSet.const u ∧
      endIncl U.unop 1 ≫ (SSet.yonedaEquiv.symm k ▷ Δ[1]) ≫ g = SSet.const v := by
  refine ⟨NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun β => ?_),
    NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun β => ?_)⟩
  · exact h0 V _
  · exact h1 V _

/-- The value of the adjoint on a simplex. -/
noncomputable def adjFun (U : SimplexCategoryᵒᵖ) (k : K.obj U) : (FMap u v).obj U :=
  ⟨(SSet.yonedaEquiv.symm k ▷ Δ[1]) ≫ g, (adj_ends g u v h0 h1 U k).1, (adj_ends g u v h0 h1 U k).2⟩

lemma adjFun_natural {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (k : K.obj U) :
    adjFun g u v h0 h1 V (K.map θ k) = (FMap u v).map θ (adjFun g u v h0 h1 U k) := by
  apply Subtype.ext
  have e : (SSet.yonedaEquiv.symm (K.map θ k) ▷ Δ[1]) =
      (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ (SSet.yonedaEquiv.symm k ▷ Δ[1]) := by
    rw [← MonoidalCategory.comp_whiskerRight, SSet.yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop]
  exact (congrArg (· ≫ g) e).trans (Category.assoc _ _ _)

/-- **The adjoint** `K → Map_N(u, v)` of a prism map `K × Δ[1] → N` with constant ends. -/
noncomputable def adjF : K ⟶ FMap u v where
  app U := ↾fun k => adjFun g u v h0 h1 U k
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun k => adjFun_natural g u v h0 h1 θ k

lemma adjF_app (U : SimplexCategoryᵒᵖ) (k : K.obj U) :
    ((adjF g u v h0 h1).app U k).1 = (SSet.yonedaEquiv.symm k ▷ Δ[1]) ≫ g := rfl

end Adjoint

/-! ### Interval maps of `η` on a reindexed one-arrow chain -/

section PhiReidx

variable {P : Type u} [EnrichedCategory SSet.{u} P]

/-- **The preceding-endpoint formula on a chain with one crossing**: on an interval containing the
crossing gap `c + 1`, the interval map of `Φ(t^* S)` is the arrow of `S`, restricted along the
coordinate of the tuple at the crossing gap; all other factors are identities. -/
lemma phiApp_reidx {n q : ℕ} (t : ⦋n⦌ ⟶ ⦋1⦌) (S : ComposableArrows (Lvl P n) 1) (c : Fin n)
    (hc0 : t.toOrderHom c.castSucc = 0) (hc1 : t.toOrderHom c.succ = 1) {i j : Fin (n + 1)}
    (τ : HomT.{u} i j (op ⦋q⦌)) (hi : i ≤ c.castSucc) (hj : c.succ ≤ j) :
    phiApp (reidx t S) τ = (lvlMap (stdSimplex.objEquiv (τ.1 ⟨c.succ, lt_of_le_of_lt hi c.castSucc_lt_succ, hj⟩))).map
      (S.map (homOfLE (t.toOrderHom.monotone τ.2))) := by
  set σ := stdSimplex.objEquiv (τ.1 ⟨c.succ, lt_of_le_of_lt hi c.castSucc_lt_succ, hj⟩)
  let b' : ∀ r : Fin n, chObj (reidx t S) q r.castSucc ⟶ chObj (reidx t S) q r.succ := fun r =>
    (lvlMap σ).map (S.map (homOfLE (t.toOrderHom.monotone (Fin.castSucc_le_succ r))))
  have h1 : (chain (reidx t S) τ).map (homOfLE τ.2) =
      (ComposableArrows.mkOfObjOfMapSucc (chObj (reidx t S) q) b').map (homOfLE τ.2) := by
    refine mk_map_congr _ _ _ _ _ _ fun r hr1 hr2 => ?_
    have h0 : i < r.succ := lt_of_le_of_lt hr1 r.castSucc_lt_succ
    change (lvlMap (stdSimplex.objEquiv (extT τ r))).map (S.map (homOfLE _)) = (lvlMap σ).map (S.map (homOfLE _))
    rcases lt_trichotomy r c with h | h | h
    · refine map_eq_of_eq S (t.toOrderHom r.castSucc) (t.toOrderHom r.succ) _ ?_ _ _
      have e1 : t.toOrderHom r.succ = 0 := le_antisymm (hc0 ▸ t.toOrderHom.monotone
        (Fin.succ_le_castSucc_iff.2 h)) (Fin.zero_le _)
      have e0 : t.toOrderHom r.castSucc = 0 := le_antisymm (e1 ▸ t.toOrderHom.monotone (Fin.castSucc_le_succ r))
        (Fin.zero_le _)
      exact e0.trans e1.symm
    · subst h
      rw [extT_of _ r ⟨h0, hr2⟩]
    · refine map_eq_of_eq S (t.toOrderHom r.castSucc) (t.toOrderHom r.succ) _ ?_ _ _
      have e0 : t.toOrderHom r.castSucc = 1 := le_antisymm (Fin.le_last _) (hc1 ▸ t.toOrderHom.monotone
        (Fin.succ_le_castSucc_iff.2 h))
      have e1 : t.toOrderHom r.succ = 1 := le_antisymm (Fin.le_last _) (e0 ▸ t.toOrderHom.monotone (Fin.castSucc_le_succ r))
      exact e0.trans e1.symm
  have h2 : ComposableArrows.mkOfObjOfMapSucc (chObj (reidx t S) q) b' = reidx t S ⋙ lvlMap σ := by
    refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r hr]
    rfl
  have h3 := Functor.congr_hom h2 (homOfLE τ.2)
  unfold phiApp
  rw [h1]
  exact h3.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Transport of the arrow of a one-arrow chain to its endpoints. -/
lemma cast_arr1 {p q : P} {m r : ℕ} (b : (EnrichedCategory.Hom (V := SSet.{u}) p q).obj (op ⦋m⦌)) (σ : ⦋r⦌ ⟶ ⦋m⦌)
    (i j : Fin 2) (h : i ≤ j) (hi : i = 0) (hj : j = 1)
    (E : EnrichedCategory.Hom (V := SSet.{u}) ((arr1 b).obj i).as ((arr1 b).obj j).as =
      EnrichedCategory.Hom (V := SSet.{u}) p q) :
    (eqToHom E).app (op ⦋r⦌) ((lvlMap σ).map ((arr1 b).map (homOfLE h))) =
      (EnrichedCategory.Hom (V := SSet.{u}) p q).map σ.op b := by
  subst hi hj
  rfl

end PhiReidx

/-! ### The preceding endpoint of the crossing gap on canonical points -/

section Combin

open CubeNerve SimplicialThickening Pinched CoherentHorn

variable {n q : ℕ}

/-- The crossing gap `k + 1 ∈ (0, n + 1]` of the staircase `P_k`. -/
def crossGap (k : Fin (n + 1)) :
    Gap (n := n + 1) (⟨p0.{u} (n := n)⟩ : Binerve.T.{u} (n + 1)).as.down (⟨pL.{u} (n := n)⟩ : Binerve.T.{u} (n + 1)).as.down :=
  ⟨k.succ, Fin.succ_pos k, Fin.le_last _⟩

lemma mem_pathSet_ofCube (X : (Cube (CubeNerve.Int (p0.{u} (n := n)) pL)).obj (op ⦋q⦌)) (v : Fin (q + 1))
    (s : Fin (n + 2)) :
    s ∈ pathSet (((cubeIso (p0_le_pL'.{u} (n := n))).inv.app (op ⦋q⦌) X).obj v) ↔
      s = 0 ∨ s = Fin.last _ ∨ ∃ h : (0 : Fin (n + 2)) < s ∧ s < Fin.last _,
        ival (cv X ⟨ULift.up s, h.1, h.2⟩) v = 1 := by
  change ULift.up s ∈ (cubePath (p0_le_pL'.{u} (n := n)) {w' | (stdSimplex.objEquiv (cv X w')).toOrderHom v = 1}).I ↔ _
  constructor
  · rintro ((h | h) | ⟨w', hw', e⟩)
    · exact Or.inl (congrArg ULift.down h)
    · exact Or.inr (Or.inl (congrArg ULift.down h))
    · refine Or.inr (Or.inr ⟨⟨?_, ?_⟩, ?_⟩)
      · have := w'.2.1; rw [e] at this; exact this
      · have := w'.2.2; rw [e] at this; exact this
      · have hw : w' = ⟨ULift.up s, by have := w'.2.1; rw [e] at this; exact this,
          by have := w'.2.2; rw [e] at this; exact this⟩ := Subtype.ext e
        rw [← hw]; exact hw'
  · rintro (h | h | ⟨h, hv⟩)
    · exact Or.inl (Or.inl (congrArg ULift.up h))
    · exact Or.inl (Or.inr (congrArg ULift.up h))
    · exact Or.inr ⟨⟨ULift.up s, h.1, h.2⟩, hv, rfl⟩

/-- **The preceding endpoint of the crossing gap** of the canonical point of a flag pair in the piece
`k` is the maximum of the positive flag. -/
lemma uMax_canon (w : WPU.{u} n q) (k : Fin (n + 1)) (hk : InPiece k w) (v : Fin (q + 1)) :
    uMax (pathSet (((cubeIso (p0_le_pL'.{u} (n := n))).inv.app (op ⦋q⦌) (canon (zk k) ⟨p0⟩ ⟨pL⟩ w)).obj v))
      (pathSet_left _) (crossGap k) = (((w.P.B v).max' (w.P.nonempty v)).down).castSucc := by
  set m := ((w.P.B v).max' (w.P.nonempty v)).down
  have hmB : (ULift.up m : Lb.{u} n) ∈ w.P.B v := Finset.max'_mem _ (w.P.nonempty v)
  have hmk : m ≤ k := hk.1 _ (w.P.mono (Fin.le_last _) hmB)
  have hk' := k.2
  refine uMax_eq _ _ _ _ ?_ ?_ ?_
  · rw [mem_pathSet_ofCube]
    by_cases hm0 : m = 0
    · exact Or.inl (by rw [hm0]; rfl)
    · refine Or.inr (Or.inr ⟨⟨?_, ?_⟩, ?_⟩)
      · rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_zero]
        exact Nat.pos_of_ne_zero (fun h => hm0 (Fin.ext h))
      · rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_last]; omega
      · refine (ival_canon (U := op ⦋q⦌) (z := zk k) (a := ⟨p0.{u} (n := n)⟩) (b := ⟨pL.{u} (n := n)⟩) w _ v).2 (Or.inl ⟨zk_snd_of_le k _ (by simpa using hmk), ?_⟩)
        have e : (zk k m.castSucc).1 = m := Fin.ext (by rw [zk_fst_of_le k _ (by simpa using hmk)]; simp)
        change (ULift.up (zk k m.castSucc).1 : Lb.{u} n) ∈ w.P.B v
        rw [e]; exact hmB
  · change m.castSucc < k.succ
    rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]
    have : m.val ≤ k.val := hmk
    omega
  · intro s hs hsr
    change s < k.succ at hsr
    have hsk : s.val ≤ k.val := by rw [Fin.lt_def, Fin.val_succ] at hsr; omega
    rcases (mem_pathSet_ofCube _ v s).1 hs with h | h | ⟨h, hv⟩
    · rw [h]; exact Fin.zero_le _
    · rw [h, Fin.lt_def] at hsr; simp at hsr; omega
    · rcases (ival_canon (U := op ⦋q⦌) (z := zk k) (a := ⟨p0.{u} (n := n)⟩) (b := ⟨pL.{u} (n := n)⟩) w _ v).1 hv with ⟨-, h2⟩ | ⟨h2, -⟩
      · have e : ((zk k s).1).val = s.val := zk_fst_of_le k s hsk
        have hle : (ULift.up (zk k s).1 : Lb.{u} n) ≤ ULift.up m := Finset.le_max' _ _ h2
        change (zk k s).1 ≤ m at hle
        rw [Fin.le_def] at hle ⊢
        simp only [Fin.val_castSucc]
        omega
      · change (zk k s).2 = 1 at h2
        rw [zk_snd_of_le k s hsk] at h2
        exact absurd h2 (by decide)

end Combin

/-! ### The adjoint of `η_C e_D` -/

lemma eDeta_end (e : Fin 2) (U : SimplexCategoryᵒᵖ) (k : (KH x y).obj U) :
    (eD x y ≫ eta).app U (k, CubeNerve.cst e U) =
      constSimplex ((arr1 (n := U.unop.len) k).obj e).as U.unop.len := by
  change eta.app U (eDfun x y (n := U.unop.len) k (SimplexCategory.const _ _ e)) = _
  rw [eDfun_const]
  exact eta_constChain _ U

lemma eDeta_zero (U : SimplexCategoryᵒᵖ) (k : (KH x y).obj U) :
    (eD x y ≫ eta).app U (k, CubeNerve.cst 0 U) = (hcNerve.{u, u} O).map (U.unop.const ⦋0⦌ 0).op x := by
  rw [eDeta_end, const_vertex]
  rfl

lemma eDeta_one (U : SimplexCategoryᵒᵖ) (k : (KH x y).obj U) :
    (eD x y ≫ eta).app U (k, CubeNerve.cst 1 U) = (hcNerve.{u, u} O).map (U.unop.const ⦋0⦌ 0).op y := by
  rw [eDeta_end, const_vertex]
  rfl

/-- **The adjoint `K → Map_{N_hc C}(x, y)` of `η_C e_D`.** -/
noncomputable def adjE : KH x y ⟶ FMap x y :=
  adjF (eD x y ≫ eta) x y (eDeta_zero x y) (eDeta_one x y)

end CohCmpU

end StableAdams.SectionedFibrationClassification.Univ

namespace StableAdams.SectionedFibrationClassification.Univ

universe u

namespace CohCmpU

open SSet StableAdams.GammaSpaceHomotopyTheory CoherentMapRes MappingSpace Binerve FreeChain CoherentCmpU CoherentMapResU PinchedU PinchedKanU CubeNerve Pinched CoherentHorn

variable {O : Type u} [EnrichedCategory SSet.{u} O] (x y : (hcNerve.{u, u} O) _⦋0⦌)

/-- The value of `η_C e_D` on a staircase is `η` of the chain `e_D` of the restricted simplex. -/
lemma adjE_wk {n : ℕ} (a : (KH x y).obj (op ⦋n⦌)) (k : Fin (n + 1)) :
    ((adjE x y).app _ a).1.app (op ⦋n + 1⦌) (wk.{u} k) =
      eta.app _ (eDfun x y ((KH x y).map (stdSimplex.objEquiv (wk.{u} k).1).op a)
        (stdSimplex.objEquiv (wk.{u} k).2)) := rfl

/-- **The transported interval map of `η` on a reindexed one-arrow chain.** -/
lemma eta_reidx_cast {N q : ℕ} {p p' : O} (t : ⦋N⦌ ⟶ ⦋1⦌)
    (b' : (EnrichedCategory.Hom (V := SSet.{u}) p p').obj (op ⦋N⦌)) (c : Fin N)
    (hc0 : t.toOrderHom c.castSucc = 0) (hc1 : t.toOrderHom c.succ = 1) (a b : Binerve.T.{u} N)
    (h : a.as.down ≤ c.castSucc) (h' : c.succ ≤ b.as.down) (ha : t.toOrderHom a.as.down = 0)
    (hb : t.toOrderHom b.as.down = 1) (P : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (E : EnrichedCategory.Hom (V := SSet.{u}) ((eta.app (op ⦋N⦌) (reidx t (arr1 b'))).obj a)
      ((eta.app (op ⦋N⦌) (reidx t (arr1 b'))).obj b) = EnrichedCategory.Hom (V := SSet.{u}) p p') :
    (eqToHom E).app _ (((eta.app (op ⦋N⦌) (reidx t (arr1 b'))).map a b).app _ P) =
      (EnrichedCategory.Hom (V := SSet.{u}) p p').map (stdSimplex.objEquiv ((((theta.{u} N).map a b).app _ P :
        HomT.{u} a.as.down b.as.down (op ⦋q⦌)).1 ⟨c.succ, lt_of_le_of_lt h c.castSucc_lt_succ, h'⟩)).op b' := by
  have key := phiApp_reidx t (arr1 b') c hc0 hc1
    (((theta.{u} N).map a b).app _ P : HomT.{u} a.as.down b.as.down (op ⦋q⦌)) h h'
  exact (congrArg (fun z => (eqToHom E).app _ z) key).trans (cast_arr1 b' _ _ _ _ ha hb E)

/-- A mixed cube map of a simplex of `Map_{N_hc C}(x, y)` is its interval map, transported. -/
lemma Tab_eq_app {n q' : ℕ} (f : (FMap x y).obj (op ⦋n⦌)) (w : ((Δ[n] : SSet.{u}) ⊗ Δ[1]).obj (op ⦋q'⦌))
    (a b : Binerve.T.{u} q') (h : a.as ≤ b.as) (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1)
    {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    (Tab f w a b h ha hb).app U X = (eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{u}) p q)
      ((f_obj f w a).trans (obz_bot ha)) ((f_obj f w b).trans (obz_top hb)))).app U
        (((f.1.app _ w).map a b).app U ((cubeIso h).inv.app U X)) := by
  unfold Tab TF
  erw [toData_tr, toData_f, Category.assoc, Category.assoc, eqToHom_trans]
  rfl

/-- The tuple of preceding endpoints of a cube point of the top interval of `T[n + 1]`. -/
noncomputable def tauX {n q : ℕ} (X : (Cube (CubeNerve.Int (p0.{u} (n := n)) pL)).obj (op ⦋q⦌)) :
    HomT.{u} (n := n + 1) 0 (Fin.last _) (op ⦋q⦌) :=
  ((theta.{u} (n + 1)).map ⟨p0⟩ ⟨pL⟩).app _ ((cubeIso (p0_le_pL'.{u} (n := n))).inv.app _ X)

/-- The preceding endpoint of the crossing gap `k + 1`. -/
noncomputable def sigX {n q : ℕ} (k : Fin (n + 1)) (X : (Cube (CubeNerve.Int (p0.{u} (n := n)) pL)).obj (op ⦋q⦌)) :
    ⦋q⦌ ⟶ ⦋n + 1⦌ :=
  stdSimplex.objEquiv ((tauX X).1 (crossGap.{u} k))

/-- **The top cube map of `η_C e_D` on the staircase `P_k`**: the restriction of `a` along the
preceding endpoint of the crossing gap, followed by the first projection of the staircase. -/
lemma TopK_adjE {n q : ℕ} (a : (KH x y).obj (op ⦋n⦌)) (k : Fin (n + 1))
    (X : (Cube (CubeNerve.Int (p0.{u} (n := n)) pL)).obj (op ⦋q⦌)) :
    (TopK ((adjE x y).app _ a) k).app _ X =
      (KH x y).map (sigX k X ≫ stdSimplex.objEquiv (wk.{u} k).1).op a := by
  have ht0 : (stdSimplex.objEquiv (wk.{u} k).2).toOrderHom k.castSucc = 0 := zk_snd_of_le k _ (by simp)
  have ht1 : (stdSimplex.objEquiv (wk.{u} k).2).toOrderHom k.succ = 1 := zk_snd_of_lt k _ (by simp)
  refine (Tab_eq_app x y _ _ _ _ _ _ _ X).trans ?_
  refine (eta_reidx_cast (stdSimplex.objEquiv (wk.{u} k).2) ((KH x y).map (stdSimplex.objEquiv (wk.{u} k).1).op a)
    k ht0 ht1 ⟨p0⟩ ⟨pL⟩ (Fin.zero_le _) (Fin.le_last _) (zk_zero k) (zk_last k) _ _).trans ?_
  rw [← Functor.map_comp_apply, ← op_comp]
  rfl

/-- **The adjoint of `η_C e_D` is `pinch^* κ`** (equality of the actual maps, no Kan hypothesis). -/
theorem adjE_eq : adjE x y = kappa x y ≫ rightPinch x y := by
  rw [← cancel_mono (fullMapIsoFixU x y).hom, Category.assoc,
    CoherentMapResU.coherent_mapping_space_resolution_identification_fixed, kappa, Category.assoc, Iso.inv_hom_id_assoc]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a => ?_)
  obtain ⟨⟨m⟩⟩ := U
  apply ULift.ext
  change (wIsoL m).inv ≫ PhiW ((adjE x y).app _ a) = rhoL m ≫ psiL m ≫ SSet.yonedaEquiv.symm a
  rw [Iso.inv_comp_eq]
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨q⟩⟩ := V
  change phiF ((adjE x y).app _ a) w = (KH x y).map (stdSimplex.objEquiv
    ((psiL m).app _ ((rhoL m).app _ ((wIsoL m).hom.app _ w)))).op a
  refine (phiF_eq _ w).trans ?_
  rw [TopK_adjE]
  refine congrArg (fun g => (KH x y).map (Quiver.Hom.op g) a) ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => ?_))
  have hs : (sigX (kOf w) (canon (zk (kOf w)) ⟨p0⟩ ⟨pL⟩ w)).toOrderHom v =
      (((w.P.B v).max' (w.P.nonempty v)).down).castSucc := uMax_canon w (kOf w) (kOf_piece w) v
  have hmk : ((w.P.B v).max' (w.P.nonempty v)).down ≤ kOf w :=
    (kOf_piece w).1 _ (w.P.mono (Fin.le_last _) (Finset.max'_mem _ _))
  change (zk (kOf w) ((sigX (kOf w) (canon (zk (kOf w)) ⟨p0⟩ ⟨pL⟩ w)).toOrderHom v)).1 =
    ((w.P.B v).image (dnL m)).max' ((w.P.nonempty v).image _)
  rw [hs, Finset.max'_image (dnL m).monotone (w.P.B v) ((w.P.nonempty v).image _)]
  refine Fin.ext ?_
  rw [zk_fst_of_le _ _ (by simpa using hmk)]
  simp
  rfl

/-! ### Naturality, products, chosen objects -/

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- **Under local Kan the adjoint of `η_C e_D` is a weak equivalence.** -/
theorem adjE_weq [SSet.KanComplex (KH x y)] : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (adjE x y) := by
  have h1 := kappa_weq x y
  have h2 := rightPinch_weq x y
  rw [← KanQuillen.weakEquivalence_iff] at h1 h2 ⊢
  rw [adjE_eq]
  infer_instance

end CohCmpU

end StableAdams.SectionedFibrationClassification.Univ
