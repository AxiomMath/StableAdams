module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.EnrichedCategory
public import StableAdams.AlgebraicTopology.SimplicialNerve.Triangle
public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentCategory
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.FunctorExtension
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of `𝔖 K`: classes of letters and edges

* `pi0Map F : π₀ O ⥤ π₀ P` for an `SSet`-enriched functor (`π₀` on every hom);
* `pi0T_thin`: the component category of a thickening `T[n]` is thin;
* letter calculus in degree `0`: `lt_reidx`, `lt_ident`, `lt_comp`, and `lt_pi0` (the class of a
  letter does not depend on its path);
* `ec e hx hy`: the class in `π₀ 𝔖K` of the letter of a `1`-simplex `e`;
* `ec_degen`, `ec_comp`: degenerate edges give identities, `2`-simplices give composites.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison

open StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

/-! ### `π₀` of an enriched functor -/

section Pi0Map

variable {O P E : Type*} [EnrichedCategory SSet.{u} O] [EnrichedCategory SSet.{u} P]
  [EnrichedCategory SSet.{u} E]

/-- **`π₀ F : π₀ O ⥤ π₀ P`.** -/
def pi0Map (F : EnrichedFunctor SSet.{u} O P) : Pi0 O ⥤ Pi0 P where
  obj a := toPi0 (F.obj a)
  map {a b} φ := SSet.mapπ₀ (F.map a b) φ
  map_id a := congrArg SSet.π₀.mk (fmap_lid F 0 a)
  map_comp {a b c} φ ψ := by
    induction φ using SSet.π₀.rec with
    | mk f =>
      induction ψ using SSet.π₀.rec with
      | mk g => exact congrArg SSet.π₀.mk (fmap_lcomp F 0 f g)

lemma pi0Map_mk0 (F : EnrichedFunctor SSet.{u} O P) {a b : O}
    (f : (EnrichedCategory.Hom (V := SSet.{u}) a b) _⦋0⦌) :
    (pi0Map F).map (mk0 f) = mk0 ((F.map a b).app _ f) := rfl

end Pi0Map

/-! ### Generic heterogeneous-equality helpers -/

lemma functor_map_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x y x' y' : C}
    (hx : x = x') (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'} (h : HEq f f') :
    HEq (F.map f) (F.map f') := by
  subst hx hy; cases h; rfl

/-! ### Thickenings have thin component categories -/

/-- The union of two paths. -/
def pathUnion {J : Type*} [LinearOrder J] {i j : J} (p q : SimplicialThickening.Path i j) :
    SimplicialThickening.Path i j where
  I := p.I ∪ q.I
  left := Or.inl p.left
  right := Or.inl p.right
  left_le k hk := hk.elim (p.left_le k) (q.left_le k)
  le_right k hk := hk.elim (p.le_right k) (q.le_right k)

lemma pi0T_thin {n : ℕ} {a b : T.{u} n} (φ ψ : (toPi0 a : Pi0 (T.{u} n)) ⟶ toPi0 b) : φ = ψ := by
  induction φ using SSet.π₀.rec with
  | mk p =>
    induction ψ using SSet.π₀.rec with
    | mk q =>
      let P : a ⟶ b := nerveEquiv p
      let Q : a ⟶ b := nerveEquiv q
      let R : a ⟶ b := pathUnion P Q
      have hP : (P ⟶ R) := ⟨⟨⟨Set.subset_union_left⟩⟩⟩
      have hQ : (Q ⟶ R) := ⟨⟨⟨Set.subset_union_right⟩⟩⟩
      have e1 : SSet.π₀.mk (X := EnrichedCategory.Hom (V := SSet.{u}) a b) p =
          SSet.π₀.mk (nerveEquiv.symm R) := by
        rw [← nerveEquiv.symm_apply_apply p]
        exact SSet.π₀.sound (nerve.edgeMk hP)
      have e2 : SSet.π₀.mk (X := EnrichedCategory.Hom (V := SSet.{u}) a b) q =
          SSet.π₀.mk (nerveEquiv.symm R) := by
        rw [← nerveEquiv.symm_apply_apply q]
        exact SSet.π₀.sound (nerve.edgeMk hQ)
      exact e1.trans e2.symm

lemma pi0T_heq {n : ℕ} {a b a' b' : T.{u} n} (ha : a = a') (hb : b = b')
    (φ : (toPi0 a : Pi0 (T.{u} n)) ⟶ toPi0 b) (ψ : (toPi0 a' : Pi0 (T.{u} n)) ⟶ toPi0 b') :
    HEq φ ψ := by
  subst ha hb; exact heq_of_eq (pi0T_thin φ ψ)

/-! ### Letters of degree `0` -/

variable {K : SSet.{u}}

/-- The class in `π₀ 𝔖K` of a single letter of degree `0`. -/
abbrev lt {x y : Q K 0} (e : x ⟶ y) : (toPi0 (⟨x⟩ : Rig K)) ⟶ toPi0 ⟨y⟩ :=
  mk0 (show (EnrichedCategory.Hom (V := SSet.{u}) (⟨x⟩ : Rig K) ⟨y⟩) _⦋0⦌ from gen e)

lemma lt_eq_iota {n : ℕ} (σ : K _⦋n⦌) (a b : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋0⦌)) :
    lt (⟨⟨n, σ, a, b, p⟩, rfl, rfl⟩ : @Quiver.Hom (Q K 0) _ (vtx K σ a) (vtx K σ b)) =
      (pi0Map (iota σ)).map (mk0 p) := rfl

/-- **The class of a letter does not depend on its path.** -/
lemma lt_pi0 {n : ℕ} (σ : K _⦋n⦌) (a b : T.{u} n)
    (p p' : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋0⦌)) {x y : Q K 0}
    (h h' : vtx K σ a = x ∧ vtx K σ b = y) :
    lt (⟨⟨n, σ, a, b, p⟩, h⟩ : x ⟶ y) = lt (⟨⟨n, σ, a, b, p'⟩, h'⟩ : x ⟶ y) := by
  obtain ⟨rfl, rfl⟩ := h
  rw [lt_eq_iota, lt_eq_iota, pi0T_thin (mk0 p) (mk0 p')]

lemma lt_reidx {n n' : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) (σ : K _⦋n'⦌) (a b : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋0⦌)) {x y : Q K 0}
    (h1 : vtx K (K.map θ.op σ) a = x ∧ vtx K (K.map θ.op σ) b = y)
    (h2 : vtx K σ ((tf θ).obj a) = x ∧ vtx K σ ((tf θ).obj b) = y) :
    lt (⟨⟨n, K.map θ.op σ, a, b, p⟩, h1⟩ : x ⟶ y) =
      lt (⟨⟨n', σ, (tf θ).obj a, (tf θ).obj b, ((tf θ).map a b).app _ p⟩, h2⟩ : x ⟶ y) :=
  congrArg SSet.π₀.mk (CategoryTheory.Quotient.sound _ (R.reidx θ σ a b p h1 h2))

lemma lt_ident {n : ℕ} (σ : K _⦋n⦌) (a : T.{u} n) {x : Q K 0} (h : vtx K σ a = x)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a a).obj (op ⦋0⦌)) :
    lt (⟨⟨n, σ, a, a, p⟩, h, h⟩ : x ⟶ x) = 𝟙 _ := by
  rw [lt_pi0 σ a a p (lid 0 a) ⟨h, h⟩ ⟨h, h⟩]
  exact congrArg SSet.π₀.mk (CategoryTheory.Quotient.sound _ (R.ident σ a h))

lemma lt_comp {n : ℕ} (σ : K _⦋n⦌) (a b c : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋0⦌))
    (q : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj (op ⦋0⦌)) {x y z : Q K 0}
    (hx : vtx K σ a = x) (hy : vtx K σ b = y) (hz : vtx K σ c = z)
    (r : (EnrichedCategory.Hom (V := SSet.{u}) a c).obj (op ⦋0⦌)) :
    lt (⟨⟨n, σ, a, b, p⟩, hx, hy⟩ : x ⟶ y) ≫ lt (⟨⟨n, σ, b, c, q⟩, hy, hz⟩ : y ⟶ z) =
      lt (⟨⟨n, σ, a, c, r⟩, hx, hz⟩ : x ⟶ z) := by
  rw [lt_pi0 σ a c r (lcomp 0 p q) ⟨hx, hz⟩ ⟨hx, hz⟩]
  exact congrArg SSet.π₀.mk ((Quotient.functor (R K 0)).map_comp _ _ |>.symm.trans
    (CategoryTheory.Quotient.sound _ (R.comp σ a b c p q hx hy hz)))

/-! ### Classes of edges -/

/-- The objects `0, 1` of `T[1]`. -/
abbrev tt0 : T.{u} 1 := SimplicialThickening.mk (ULift.up 0)
abbrev tt1 : T.{u} 1 := SimplicialThickening.mk (ULift.up 1)

/-- The vertex of `T[1](0, 1)`. -/
abbrev q01 : (EnrichedCategory.Hom (V := SSet.{u}) tt0.{u} tt1).obj (op ⦋0⦌) :=
  StandardLocalizationComparison.CohNerve.p01

/-- **The class of the letter of a `1`-simplex**, with prescribed ends. -/
abbrev ec (e : K _⦋1⦌) {x y : Q K 0} (hx : vtx K e tt0 = x) (hy : vtx K e tt1 = y) :
    (toPi0 (⟨x⟩ : Rig K)) ⟶ toPi0 ⟨y⟩ :=
  lt (⟨⟨1, e, tt0, tt1, q01⟩, hx, hy⟩ : x ⟶ y)

lemma ec_heq (e : K _⦋1⦌) {x y x' y' : Q K 0} (hx : vtx K e tt0 = x) (hy : vtx K e tt1 = y)
    (hx' : vtx K e tt0 = x') (hy' : vtx K e tt1 = y') : HEq (ec e hx hy) (ec e hx' hy') := by
  subst hx hy hx' hy'; rfl

lemma ec_heq_of_eq {e e' : K _⦋1⦌} (h : e = e') {x y x' y' : Q K 0} (hx : vtx K e tt0 = x)
    (hy : vtx K e tt1 = y) (hx' : vtx K e' tt0 = x') (hy' : vtx K e' tt1 = y') :
    HEq (ec e hx hy) (ec e' hx' hy') := by
  subst h; exact ec_heq e hx hy hx' hy'

/-- The ordinal map `[1] → [n]`, `0 ↦ a`, `1 ↦ b`, for `a ≤ b`. -/
def thAB {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun i => if i = 0 then a else b, fun i j hij => by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi, hj]
      · simp [hi, hj, hab]
    · have hj : j ≠ 0 := by
        intro hj; subst hj
        exact hi (le_antisymm hij (Fin.zero_le _))
      simp [hi, hj]⟩

lemma tf_thAB_0 {n : ℕ} (a b : T.{u} n) (hab : a.as.down ≤ b.as.down) :
    (tf (thAB a.as.down b.as.down hab)).obj tt0 = a := by
  obtain ⟨⟨a⟩⟩ := a; rfl

lemma tf_thAB_1 {n : ℕ} (a b : T.{u} n) (hab : a.as.down ≤ b.as.down) :
    (tf (thAB a.as.down b.as.down hab)).obj tt1 = b := by
  obtain ⟨⟨b⟩⟩ := b; rfl

/-! ### Degenerate edges and `2`-simplices -/

lemma lt_ident' {n : ℕ} (σ : K _⦋n⦌) (a b : T.{u} n) (hab : a = b)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋0⦌)) {x : Q K 0}
    (h : vtx K σ a = x ∧ vtx K σ b = x) : lt (⟨⟨n, σ, a, b, p⟩, h⟩ : x ⟶ x) = 𝟙 _ := by
  subst hab
  exact lt_ident σ a h.1 p

lemma T0_eq (c d : T.{u} 0) : c = d := by
  obtain ⟨⟨c⟩⟩ := c
  obtain ⟨⟨d⟩⟩ := d
  rw [Subsingleton.elim c d]

/-- **Degenerate edges have identity classes.** -/
lemma ec_degen (v : K _⦋0⦌) {x : Q K 0}
    (hx : vtx K (K.map (SimplexCategory.σ 0).op v) tt0 = x)
    (hy : vtx K (K.map (SimplexCategory.σ 0).op v) tt1 = x) : ec _ hx hy = 𝟙 _ := by
  refine (lt_reidx (n := 1) (n' := 0) (SimplexCategory.σ 0) v tt0 tt1 q01 ⟨hx, hy⟩
    ⟨(vtx_map _ v tt0).symm.trans hx, (vtx_map _ v tt1).symm.trans hy⟩).trans ?_
  exact lt_ident' v _ _ (T0_eq _ _) _ _

lemma lt_obj {n : ℕ} (σ : K _⦋n⦌) {a b a' b' : T.{u} n} (ha : a = a') (hb : b = b')
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋0⦌))
    (p' : (EnrichedCategory.Hom (V := SSet.{u}) a' b').obj (op ⦋0⦌)) {x y : Q K 0}
    (h : vtx K σ a = x ∧ vtx K σ b = y) (h' : vtx K σ a' = x ∧ vtx K σ b' = y) :
    lt (⟨⟨n, σ, a, b, p⟩, h⟩ : x ⟶ y) = lt (⟨⟨n, σ, a', b', p'⟩, h'⟩ : x ⟶ y) := by
  subst ha hb
  exact lt_pi0 σ a b p p' h h'

/-- A vertex of `T[n](a, b)` for `a ≤ b`. -/
def pathV {n : ℕ} (a b : T.{u} n) (h : a.as ≤ b.as) :
    (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋0⦌) :=
  (nerveEquiv (C := (a ⟶ b))).symm (SimplicialThickening.Path.mk (i := a.as) (j := b.as)
    ({a.as, b.as} : Set (ULift.{u} (Fin (n + 1)))) (Or.inl rfl) (Or.inr rfl)
      (fun k hk => by
        rcases hk with rfl | rfl
        · exact le_rfl
        · exact h)
      (fun k hk => by
        rcases hk with rfl | rfl
        · exact h
        · exact le_rfl))

/-- The objects of `T[2]`. -/
abbrev s3 (i : Fin 3) : T.{u} 2 := SimplicialThickening.mk (ULift.up i)

/-- **`2`-simplices give composites of edge classes.** -/
lemma ec_comp (τ : K _⦋2⦌) {x y z : Q K 0}
    (h0 : vtx K (K.map (SimplexCategory.δ 2).op τ) tt0 = x)
    (h1 : vtx K (K.map (SimplexCategory.δ 2).op τ) tt1 = y)
    (h2 : vtx K (K.map (SimplexCategory.δ 0).op τ) tt0 = y)
    (h3 : vtx K (K.map (SimplexCategory.δ 0).op τ) tt1 = z)
    (h4 : vtx K (K.map (SimplexCategory.δ 1).op τ) tt0 = x)
    (h5 : vtx K (K.map (SimplexCategory.δ 1).op τ) tt1 = z) :
    ec _ h0 h1 ≫ ec _ h2 h3 = ec _ h4 h5 := by
  have e20 : (tf (SimplexCategory.δ (2 : Fin 3))).obj tt0.{u} = s3 0 := rfl
  have e21 : (tf (SimplexCategory.δ (2 : Fin 3))).obj tt1.{u} = s3 1 := rfl
  have e00 : (tf (SimplexCategory.δ (0 : Fin 3))).obj tt0.{u} = s3 1 := rfl
  have e01 : (tf (SimplexCategory.δ (0 : Fin 3))).obj tt1.{u} = s3 2 := rfl
  have e10 : (tf (SimplexCategory.δ (1 : Fin 3))).obj tt0.{u} = s3 0 := rfl
  have e11 : (tf (SimplexCategory.δ (1 : Fin 3))).obj tt1.{u} = s3 2 := rfl
  have k0 : vtx K τ (s3 0) = x := (vtx_map _ τ tt0).symm.trans h0
  have k1 : vtx K τ (s3 1) = y := (vtx_map _ τ tt1).symm.trans h1
  have k2 : vtx K τ (s3 2) = z := (vtx_map (SimplexCategory.δ 0) τ tt1).symm.trans h3
  have r2 : ec _ h0 h1 = _ := lt_reidx (n := 1) (n' := 2) (SimplexCategory.δ 2) τ tt0 tt1 q01
    ⟨h0, h1⟩ ⟨(vtx_map _ τ tt0).symm.trans h0, (vtx_map _ τ tt1).symm.trans h1⟩
  have r0 : ec _ h2 h3 = _ := lt_reidx (n := 1) (n' := 2) (SimplexCategory.δ 0) τ tt0 tt1 q01
    ⟨h2, h3⟩ ⟨(vtx_map _ τ tt0).symm.trans h2, (vtx_map _ τ tt1).symm.trans h3⟩
  have r1 : ec _ h4 h5 = _ := lt_reidx (n := 1) (n' := 2) (SimplexCategory.δ 1) τ tt0 tt1 q01
    ⟨h4, h5⟩ ⟨(vtx_map _ τ tt0).symm.trans h4, (vtx_map _ τ tt1).symm.trans h5⟩
  rw [r2, r0, r1, lt_obj τ e20 e21 _ (pathV (s3 0) (s3 1) (by decide)) _ ⟨k0, k1⟩,
    lt_obj τ e00 e01 _ (pathV (s3 1) (s3 2) (by decide)) _ ⟨k1, k2⟩,
    lt_obj τ e10 e11 _ (pathV (s3 0) (s3 2) (by decide)) _ ⟨k0, k2⟩]
  exact lt_comp τ (s3 0) (s3 1) (s3 2) _ _ k0 k1 k2 _

end StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
