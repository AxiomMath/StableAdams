module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.PathLifting
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Components
public import StableAdams.Combinatorics.Quiver.ReducedWalkGroupoid
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hammocks of a free path category decompose over the reduced-walk cover

Let `G` be an arbitrary quiver (`V`), put
`W = Path(G)` with all arrows marked, and let `G̃_x = DegreewiseHammockComparison.SignedPath.Cover V x` be the explicit
rooted tree cover at `x` (reduced walks from `x`), with projection `π`.

* `coverMap P : H(Path G̃_x)(∅, P) ⟶ H(W,W)(x, π P)`: projection of hammocks, the normalized
  action (`RWord.map`) of the projection functor, a map of simplicial sets (it respects every
  row operator and the column normalization);
* `sigmaH x y`, `sigmaIsColimit`: the coproduct `∐_{u : x ⇝ y reduced} H(Path G̃_x)(∅, u)`,
  computed degreewise as a `Σ`-type (`u` ranges over the cover vertices with endpoint `y`, i.e.
  the reduced walks `x ⇝ y`);
* **`isIso_sigmaMap`**: projection gives an isomorphism of simplicial sets
  `∐_u H(Path G̃_x)(∅, u) ≅ H(W, W)(x, y)`; the lifting uses source-unique lifting
  for forward columns and target-unique lifting for backward ones (`SignedWordHammockColimit.CoverLift`); the case
  of no reduced walk has empty coproduct; empty hammocks at the root are retained;
* **`fromLoc_evRow_coverMap`**: under it, actual row evaluation (`ReducedFreeAlgebraMonad.HammockPi0.evRow`, in
  `W[W⁻¹](x, y)`, identified with the reduced-walk groupoid by `ReducedFreeAlgebraMonad.SignedPathRed.fromLoc`)
  of the image of a hammock indexed by `u` is `u` itself, at every row.
-/

open CategoryTheory Limits Quiver

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.SignedCover

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock.Column StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathCover StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathRed
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.CoverLift

variable {V : Type u} [Quiver.{v} V] (x : V)

/-- The projection of the cover. -/
abbrev π : Cover V x ⥤q V := Cover.proj x

lemma hS : ∀ P, Function.Bijective ((π x).pathStar P) := fun P => lift_start P

lemma hC : ∀ Q, Function.Bijective (pathCostar (π x) Q) := fun Q => lift_end Q

/-- The marked path category of the cover. -/
abbrev WU : MorphismProperty (Paths (Cover V x)) := ⊤

/-- The marked path category of `G`. -/
abbrev WV : MorphismProperty (Paths V) := ⊤

/-! ### The projection of hammocks -/

/-- **Projection of hammocks** `H(Path G̃_x)(∅, P) ⟶ H(W, W)(x, π P)`. -/
noncomputable def coverMap (P : Cover V x) :
    hom (WU x) (Cover.root x : Paths (Cover V x)) P ⟶ hom (WV (V := V)) x P.endpt where
  app n := TypeCat.ofHom fun w => RWord.map (projF (π x)) (hF (π x)) w
  naturality n m f := by
    ext w
    exact (RWord.map_restrict (projF (π x)) (hF (π x)) f.unop w).symm

lemma coverMap_app_val {P : Cover V x} {n : SimplexCategoryᵒᵖ}
    (w : (hom (WU x) (Cover.root x : Paths (Cover V x)) P).obj n) :
    ((coverMap x P).app n w).1 = wordMap (projF (π x)) (hF (π x)) w.1 :=
  norm_of_isReduced (by
    have key : ∀ {a b a' b' : VChain (WV (V := V)) n.unop.len} (ha : a = a') (hb : b = b')
        (p : Path a b), RelativeCategoryHammocks.Hammock.IsReduced p → RelativeCategoryHammocks.Hammock.IsReduced (p.cast ha hb) := by
      intro a b a' b' ha hb p hp; subst ha hb; exact hp
    exact key _ _ _ ((isReduced_mapPath_iff (hS x) (hC x) w.1).2 w.2))

/-- The cover vertices over `y`: the reduced walks `x ⇝ y`. -/
abbrev Fib (y : V) : Type (max u v) := {P : Cover V x // P.endpt = y}

/-- The projection map, landing in `H(W,W)(x, y)` for `P` over `y`. -/
noncomputable def coverMapY {y : V} (P : Fib x y) :
    hom (WU x) (Cover.root x : Paths (Cover V x)) P.1 ⟶ hom (WV (V := V)) x y :=
  coverMap x P.1 ≫ eqToHom (congrArg (hom (WV (V := V)) (x : Paths V)) P.2)

/-! ### The coproduct -/

/-- **The coproduct** `∐_u H(Path G̃_x)(∅, u)` over the reduced walks `u : x ⇝ y`, degreewise a
`Σ`-type. -/
noncomputable def sigmaH (y : V) : SSet.{max u v} where
  obj n := Σ P : Fib x y, (hom (WU x) (Cover.root x : Paths (Cover V x)) P.1).obj n
  map {n m} f := TypeCat.ofHom fun w =>
    ⟨w.1, RWord.restrict (p := m.unop.len) (q := n.unop.len) f.unop w.2⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun ⟨P, w⟩ =>
    Sigma.ext rfl (heq_of_eq (RWord.restrict_id (q := n.unop.len) w))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun ⟨P, w⟩ =>
    Sigma.ext rfl (heq_of_eq (RWord.restrict_comp (W := WU x) g.unop f.unop w))

/-- The coproduct inclusions. -/
noncomputable def sigmaι {y : V} (P : Fib x y) :
    hom (WU x) (Cover.root x : Paths (Cover V x)) P.1 ⟶ sigmaH x y where
  app n := TypeCat.ofHom fun w => ⟨P, w⟩
  naturality _ _ _ := rfl

/-- `sigmaH` is the coproduct. -/
noncomputable def sigmaIsColimit (y : V) :
    IsColimit (Cofan.mk (sigmaH x y) (fun P : Fib x y => sigmaι x P)) where
  desc s :=
    { app n := TypeCat.ofHom fun w => (s.ι.app ⟨w.1⟩).app n w.2
      naturality n m f := by
        ext ⟨P, w⟩
        exact congrArg (fun g => g w) (congrArg ConcreteCategory.hom
          ((s.ι.app ⟨P⟩).naturality f)) }
  fac s j := by
    obtain ⟨P⟩ := j
    rfl
  uniq s m hm := by
    ext n ⟨P, w⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm ⟨P⟩) n) w

/-- The projection on the coproduct. -/
noncomputable def sigmaMap (y : V) : sigmaH x y ⟶ hom (WV (V := V)) x y :=
  (sigmaIsColimit x y).desc (Cofan.mk _ fun P => coverMapY x P)

lemma sigmaMap_app {y : V} {n : SimplexCategoryᵒᵖ} (P : Fib x y)
    (w : (hom (WU x) (Cover.root x : Paths (Cover V x)) P.1).obj n) :
    (sigmaMap x y).app n ⟨P, w⟩ = (coverMapY x P).app n w := rfl

lemma coverMapY_app_of_eq {P : Cover V x} {n : SimplexCategoryᵒᵖ}
    (w : (hom (WU x) (Cover.root x : Paths (Cover V x)) P).obj n) :
    (coverMapY x (⟨P, rfl⟩ : Fib x P.endpt)).app n w = (coverMap x P).app n w := by
  simp [coverMapY]

/-! ### Bijectivity -/

lemma mapPath_heq {P : Cover V x} {n : ℕ}
    (w : RWord (WU x) n (Cover.root x : Paths (Cover V x)) P) :
    HEq (RWord.map (projF (π x)) (hF (π x)) w).1
      ((mapQ (projF (π x)) (hF (π x))).mapPath w.1) := by
  rw [show (RWord.map (projF (π x)) (hF (π x)) w).1 = wordMap (projF (π x)) (hF (π x)) w.1 from
    coverMap_app_val x (n := Opposite.op (SimplexCategory.mk n)) w]
  exact Quiver.Path.cast_heq _ _ _

lemma coverMapY_heq {y : V} {n : SimplexCategoryᵒᵖ} (P : Fib x y)
    (w : (hom (WU x) (Cover.root x : Paths (Cover V x)) P.1).obj n) :
    HEq ((coverMapY x P).app n w) ((coverMap x P.1).app n w) := by
  obtain ⟨P, rfl⟩ := P
  exact heq_of_eq (coverMapY_app_of_eq x w)

lemma val_heq {n : SimplexCategoryᵒᵖ} {a b : Paths V} (h : a = b)
    (w₁ : (hom (WV (V := V)) x a).obj n) (w₂ : (hom (WV (V := V)) x b).obj n) (hw : HEq w₁ w₂) :
    HEq w₁.1 w₂.1 := by
  subst h; rw [eq_of_heq hw]

theorem sigmaMap_injective (y : V) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((sigmaMap x y).app n) := by
  rintro ⟨⟨P, hP⟩, w⟩ ⟨⟨P', hP'⟩, w'⟩ h
  change (coverMapY x ⟨P, hP⟩).app n w = (coverMapY x ⟨P', hP'⟩).app n w' at h
  have hPP' : P.endpt = P'.endpt := hP.trans hP'.symm
  have hc : chainMap (projF (π x)) (hF (π x))
        (VChain.const (W := WU x) n.unop.len (P : Paths (Cover V x))) =
      chainMap (projF (π x)) (hF (π x))
        (VChain.const (W := WU x) n.unop.len (P' : Paths (Cover V x))) :=
    (chainMap_const (projF (π x)) (hF (π x)) (P : Paths (Cover V x))).trans
      ((congrArg (fun z : Paths V => VChain.const (W := WV (V := V)) n.unop.len z) hPP').trans
        (chainMap_const (projF (π x)) (hF (π x)) (P' : Paths (Cover V x))).symm)
  have hh : HEq (RWord.map (projF (π x)) (hF (π x)) w).1
      (RWord.map (projF (π x)) (hF (π x)) w').1 :=
    val_heq x hPP' _ _ (((coverMapY_heq x ⟨P, hP⟩ w).symm.trans (heq_of_eq h)).trans
      (coverMapY_heq x ⟨P', hP'⟩ w'))
  have key := (mapQ (projF (π x)) (hF (π x))).pathStar_injective
    (fun c => star_injective (hS x) (hC x) c)
    (VChain.const (W := WU x) n.unop.len (Cover.root x : Paths (Cover V x)))
    (a₁ := ⟨_, w.1⟩) (a₂ := ⟨_, w'.1⟩)
    (Sigma.ext hc (((mapPath_heq x w).symm.trans hh).trans (mapPath_heq x w')))
  rw [Sigma.mk.inj_iff] at key
  obtain ⟨h1, h2⟩ := key
  have hPP : P = P' := VChain.const_injective (W := WU x) _ h1
  subst hPP
  have : w = w' := Subtype.ext (eq_of_heq h2)
  subst this
  rfl

theorem sigmaMap_surjective (y : V) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((sigmaMap x y).app n) := by
  intro w
  have hroot := chainMap_const (q := n.unop.len) (projF (π x)) (hF (π x))
    (Cover.root x : Paths (Cover V x))
  obtain ⟨⟨dt, wt⟩, hw⟩ := (mapQ (projF (π x)) (hF (π x))).pathStar_surjective
    (fun c => star_surjective (hS x) (hC x) c)
    (VChain.const (W := WU x) n.unop.len (Cover.root x : Paths (Cover V x)))
    ⟨_, w.1.cast hroot.symm rfl⟩
  rw [Prefunctor.pathStar, Sigma.mk.inj_iff] at hw
  obtain ⟨hd, hwt⟩ := hw
  have hdt := eq_const_of_chainMap_eq_const (hS x) dt hd
  have hPy : (dt.F.obj 0 : Cover V x).endpt = y := congrArg (fun c => c.F.obj 0) hd
  have key2 : ∀ {a a' b b' : VChain (WV (V := V)) n.unop.len} (ha : a = a') (hb : b = b')
      (p : Path a b) (p' : Path a' b'), HEq p p' → RelativeCategoryHammocks.Hammock.IsReduced p' →
        RelativeCategoryHammocks.Hammock.IsReduced p := by
    intro a b a' b' ha hb p p' hpp hp; subst ha hb; rw [eq_of_heq hpp]; exact hp
  have key : ∀ {a b b' : VChain (WU x) n.unop.len} (hb : b = b') (p : Path a b),
      RelativeCategoryHammocks.Hammock.IsReduced p → RelativeCategoryHammocks.Hammock.IsReduced (p.cast rfl hb) := by
    intro a b b' hb p hp; subst hb; exact hp
  have hred : RelativeCategoryHammocks.Hammock.IsReduced (wt.cast rfl hdt) :=
    key _ _ ((isReduced_mapPath_iff (hS x) (hC x) wt).1
      (key2 hroot hd _ _ (hwt.trans (Quiver.Path.cast_heq _ _ _)) w.2))
  refine ⟨⟨⟨dt.F.obj 0, hPy⟩, ⟨wt.cast rfl hdt, hred⟩⟩, ?_⟩
  change (coverMapY x ⟨dt.F.obj 0, hPy⟩).app n ⟨wt.cast rfl hdt, hred⟩ = w
  have hmp : ∀ {b b' : VChain (WU x) n.unop.len} (hb : b = b') (p : Path (VChain.const
      (W := WU x) n.unop.len (Cover.root x : Paths (Cover V x))) b),
      HEq ((mapQ (projF (π x)) (hF (π x))).mapPath (p.cast rfl hb))
        ((mapQ (projF (π x)) (hF (π x))).mapPath p) := by
    intro b b' hb p; subst hb; rfl
  apply Subtype.ext
  apply eq_of_heq
  refine (val_heq x hPy.symm _ _ (coverMapY_heq x ⟨dt.F.obj 0, hPy⟩ ⟨wt.cast rfl hdt, hred⟩)).trans ?_
  refine (mapPath_heq x _).trans ?_
  exact (hmp hdt wt).trans (hwt.trans (Quiver.Path.cast_heq _ _ _))

/-- **The projection is an isomorphism of simplicial sets**
`∐_{u : x ⇝ y reduced} H(Path G̃_x)(∅, u) ≅ H(W, W)(x, y)`. -/
theorem isIso_sigmaMap (y : V) : IsIso (sigmaMap x y) := by
  have : ∀ n, IsIso ((sigmaMap x y).app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨sigmaMap_injective x y n, sigmaMap_surjective x y n⟩
  exact NatIso.isIso_of_isIso_app _

/-! ### Row evaluation is the projection to the reduced-walk index -/

/-- The reduced walk of a cover vertex, as an arrow of the reduced-walk groupoid. -/
def ω (P : Cover V x) : toR x ⟶ toR P.endpt :=
  Subtype.mk (p := fun p : DegreewiseHammockComparison.SignedPath.Walk V x P.endpt => DegreewiseHammockComparison.SignedPath.Reduced p)
    P.1.2 P.2

lemma ω_edge {Q R : Cover V x} (f : Q ⟶ R) :
    ω x R = ω x Q ≫ (ReducedFreeAlgebraMonad.SignedPathRed.Q V).map (((π x).map f).toPath) := by
  obtain ⟨z, e, he⟩ : Cover.Edge Q R := f
  subst he
  apply RedGpd.hom_ext
  rfl

lemma ω_path {P : Cover V x} : ∀ {R : Cover V x} (p : Path P R),
    ω x R = ω x P ≫ (ReducedFreeAlgebraMonad.SignedPathRed.Q V).map ((π x).mapPath p)
  | _, Path.nil => (Category.comp_id _).symm
  | _, Path.cons p f =>
    (ω_edge x f).trans ((congrArg (· ≫ (ReducedFreeAlgebraMonad.SignedPathRed.Q V).map ((π x).map f).toPath)
      (ω_path p)).trans ((Category.assoc _ _ _).trans
        (congrArg (ω x P ≫ ·) ((ReducedFreeAlgebraMonad.SignedPathRed.Q V).map_comp _ _).symm)))

lemma fromLoc_Q_map {a b : Paths V} (p : a ⟶ b) :
    (fromLoc (V := V)).map ((⊤ : MorphismProperty (Paths V)).Q.map p) = (ReducedFreeAlgebraMonad.SignedPathRed.Q V).map p := by
  have := Functor.congr_hom (Q_fromLoc (V := V)) p
  exact this.trans (by erw [Category.id_comp, Category.comp_id])

lemma ω_evCol {n : ℕ} (i : Fin (n + 1)) {dt dt' : VChain (WU x) n} (et : Column dt dt') :
    ω x (dt.F.obj i) ≫ (fromLoc (V := V)).map (evCol i (colMap (projF (π x)) (hF (π x)) et)) =
      ω x (dt'.F.obj i) := by
  cases et with
  | fwd αt =>
    exact (congrArg (ω x _ ≫ ·) (fromLoc_Q_map ((π x).mapPath (αt.app i)))).trans
      (ω_path x (αt.app i)).symm
  | bwd βt hβt =>
    have hω := (ω_path x (βt.app i)).trans
      (congrArg (ω x _ ≫ ·) (fromLoc_Q_map ((π x).mapPath (βt.app i))).symm)
    refine (congrArg (· ≫ _) hω).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (ω x _ ≫ ·) ((fromLoc (V := V)).map_comp _ _).symm).trans ?_
    refine (congrArg (fun g : (⊤ : MorphismProperty (Paths V)).Q.obj ((π x).obj (dt'.F.obj i)) ⟶
        (⊤ : MorphismProperty (Paths V)).Q.obj ((π x).obj (dt'.F.obj i)) =>
          ω x (dt'.F.obj i) ≫ (fromLoc (V := V)).map g) (IsIso.hom_inv_id _)).trans ?_
    exact (congrArg (ω x _ ≫ ·) ((fromLoc (V := V)).map_id _)).trans (Category.comp_id _)

lemma ω_evRow {n : ℕ} (i : Fin (n + 1)) {ct : VChain (WU x) n} :
    ∀ {dt : VChain (WU x) n} (wt : Path ct dt),
      ω x (ct.F.obj i) ≫ (fromLoc (V := V)).map
        (evRow i ((mapQ (projF (π x)) (hF (π x))).mapPath wt)) = ω x (dt.F.obj i)
  | _, Path.nil => (congrArg (fun g => ω x (ct.F.obj i) ≫ g)
      ((fromLoc (V := V)).map_id _)).trans (Category.comp_id _)
  | _, Path.cons wt et => by
    have e1 : evRow i ((mapQ (projF (π x)) (hF (π x))).mapPath (wt.cons et)) =
        evRow i ((mapQ (projF (π x)) (hF (π x))).mapPath wt) ≫
          evCol i (colMap (projF (π x)) (hF (π x)) et) := rfl
    refine (congrArg (ω x (ct.F.obj i) ≫ ·) ((congrArg (fromLoc (V := V)).map e1).trans
      ((fromLoc (V := V)).map_comp _ _))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (ω_evRow i wt)).trans ?_
    exact ω_evCol x i et

/-- **Row evaluation is the projection to the reduced-walk index.** For every hammock `w` of the
summand indexed by the reduced walk `P : x ⇝ π P` and every row `i`, the actual row evaluation of
its projection in `W[W⁻¹](x, π P)`, read in the reduced-walk groupoid, is `P`. -/
theorem fromLoc_evRow_coverMap {P : Cover V x} {n : SimplexCategoryᵒᵖ}
    (w : (hom (WU x) (Cover.root x : Paths (Cover V x)) P).obj n) (i : Fin (n.unop.len + 1)) :
    (fromLoc (V := V)).map (evRow i ((coverMap x P).app n w).1) = ω x P := by
  have key : ∀ {a b a' b' : VChain (WV (V := V)) n.unop.len} (ha : a = a') (hb : b = b')
      (p : Path a b), HEq (evRow i (p.cast ha hb)) (evRow i p) := by
    intro a b a' b' ha hb p; subst ha hb; rfl
  have h1 := ω_evRow x i w.1
  have h2 : evRow i ((coverMap x P).app n w).1 =
      evRow i ((mapQ (projF (π x)) (hF (π x))).mapPath w.1) :=
    (congrArg (fun p => evRow i p) (coverMap_app_val x w)).trans (eq_of_heq (key _ _ _))
  exact (congrArg (fromLoc (V := V)).map h2).trans ((Category.id_comp _).symm.trans h1)

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.SignedCover
