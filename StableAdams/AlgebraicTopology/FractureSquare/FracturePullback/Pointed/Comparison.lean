module

public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyGroupInvariance
public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
public import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Zigzag
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed comparison of `𝒫_p` with the fixed-localization fracture pullback

For a pointed Kan complex `(K, x)` (with `C_p K` Kan), write `κ : |K| → |C_p K|` for the realized
actual unit. There are four cospans with `C = |C_p K|` in the third position:

* `N`: `|ℚ_∞ K| → |ℚ_∞ C_p K| ← |C_p K|` (the unpointed `𝒫_p K`);
* `M`: `|ℚ_∞ Sing L_ℚ|K|| → |ℚ_∞ Sing L_ℚ|C_p K|| ← |C_p K|`;
* `M'`: `|Sing L_ℚ|K|| → |Sing L_ℚ|C_p K|| ← |C_p K|`;
* `O`: `L_ℚ|K| → L_ℚ|C_p K| ← |C_p K|` (the fixed-localization fracture pullback);

and cospan maps `N → M ← M' → O` (`ℚ_∞` of the rationalizing map, the rational unit, the
realization counit), giving maps of homotopy pullbacks `cmpNM`, `cmpMM`, `cmpMO`.
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.ArithmeticFracture
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

/-! ### Naturality of the rationalizing map -/

section RatLocNat

variable {K K' : SSet.{u}} [KanComplex K] [KanComplex K'] (f : K ⟶ K') (x : K _⦋0⦌)

/-- The realization of a pointed simplicial map, as a pointed map. -/
def realPtHom : PtHom (XZ K x) (XZ K' (f.app _ x)) :=
  ⟨(SSet.toTop.map f).hom, realMap_base f rfl⟩

/-- **Naturality of `ratLoc`**: `ratLoc ≫ Sing(L_ℚ|f|) = f ≫ ratLoc`. -/
theorem ratLoc_natural :
    ratLoc K x ≫ TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (realPtHom f x))) =
      f ≫ ratLoc K' (f.app _ x) := by
  unfold ratLoc
  rw [← sSetTopAdj.homEquiv_naturality_right, ← sSetTopAdj.homEquiv_naturality_left]
  congr 1

end RatLocNat

/-! ### The four cospans and the three cospan maps -/

section Cospans

variable (p : ℕ) [hp : Fact p.Prime] (K : SSet.{u}) [KanComplex K]
  [KanComplex (completion p K)] (x : K _⦋0⦌)

/-- The unit vertex of `C_p K`. -/
abbrev xCp : (completion p K) _⦋0⦌ := (completionUnit p K).app _ x

/-- The realized actual unit as a pointed map `|K| → |C_p K|`. -/
abbrev κK : PtHom (XZ K x) (XZ (completion p K) (xCp p K x)) :=
  realPtHom (completionUnit p K) x

/-- `Sing (L_ℚ κ)`. -/
abbrev sLκ : TopCat.toSSet.obj (LQZ K x) ⟶ TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x)) :=
  TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (κK p K x)))

/-- `M'`: `r`. -/
def rM' : C(SSet.toTop.obj (TopCat.toSSet.obj (LQZ K x)),
    SSet.toTop.obj (TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x)))) :=
  (SSet.toTop.map (sLκ p K x)).hom

/-- `M'`: `l`. -/
def lM' : C(SSet.toTop.obj (completion p K),
    SSet.toTop.obj (TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x)))) :=
  (SSet.toTop.map (ratLoc (completion p K) (xCp p K x))).hom

/-- `M`: `r`. -/
def rM : C(SSet.toTop.obj (ratCompletionFunctor.obj (TopCat.toSSet.obj (LQZ K x))),
    SSet.toTop.obj (ratCompletionFunctor.obj
      (TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x))))) :=
  (SSet.toTop.map (ratCompletionFunctor.map (sLκ p K x))).hom

/-- `M`: `l`. -/
def lM : C(SSet.toTop.obj (completion p K), SSet.toTop.obj (ratCompletionFunctor.obj
      (TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x))))) :=
  (SSet.toTop.map (ratLoc (completion p K) (xCp p K x) ≫
    ratCompletionUnit _)).hom

/-! The map `N → M`. -/

/-- `|ℚ_∞ ratLoc|` on `K`. -/
def cpA1 : C(SSet.toTop.obj (ratCompletionFunctor.obj K),
    SSet.toTop.obj (ratCompletionFunctor.obj (TopCat.toSSet.obj (LQZ K x)))) :=
  (SSet.toTop.map (ratCompletionFunctor.map (ratLoc K x))).hom

/-- `|ℚ_∞ ratLoc|` on `C_p K`. -/
def cpB1 : C(SSet.toTop.obj (ratCompletionFunctor.obj (completion p K)),
    SSet.toTop.obj (ratCompletionFunctor.obj
      (TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x))))) :=
  (SSet.toTop.map (ratCompletionFunctor.map (ratLoc (completion p K) (xCp p K x)))).hom

theorem sq1a : (rM p K x).comp (cpA1 K x) = (cpB1 p K x).comp (rU p K) := by
  have e := ratLoc_natural (completionUnit p K) x
  exact (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    ((ratCompletionFunctor.map_comp _ _).symm.trans ((congrArg ratCompletionFunctor.map
      e).trans (ratCompletionFunctor.map_comp _ _)))).trans (toTop_map_comp_hom _ _))

theorem sq1b : (lM p K x).comp (ContinuousMap.id _) = (cpB1 p K x).comp (lU p K) := by
  rw [ContinuousMap.comp_id]
  exact (congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    (ratCompletionUnit_naturality (ratLoc (completion p K) (xCp p K x)))).trans
    (toTop_map_comp_hom _ _)

/-- **`𝒫_p K → P_M`.** -/
def cmpNM : C(hoPullback (rU p K) (lU p K), hoPullback (rM p K x) (lM p K x)) :=
  hoPbMap (cpA1 K x) (cpB1 p K x) (ContinuousMap.id _) (sq1a p K x) (sq1b p K x)

/-! The map `M' → M`. -/

/-- The rational unit of `Sing L_ℚ|K|`. -/
def cpA2 : C(SSet.toTop.obj (TopCat.toSSet.obj (LQZ K x)),
    SSet.toTop.obj (ratCompletionFunctor.obj (TopCat.toSSet.obj (LQZ K x)))) :=
  (SSet.toTop.map (ratCompletionUnit (TopCat.toSSet.obj (LQZ K x)))).hom

/-- The rational unit of `Sing L_ℚ|C_p K|`. -/
def cpB2 : C(SSet.toTop.obj (TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x))),
    SSet.toTop.obj (ratCompletionFunctor.obj
      (TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x))))) :=
  (SSet.toTop.map (ratCompletionUnit _)).hom

theorem sq2a : (rM p K x).comp (cpA2 K x) = (cpB2 p K x).comp (rM' p K x) :=
  (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    (ratCompletionUnit_naturality (sLκ p K x))).symm.trans (toTop_map_comp_hom _ _))

theorem sq2b : (lM p K x).comp (ContinuousMap.id _) = (cpB2 p K x).comp (lM' p K x) := by
  rw [ContinuousMap.comp_id]
  exact toTop_map_comp_hom _ _

/-- **`P_{M'} → P_M`.** -/
def cmpMM : C(hoPullback (rM' p K x) (lM' p K x), hoPullback (rM p K x) (lM p K x)) :=
  hoPbMap (cpA2 K x) (cpB2 p K x) (ContinuousMap.id _) (sq2a p K x) (sq2b p K x)

/-! The map `M' → O`. -/

/-- The counit of `L_ℚ|K|`. -/
def cpA3 : C(SSet.toTop.obj (TopCat.toSSet.obj (LQZ K x)), LS.{u} SQ (XZ K x)) :=
  (sSetTopAdj.counit.app (LQZ K x)).hom

/-- The counit of `L_ℚ|C_p K|`. -/
def cpB3 : C(SSet.toTop.obj (TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x))),
    LS.{u} SQ (XZ (completion p K) (xCp p K x))) :=
  (sSetTopAdj.counit.app (LQZ (completion p K) (xCp p K x))).hom

theorem sq3a : (rQ (κK p K x)).comp (cpA3 K x) = (cpB3 p K x).comp (rM' p K x) :=
  (congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality (TopCat.ofHom (lsMap.{u} SQ (κK p K x))))).symm

theorem sq3b : (lQ (XZ (completion p K) (xCp p K x))).comp (ContinuousMap.id _) =
    (cpB3 p K x).comp (lM' p K x) := by
  rw [ContinuousMap.comp_id]
  have := sSetTopAdj.homEquiv_counit (g := ratLoc (completion p K) (xCp p K x))
  unfold ratLoc at this
  simp only [Equiv.symm_apply_apply] at this
  exact congrArg TopCat.Hom.hom this

/-- **`P_{M'} → P_O`**, to the fixed-localization fracture pullback of `κ`. -/
def cmpMO : C(hoPullback (rM' p K x) (lM' p K x), FracPullback (κK p K x)) :=
  hoPbMap (cpA3 K x) (cpB3 p K x) (ContinuousMap.id _) (sq3a p K x) (sq3b p K x)

end Cospans

/-! ### Tools: weak homotopy equivalences and Mayer–Vietoris surjectivity -/

section Tools

lemma bij_sffc01_of_weakHE {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : IsWeakHomotopyEquivalence f) (m : ℕ) (q : X) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) f (rfl : f q = f q)) := by
  have h := hf.2 m q
  rw [homotopyGroupMap_eq_map] at h
  have e : (HomotopyGroup.map (N := Fin (m + 1)) f (rfl : f q = f q)) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) f rfl :=
    funext (SimplyConnectedRComparison.map_eq_sffc01 f rfl)
  rwa [e] at h

lemma bij_sffc01_of_weq {A B : SSet.{u}} {f : A ⟶ B} (hf : SSetW.IsWeakEquivalence f) (m : ℕ)
    (q : SSet.toTop.obj A) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) (SSet.toTop.map f).hom
      (rfl : (SSet.toTop.map f).hom q = (SSet.toTop.map f).hom q)) :=
  bij_sffc01_of_weakHE hf m q

lemma bij_sffc01_id {X : Type*} [TopologicalSpace X] (m : ℕ) (q : X) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) (ContinuousMap.id X)
      (rfl : ContinuousMap.id X q = ContinuousMap.id X q)) := by
  have : (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) (ContinuousMap.id X)
      (rfl : ContinuousMap.id X q = ContinuousMap.id X q)) = id :=
    funext StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply
  rw [this]
  exact Function.bijective_id

lemma bij_sffc01_rfl {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y))
    {a : X} {b : Y} (h : g a = b) (hb : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) g h)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) g (rfl : g a = g a)) := by
  subst h
  exact hb

variable {Y B C Y' B' C' : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']

/-- **Mayer–Vietoris surjectivity** of a cospan at `(y₀, c₀)` in degree `m + 2`. -/
def MVSurj (r : C(Y, B)) (l : C(C, B)) (y₀ : Y) (c₀ : C) (h₀ : r y₀ = l c₀) (m : ℕ) : Prop :=
  ∀ w : HomotopyGroup (Fin (m + 2)) B (l c₀),
    ∃ (y : HomotopyGroup (Fin (m + 2)) Y y₀) (c : HomotopyGroup (Fin (m + 2)) C c₀),
      w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r h₀ y * StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l rfl c

lemma MVSurj.congr_y {r : C(Y, B)} {l : C(C, B)} {y₀ y₀' : Y} {c₀ : C} {h₀ : r y₀ = l c₀}
    (h₀' : r y₀' = l c₀) (e : y₀ = y₀') {m : ℕ} (H : MVSurj r l y₀ c₀ h₀ m) :
    MVSurj r l y₀' c₀ h₀' m := by
  subst e
  exact H

/-- Surjectivity transported to the source of a cospan map with `a, c` onto and `b` injective. -/
lemma MVSurj.of_target {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}
    (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r)
    (h2 : l'.comp c = b.comp l) {y₀ : Y} {c₀ : C} (h₀ : r y₀ = l c₀) {m : ℕ}
    (ha : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 2)) a (rfl : a y₀ = a y₀)))
    (hc : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 2)) c (rfl : c c₀ = c c₀)))
    (hb : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 2)) b
      ((DFunLike.congr_fun h2 c₀).symm : b (l c₀) = l' (c c₀))))
    (H : MVSurj r' l' (a y₀) (c c₀) (hoBase' a b c h1 h2 h₀) m) : MVSurj r l y₀ c₀ h₀ m := by
  intro w
  obtain ⟨y', c', hw⟩ := H (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map b (DFunLike.congr_fun h2 c₀).symm w)
  obtain ⟨y, rfl⟩ := ha y'
  obtain ⟨cc, rfl⟩ := hc c'
  refine ⟨y, cc, hb ?_⟩
  have hbr : (b.comp r) y₀ = l' (c c₀) := by
    show b (r y₀) = l' (c c₀)
    rw [h₀]
    exact (DFunLike.congr_fun h2 c₀).symm
  rw [hw]
  change _ = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom b (DFunLike.congr_fun h2 c₀).symm
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r h₀ y * StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l rfl cc)
  rw [map_mul]
  congr 1
  · exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr h1 _ hbr y).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).symm)
  · exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr h2 rfl _ cc).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).symm)

/-- Surjectivity transported to the target of a cospan map with `b` onto. -/
lemma MVSurj.of_source {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}
    (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r)
    (h2 : l'.comp c = b.comp l) {y₀ : Y} {c₀ : C} (h₀ : r y₀ = l c₀) {m : ℕ}
    (hb : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 2)) b
      ((DFunLike.congr_fun h2 c₀).symm : b (l c₀) = l' (c c₀))))
    (H : MVSurj r l y₀ c₀ h₀ m) : MVSurj r' l' (a y₀) (c c₀) (hoBase' a b c h1 h2 h₀) m := by
  intro w
  obtain ⟨w₀, rfl⟩ := hb w
  obtain ⟨y, cc, rfl⟩ := H w₀
  refine ⟨StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a rfl y, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl cc, ?_⟩
  have hbr : (b.comp r) y₀ = l' (c c₀) := by
    show b (r y₀) = l' (c c₀)
    rw [h₀]
    exact (DFunLike.congr_fun h2 c₀).symm
  change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom b (DFunLike.congr_fun h2 c₀).symm
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r h₀ y * StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l rfl cc) = _
  rw [map_mul]
  congr 1
  · exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr h1.symm hbr _ y).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).symm)
  · exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr h2.symm _ rfl cc).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).symm)

end Tools

/-! ### The comparisons are weak equivalences -/

section Weq

variable (p : ℕ) [hp : Fact p.Prime] (K : SSet.{u}) [KanComplex K]
  [KanComplex (completion p K)] (x : K _⦋0⦌)
  (h0 : Subsingleton K.π₀) (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (hfg : ∀ i, FGπ K x i)

/-- The `M'`-square `r ∘ |ratLoc| = l ∘ κ`. -/
theorem sqM' : (rM' p K x).comp (SSet.toTop.map (ratLoc K x)).hom =
    (lM' p K x).comp (κU p K) :=
  (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    (ratLoc_natural (completionUnit p K) x)).trans (toTop_map_comp_hom _ _))

/-- The counit of `L_ℚ|K|` at the realized `ratLoc` point is the localization unit. -/
lemma cpA3_ratLoc (q : SSet.toTop.obj K) :
    cpA3 K x ((SSet.toTop.map (ratLoc K x)).hom q) = eta.{u} SQ (XZ K x) q := by
  have := sSetTopAdj.homEquiv_counit (g := ratLoc K x)
  unfold ratLoc at this
  simp only [Equiv.symm_apply_apply] at this
  exact (ConcreteCategory.congr_hom this q).symm

include h0 h1 in
lemma simplyConnected_Cp : SimplyConnectedSpace (XZ (completion p K) (xCp p K x)).carrier := by
  let _ : KanComplex ((Cp.{u} p).obj K) := inferInstanceAs (KanComplex (completion p K))
  have hc := completion_conn p K x 1 h0 fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact h1 y
  exact simplyConnectedSpace_realization (xCp p K x) hc.1 (hc.2 0 (by omega) _)

include h0 h1 hfg in
/-- **The realized actual unit of `(K, x)` is a `p`-completion map.** -/
theorem isPCompletionMap_κK : IsPCompletionMap p (κK p K x) := by
  intro k
  let _ : KanComplex ((Cp.{u} p).obj K) := inferInstanceAs (KanComplex (completion p K))
  obtain ⟨v, hv⟩ := realTensor (R := ℤ_[p]) (completionUnit p K) x k
    (pcAt_simplyConnected p K x h0 h1 hfg k)
  have hb := realMap_base (completionUnit p K) (x := x) rfl
  refine ⟨v.trans (MulEquiv.toAdditive (hgTr hb)), fun a => ?_⟩
  change Additive.ofMul (hgTr hb (Additive.toMul (v (a ⊗ₜ 1)))) = _
  rw [hv]
  change Additive.ofMul (hgTr hb (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map _ rfl (Additive.toMul a))) = _
  rw [hgTr_map]
  apply Additive.toMul.injective
  exact (toMul_piMap (κK p K x) k a).symm

/-! Mayer–Vietoris surjectivity of the four cospans. -/

include h0 h1 hfg in
lemma mvSurj_N (m : ℕ) :
    MVSurj (rU p K) (lU p K) (aU K (realPt K x)) (κU p K (realPt K x))
      (DFunLike.congr_fun (sqU p K) (realPt K x)) m :=
  fun w => mvHo_surj p _ _ _ _ _ _ (mvHyp_PU p K x h0 h1 hfg m) w

include h0 h1 hfg in
lemma mvSurj_O (m : ℕ) :
    MVSurj (rQ (κK p K x)) (lQ (XZ (completion p K) (xCp p K x)))
      (cpA3 K x ((SSet.toTop.map (ratLoc K x)).hom (realPt K x))) (κU p K (realPt K x))
      (hoBase' (cpA3 K x) (cpB3 p K x) (ContinuousMap.id _) (sq3a p K x) (sq3b p K x)
        (DFunLike.congr_fun (sqM' p K x) (realPt K x))) m := by
  have := simplyConnected_XZ K x h0 h1
  have := simplyConnected_Cp p K x h0 h1
  have H := fun w => surjective_fracture p (isClosedHEP_real K _) (hasPointedCWType_real K _)
    (isClosedHEP_real (completion p K) _) (hasPointedCWType_real (completion p K) _) (κK p K x)
    (isPCompletionMap_κK p K x h0 h1 hfg) m w
  exact MVSurj.congr_y _ (cpA3_ratLoc K x (realPt K x)).symm H

include h0 h1 hfg in
lemma mvSurj_M' (m : ℕ) :
    MVSurj (rM' p K x) (lM' p K x) ((SSet.toTop.map (ratLoc K x)).hom (realPt K x))
      (κU p K (realPt K x)) (DFunLike.congr_fun (sqM' p K x) (realPt K x)) m := by
  refine MVSurj.of_target (cpA3 K x) (cpB3 p K x) (ContinuousMap.id _) (sq3a p K x) (sq3b p K x) _
    (bij_sffc01_of_weakHE (KanQuillen.isWeakHomotopyEquivalence_counit _) (m + 1) _).2
    (bij_sffc01_id (m + 1) _).2 ?_ (mvSurj_O p K x h0 h1 hfg m)
  exact (bijective_sffc01_transport _ _ _
    (bij_sffc01_of_weakHE (KanQuillen.isWeakHomotopyEquivalence_counit _) (m + 1) _)).1

include h0 h1 hfg in
lemma mvSurj_M (m : ℕ) :
    MVSurj (rM p K x) (lM p K x) (cpA1 K x (aU K (realPt K x)))
      (ContinuousMap.id _ (κU p K (realPt K x)))
      (hoBase' (cpA1 K x) (cpB1 p K x) (ContinuousMap.id _) (sq1a p K x) (sq1b p K x)
        (DFunLike.congr_fun (sqU p K) (realPt K x))) m := by
  let _ : KanComplex ((Cp.{u} p).obj K) := inferInstanceAs (KanComplex (completion p K))
  have hc := completion_conn p K x 1 h0 fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact h1 y
  refine MVSurj.of_source (cpA1 K x) (cpB1 p K x) (ContinuousMap.id _) (sq1a p K x) (sq1b p K x) _ ?_
    (mvSurj_N p K x h0 h1 hfg m)
  exact (bijective_sffc01_transport _ _ _ (bij_sffc01_of_weq
    (weq_ratCompletion_ratLoc (completion p K) (xCp p K x) hc.1 (hc.2 0 (by omega))) (m + 1) _)).2

/-! Simple connectivity of the intermediate homotopy pullbacks. -/

omit hp in
/-- `|Sing T|` of a simply connected space, and its rational completion, are simply connected. -/
lemma sc_sing_ratSing (T : PtSp.{u}) [SimplyConnectedSpace T.carrier] :
    SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of T.carrier))) ∧
      SimplyConnectedSpace (SSet.toTop.obj (ratCompletionFunctor.obj
        (TopCat.toSSet.obj (TopCat.of T.carrier)))) := by
  refine ⟨simplyConnected_XR T, ?_⟩
  let _ := kanComplex_ratCompletion (singX T) (sx₀ T)
  let _ : KanComplex (ratCompletionFunctor.obj (singX T)) := kanComplex_ratCompletion (singX T) (sx₀ T)
  obtain ⟨q0, q1, -⟩ := ratCompletion_simplyConnected_rational (singX T) (sx₀ T)
    (reducedHomology_vanish_of_simplyConnected (singX T) (sx₀ T) (sing_h0 T) (sing_h1 T))
  exact simplyConnectedSpace_realization ((ratCompletionUnit (singX T)).app _ (sx₀ T)) q0 (q1 _)

include h0 h1 in
lemma sc_LQ : SimplyConnectedSpace (LS.{u} SQ (XZ K x)) ∧
    SimplyConnectedSpace (LS.{u} SQ (XZ (completion p K) (xCp p K x))) := by
  have := simplyConnected_XZ K x h0 h1
  have := simplyConnected_Cp p K x h0 h1
  exact ⟨(NilpotentLocalization.localization_values SQ (XZ K x) (isClosedHEP_real K _)
      (hasPointedCWType_real K _)).1,
    (NilpotentLocalization.localization_values SQ _ (isClosedHEP_real (completion p K) _)
      (hasPointedCWType_real (completion p K) _)).1⟩

include h0 h1 hfg in
lemma simplyConnected_PM' : SimplyConnectedSpace (hoPullback (rM' p K x) (lM' p K x)) := by
  obtain ⟨s1, s2⟩ := sc_LQ p K x h0 h1
  have : SimplyConnectedSpace (lsPt.{u} SQ (XZ K x)).carrier := s1
  have : SimplyConnectedSpace (lsPt.{u} SQ (XZ (completion p K) (xCp p K x))).carrier := s2
  have : SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj (LQZ K x))) :=
    (sc_sing_ratSing (lsPt.{u} SQ (XZ K x))).1
  have : SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj
      (LQZ (completion p K) (xCp p K x)))) :=
    (sc_sing_ratSing (lsPt.{u} SQ (XZ (completion p K) (xCp p K x)))).1
  have := simplyConnected_Cp p K x h0 h1
  exact ho_simplyConnected _ _ _ (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y) (mvSurj_M' p K x h0 h1 hfg 0)

include h0 h1 hfg in
lemma simplyConnected_PM : SimplyConnectedSpace (hoPullback (rM p K x) (lM p K x)) := by
  obtain ⟨s1, s2⟩ := sc_LQ p K x h0 h1
  have : SimplyConnectedSpace (lsPt.{u} SQ (XZ K x)).carrier := s1
  have : SimplyConnectedSpace (lsPt.{u} SQ (XZ (completion p K) (xCp p K x))).carrier := s2
  have : SimplyConnectedSpace (SSet.toTop.obj (ratCompletionFunctor.obj
      (TopCat.toSSet.obj (LQZ K x)))) := (sc_sing_ratSing (lsPt.{u} SQ (XZ K x))).2
  have : SimplyConnectedSpace (SSet.toTop.obj (ratCompletionFunctor.obj (TopCat.toSSet.obj
      (LQZ (completion p K) (xCp p K x))))) :=
    (sc_sing_ratSing (lsPt.{u} SQ (XZ (completion p K) (xCp p K x)))).2
  have := simplyConnected_Cp p K x h0 h1
  exact ho_simplyConnected _ _ _ (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y) (mvSurj_M p K x h0 h1 hfg 0)

/-! The three weak equivalences. -/

include h0 h1 hfg in
/-- **`𝒫_p K → P_M` is a weak equivalence.** -/
theorem weq_cmpNM : IsCubicalWeakEquivalence (cmpNM p K x) := by
  let _ : KanComplex ((Cp.{u} p).obj K) := inferInstanceAs (KanComplex (completion p K))
  have hc := completion_conn p K x 1 h0 fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact h1 y
  have : SimplyConnectedSpace (hoPullback (rU p K) (lU p K)) := simplyConnected_PU p K x h0 h1 hfg
  have := simplyConnected_PM p K x h0 h1 hfg
  refine isCubicalWeakEquivalence_of_simplyConnected (cmpNM p K x)
    (hoPoint (rU p K) (lU p K) (κU p K (realPt K x)) (aU K (realPt K x))
      (DFunLike.congr_fun (sqU p K) (realPt K x))) fun k => ?_
  refine bij_sffc01_rfl _ (hoPbMap_hoPoint _ _ _ _ _ _) (bijective_hoPbMap _ _ _ _ _ _ (k + 1)
    (bij_sffc01_of_weq (weq_ratCompletion_ratLoc K x h0 h1) (k + 1) _) (bij_sffc01_id (k + 1) _)
    (bijective_sffc01_transport _ _ _ (bij_sffc01_of_weq
      (weq_ratCompletion_ratLoc (completion p K) (xCp p K x) hc.1 (hc.2 0 (by omega))) (k + 1) _)).1
    (mvSurj_N p K x h0 h1 hfg (k + 1)) (mvSurj_M p K x h0 h1 hfg (k + 1)))

include h0 h1 hfg in
/-- **`P_{M'} → P_M` is a weak equivalence.** -/
theorem weq_cmpMM : IsCubicalWeakEquivalence (cmpMM p K x) := by
  let _ : KanComplex ((Cp.{u} p).obj K) := inferInstanceAs (KanComplex (completion p K))
  have hc := completion_conn p K x 1 h0 fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact h1 y
  have := simplyConnected_PM' p K x h0 h1 hfg
  have := simplyConnected_PM p K x h0 h1 hfg
  have e : cpA1 K x (aU K (realPt K x)) = cpA2 K x ((SSet.toTop.map (ratLoc K x)).hom (realPt K x)) := by
    have h := congrArg (fun ψ => (SSet.toTop.map ψ).hom (realPt K x))
      (ratCompletionUnit_naturality (ratLoc K x))
    exact ((congrArg (fun φ => φ (realPt K x)) (toTop_map_comp_hom (ratCompletionUnit K)
      (ratCompletionFunctor.map (ratLoc K x)))).symm.trans h.symm).trans
      (congrArg (fun φ => φ (realPt K x)) (toTop_map_comp_hom _ _))
  refine isCubicalWeakEquivalence_of_simplyConnected (cmpMM p K x)
    (hoPoint (rM' p K x) (lM' p K x) (κU p K (realPt K x))
      ((SSet.toTop.map (ratLoc K x)).hom (realPt K x))
      (DFunLike.congr_fun (sqM' p K x) (realPt K x))) fun k => ?_
  refine bij_sffc01_rfl _ (hoPbMap_hoPoint _ _ _ _ _ _) (bijective_hoPbMap _ _ _ _ _ _ (k + 1)
    (bij_sffc01_of_weq (weq_ratCompletionUnit_LQ K x h0 h1) (k + 1) _) (bij_sffc01_id (k + 1) _)
    (bijective_sffc01_transport _ _ _ (bij_sffc01_of_weq
      (weq_ratCompletionUnit_LQ (completion p K) (xCp p K x) hc.1 (hc.2 0 (by omega))) (k + 1) _)).1
    (mvSurj_M' p K x h0 h1 hfg (k + 1))
    (MVSurj.congr_y _ e (mvSurj_M p K x h0 h1 hfg (k + 1))))

include h0 h1 hfg in
/-- **`P_{M'} → P_O` is a weak equivalence.** -/
theorem weq_cmpMO : IsCubicalWeakEquivalence (cmpMO p K x) := by
  have := simplyConnected_XZ K x h0 h1
  have := simplyConnected_Cp p K x h0 h1
  have := simplyConnected_PM' p K x h0 h1 hfg
  have := simplyConnected_fracture p (isClosedHEP_real K _) (hasPointedCWType_real K _)
    (isClosedHEP_real (completion p K) _) (hasPointedCWType_real (completion p K) _) (κK p K x)
    (isPCompletionMap_κK p K x h0 h1 hfg)
  refine isCubicalWeakEquivalence_of_simplyConnected (cmpMO p K x)
    (hoPoint (rM' p K x) (lM' p K x) (κU p K (realPt K x))
      ((SSet.toTop.map (ratLoc K x)).hom (realPt K x))
      (DFunLike.congr_fun (sqM' p K x) (realPt K x))) fun k => ?_
  refine bij_sffc01_rfl _ (hoPbMap_hoPoint _ _ _ _ _ _) (bijective_hoPbMap _ _ _ _ _ _ (k + 1)
    (bij_sffc01_of_weakHE (KanQuillen.isWeakHomotopyEquivalence_counit _) (k + 1) _)
    (bij_sffc01_id (k + 1) _)
    (bijective_sffc01_transport _ _ _
      (bij_sffc01_of_weakHE (KanQuillen.isWeakHomotopyEquivalence_counit _) (k + 1) _)).1
    (mvSurj_M' p K x h0 h1 hfg (k + 1)) (mvSurj_O p K x h0 h1 hfg (k + 1)))

end Weq

/-! ### Compatibility with the units -/

section Units

variable (p : ℕ) [hp : Fact p.Prime] (K : SSet.{u}) [KanComplex K]
  [KanComplex (completion p K)] (x : K _⦋0⦌)

/-- The unit `|K| → P_{M'}`. -/
def thetaM' : C(SSet.toTop.obj K, hoPullback (rM' p K x) (lM' p K x)) :=
  hoLift (rM' p K x) (lM' p K x) (SSet.toTop.map (ratLoc K x)).hom (κU p K) (sqM' p K x)

lemma cpA1_aU_eq (z : SSet.toTop.obj K) :
    cpA1 K x (aU K z) = cpA2 K x ((SSet.toTop.map (ratLoc K x)).hom z) := by
  have h := congrArg (fun ψ => (SSet.toTop.map ψ).hom z) (ratCompletionUnit_naturality (ratLoc K x))
  exact ((congrArg (fun φ => φ z) (toTop_map_comp_hom (ratCompletionUnit K)
    (ratCompletionFunctor.map (ratLoc K x)))).symm.trans h.symm).trans
    (congrArg (fun φ => φ z) (toTop_map_comp_hom _ _))

/-- **The units are compatible along `𝒫_p K → P_M ← P_{M'}`.** -/
theorem cmpNM_theta_eq_cmpMM_theta :
    (cmpNM p K x).comp (thetaPU p K).hom = (cmpMM p K x).comp (thetaM' p K x) :=
  ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (mappingPath_ext (cpA1_aU_eq K x z)
    fun _ => (DFunLike.congr_fun (sq1a p K x) (aU K z)).symm.trans
      ((congrArg (rM p K x) (cpA1_aU_eq K x z)).trans
        (DFunLike.congr_fun (sq2a p K x) ((SSet.toTop.map (ratLoc K x)).hom z)))))

/-- **The unit of `P_{M'}` goes to the canonical `θ` of the fixed-localization fracture pullback.** -/
theorem cmpMO_theta : (cmpMO p K x).comp (thetaM' p K x) = theta (κK p K x) :=
  ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (mappingPath_ext (cpA3_ratLoc K x z)
    fun _ => (DFunLike.congr_fun (sq3a p K x) ((SSet.toTop.map (ratLoc K x)).hom z)).symm.trans
      (congrArg (rQ (κK p K x)) (cpA3_ratLoc K x z))))

end Units

/-! ### Naturality for pointed maps -/

section Natural

variable (p : ℕ) [hp : Fact p.Prime] {K K' : SSet.{u}} [KanComplex K] [KanComplex K']
  [KanComplex (completion p K)] [KanComplex (completion p K')] (f : K ⟶ K') (x : K _⦋0⦌)

/-- The realization of a pointed simplicial map, with an explicit target vertex. -/
def realPtHom' {L L' : SSet.{u}} [KanComplex L] [KanComplex L'] (g : L ⟶ L') {v : L _⦋0⦌}
    {v' : L' _⦋0⦌} (hg : g.app _ v = v') : PtHom (XZ L v) (XZ L' v') :=
  ⟨(SSet.toTop.map g).hom, realMap_base g hg⟩

/-- `C_p f`. -/
abbrev cpf : completion p K ⟶ completion p K' := (completionFunctor p).map f

omit [KanComplex (completion p K)] [KanComplex (completion p K')] in
lemma cpf_vertex : (cpf p f).app _ (xCp p K x) = xCp p K' (f.app _ x) :=
  (congrArg (fun φ => φ.app _ x) (completionUnit_naturality p f)).symm

/-- `|f|` as a pointed map. -/
abbrev fK : PtHom (XZ K x) (XZ K' (f.app _ x)) := realPtHom' f rfl

/-- `|C_p f|` as a pointed map. -/
abbrev fC : PtHom (XZ (completion p K) (xCp p K x)) (XZ (completion p K') (xCp p K' (f.app _ x))) :=
  realPtHom' (cpf p f) (cpf_vertex p f x)

theorem fK_square : PtHom.comp (κK p K' (f.app _ x)) (fK f x) = PtHom.comp (fC p f x) (κK p K x) := by
  apply PtHom.ext
  change (SSet.toTop.map (completionUnit p K')).hom.comp (SSet.toTop.map f).hom =
    (SSet.toTop.map (cpf p f)).hom.comp (SSet.toTop.map (completionUnit p K)).hom
  exact (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    (completionUnit_naturality p f)).trans (toTop_map_comp_hom _ _))

lemma ratLoc_natural' {L L' : SSet.{u}} [KanComplex L] [KanComplex L'] (g : L ⟶ L') {v : L _⦋0⦌}
    {v' : L' _⦋0⦌} (hg : g.app _ v = v') :
    ratLoc L v ≫ TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (realPtHom' g hg))) =
      g ≫ ratLoc L' v' := by
  subst hg
  exact ratLoc_natural g v

/-- `Sing L_ℚ |f|` and `Sing L_ℚ |C_p f|`. -/
abbrev sLf : TopCat.toSSet.obj (LQZ K x) ⟶ TopCat.toSSet.obj (LQZ K' (f.app _ x)) :=
  TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (fK f x)))

abbrev sLfC : TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x)) ⟶
    TopCat.toSSet.obj (LQZ (completion p K') (xCp p K' (f.app _ x))) :=
  TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (fC p f x)))

theorem sLκ_square : sLf f x ≫ sLκ p K' (f.app _ x) = sLκ p K x ≫ sLfC p f x := by
  have h := congrArg (lsMap.{u} SQ) (fK_square p f x)
  rw [lsMap_comp, lsMap_comp] at h
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg TopCat.toSSet.map (congrArg TopCat.ofHom h)

theorem rM'_nat : (rM' p K' (f.app _ x)).comp (SSet.toTop.map (sLf f x)).hom =
    (SSet.toTop.map (sLfC p f x)).hom.comp (rM' p K x) :=
  (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    (sLκ_square p f x)).trans (toTop_map_comp_hom _ _))

theorem lM'_nat : (lM' p K' (f.app _ x)).comp (SSet.toTop.map (cpf p f)).hom =
    (SSet.toTop.map (sLfC p f x)).hom.comp (lM' p K x) :=
  (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    (ratLoc_natural' (cpf p f) (cpf_vertex p f x))).symm.trans
    (toTop_map_comp_hom _ _))

/-- `P_{M'}` on a pointed map. -/
def PM'map : C(hoPullback (rM' p K x) (lM' p K x), hoPullback (rM' p K' (f.app _ x)) (lM' p K' (f.app _ x))) :=
  hoPbMap (SSet.toTop.map (sLf f x)).hom (SSet.toTop.map (sLfC p f x)).hom (SSet.toTop.map (cpf p f)).hom
    (rM'_nat p f x) (lM'_nat p f x)

theorem rM_nat : (rM p K' (f.app _ x)).comp (SSet.toTop.map (ratCompletionFunctor.map (sLf f x))).hom =
    (SSet.toTop.map (ratCompletionFunctor.map (sLfC p f x))).hom.comp (rM p K x) :=
  (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    ((ratCompletionFunctor.map_comp _ _).symm.trans ((congrArg ratCompletionFunctor.map
      (sLκ_square p f x)).trans (ratCompletionFunctor.map_comp _ _)))).trans (toTop_map_comp_hom _ _))

theorem lM_nat : (lM p K' (f.app _ x)).comp (SSet.toTop.map (cpf p f)).hom =
    (SSet.toTop.map (ratCompletionFunctor.map (sLfC p f x))).hom.comp (lM p K x) := by
  refine (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom) ?_).trans
    (toTop_map_comp_hom _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ratCompletionUnit _)
    (ratLoc_natural' (cpf p f) (cpf_vertex p f x)).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (ratLoc (completion p K) (xCp p K x) ≫ ·)
        (ratCompletionUnit_naturality (sLfC p f x))).trans (Category.assoc _ _ _).symm)))

/-- `P_M` on a pointed map. -/
def PMmap : C(hoPullback (rM p K x) (lM p K x), hoPullback (rM p K' (f.app _ x)) (lM p K' (f.app _ x))) :=
  hoPbMap (SSet.toTop.map (ratCompletionFunctor.map (sLf f x))).hom
    (SSet.toTop.map (ratCompletionFunctor.map (sLfC p f x))).hom (SSet.toTop.map (cpf p f)).hom
    (rM_nat p f x) (lM_nat p f x)

/-- **Naturality of `𝒫_p K → P_M`.** -/
theorem cmpNM_natural :
    (cmpNM p K' (f.app _ x)).comp (PUMap p f).hom = (PMmap p f x).comp (cmpNM p K x) := by
  have EA : (cpA1 K' (f.app _ x)).comp (aUMap f) =
      (SSet.toTop.map (ratCompletionFunctor.map (sLf f x))).hom.comp (cpA1 K x) :=
    (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
      ((ratCompletionFunctor.map_comp _ _).symm.trans ((congrArg ratCompletionFunctor.map
        (ratLoc_natural f x)).symm.trans (ratCompletionFunctor.map_comp _ _)))).trans
      (toTop_map_comp_hom _ _))
  have EB : (cpB1 p K' (f.app _ x)).comp (bUMap p f) =
      (SSet.toTop.map (ratCompletionFunctor.map (sLfC p f x))).hom.comp (cpB1 p K x) :=
    (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
      ((ratCompletionFunctor.map_comp _ _).symm.trans ((congrArg ratCompletionFunctor.map
        (ratLoc_natural' (cpf p f) (cpf_vertex p f x))).symm.trans
          (ratCompletionFunctor.map_comp _ _)))).trans (toTop_map_comp_hom _ _))
  exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (mappingPath_ext
    (DFunLike.congr_fun EA z.1.2.1.1) fun s => DFunLike.congr_fun EB (z.1.2.1.2 s)))

/-- **Naturality of `P_{M'} → P_M`.** -/
theorem cmpMM_natural :
    (cmpMM p K' (f.app _ x)).comp (PM'map p f x) = (PMmap p f x).comp (cmpMM p K x) := by
  have EA := (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    (ratCompletionUnit_naturality (sLf f x))).trans (toTop_map_comp_hom _ _))
  have EB := (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    (ratCompletionUnit_naturality (sLfC p f x))).trans (toTop_map_comp_hom _ _))
  exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (mappingPath_ext
    (DFunLike.congr_fun EA z.1.2.1.1) fun s => DFunLike.congr_fun EB (z.1.2.1.2 s)))

/-- **Naturality of `P_{M'} → P_O`**, against `fracPullbackMap` of the fixed-localization
fracture pullback. -/
theorem cmpMO_natural :
    (cmpMO p K' (f.app _ x)).comp (PM'map p f x) =
      (fracPullbackMap (fK f x) (fC p f x) (fK_square p f x)).comp (cmpMO p K x) := by
  have EA := congrArg TopCat.Hom.hom
    (sSetTopAdj.counit.naturality (TopCat.ofHom (lsMap.{u} SQ (fK f x))))
  have EB := congrArg TopCat.Hom.hom
    (sSetTopAdj.counit.naturality (TopCat.ofHom (lsMap.{u} SQ (fC p f x))))
  exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (mappingPath_ext
    (DFunLike.congr_fun EA z.1.2.1.1) fun s => DFunLike.congr_fun EB (z.1.2.1.2 s)))

end Natural

/-! ### The case `K = Sing X` -/

section Bind

variable (p : ℕ) [hp : Fact p.Prime] (X : PtSp.{u})

lemma κK_singX :
    letI := kan_completion_SX p X
    κK p (singX X) (sx₀ X) = kappaC p X := rfl

lemma fracPullback_singX :
    letI := kan_completion_SX p X
    FracPullback (κK p (singX X) (sx₀ X)) = (pbObj p X).carrier := rfl

include hp in
/-- **The pointed comparison of the actual unpointed `𝒫_p` with the fixed `L_p`.** For a pointed
simply connected Hausdorff CW space `X` with finitely generated `π_{k+2}`, with `S = Sing X`:
every map of the natural zigzag
`𝒫_p S → P_M ← P_{M'} → P X ← |Sing P X| → L_(p)|Sing P X| ← L_(p)|Sing S| → L_(p) X`
is a cubical weak equivalence (the last four are `zigzag_weq`). -/
theorem pointed_zigzag_weq [SimplyConnectedSpace X.carrier] [T2Space X.carrier]
    [Topology.CWComplex (Set.univ : Set X.carrier)]
    (hfg : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base))) :
    letI := kan_completion_SX p X
    (IsCubicalWeakEquivalence (cmpNM p (singX X) (sx₀ X)) ∧
      IsCubicalWeakEquivalence (cmpMM p (singX X) (sx₀ X)) ∧
      IsCubicalWeakEquivalence (cmpMO p (singX X) (sx₀ X))) ∧
    (IsCubicalWeakEquivalence (lsHom.{u} (SP p) (counit2 X)).toFun ∧
      IsCubicalWeakEquivalence (lsHom.{u} (SP p) (singMapPt (thetaPt p X))).toFun ∧
      IsCubicalWeakEquivalence (etaHom.{u} (SP p) (XR (pbObj p X))).toFun ∧
      IsCubicalWeakEquivalence (counitPt (pbObj p X)).toFun) := by
  letI := kan_completion_SX p X
  have h0 := sing_h0 X
  have h1 := sing_h1 X
  have hg := sing_fg X hfg
  exact ⟨⟨weq_cmpNM p (singX X) (sx₀ X) h0 h1 hg, weq_cmpMM p (singX X) (sx₀ X) h0 h1 hg,
    weq_cmpMO p (singX X) (sx₀ X) h0 h1 hg⟩, zigzag_weq p X hfg⟩

end Bind

end StableAdams.ArithmeticFractureSquare.ModP
