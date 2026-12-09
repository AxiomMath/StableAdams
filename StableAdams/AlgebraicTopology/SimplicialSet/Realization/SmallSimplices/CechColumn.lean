module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CechNerve
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.DiagonalWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.ExtraDegeneracy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The columns of the small singular Čech bisimplicial set

Let `p : C(E, T)` and let `𝒱` be a family of subsets of `T`, each carrying a continuous section of
`p`. For the concrete Čech nerve `cechAug p`, fix a simplicial degree `l`. The `l`-simplices of the
Čech levels whose image in `T` is `𝒱`-small form an augmented simplicial set (in the Čech
direction) over the `𝒱`-small `l`-simplices of `T`. Choosing for each small simplex `τ` of `T` a lift
`liftS τ` (through the section of a member containing it), the formula
`s (x₀, …, xₘ) = (liftS (p x₀), x₀, …, xₘ)` is an extra degeneracy (`colExtra`). This is a choice of
lifts of individual simplices, made separately in each simplicial degree; no section of `p` over
`T` is used or produced.

* **`isWeak_diag_ψ_cech`**: hence `diag (ψ 𝒱 ε)` is a weak equivalence, by
  `SSetExtra.isWeak_hom_of_extraDegeneracy` on every column and `DiagonalWE.isWeak_diag_of_colwise`;
* **`isWeak_singAug_cech_of_small`**: singular-form Čech descent for `p` given small simplices in
  `T` (for `𝒱`) and in every Čech level (for the pulled-back family).
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace SmallSimplices

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SingDescent ConcreteCech

variable {E T : Type u} [TopologicalSpace E] [TopologicalSpace T] {p : C(E, T)}
  {𝒱 : Set (Set (TopCat.of T))} (hsec : ∀ V ∈ 𝒱, ∃ sc : C(V, E), ∀ x, p (sc x) = (x : T))

/-- The augmentation of the concrete Čech nerve. -/
abbrev εC (p : C(E, T)) := (cechAug p).hom

variable (l : SimplexCategoryᵒᵖ)

/-- The column `m ↦ (small l-simplices of the m-th Čech level)` over the small `l`-simplices. -/
def col (p : C(E, T)) (𝒱 : Set (Set (TopCat.of T))) : SimplicialObject.Augmented (Type u) where
  left := (smallBis 𝒱 (εC p)).flip.obj l
  right := (smallSub 𝒱).toSSet.obj l
  hom := ((flipFunctor _ _ _).map (ψ 𝒱 (εC p))).app l

/-- The `l`-simplex of `T` underlying a point of the column. -/
abbrev Δl := stdSimplex ℝ (Fin (l.unop.len + 1))

/-- The tuple of a column element. -/
def tup {m : ℕ} (x : (col l p 𝒱).left.obj (op ⦋m⦌)) : C(Δl l, Lev p m) :=
  (TopCat.of (Lev p m)).toSSetObjEquivSet l x.1

/-- A small simplex of `T` as a continuous map. -/
def simp (τ : (col l p 𝒱).right) : C(Δl l, T) := (TopCat.of T).toSSetObjEquivSet l τ.1

include hsec in
lemma exists_lift (τ : (col l p 𝒱).right) :
    ∃ g : C(Δl l, E), ∀ y, p (g y) = simp l τ y := by
  obtain ⟨V, hV, hτ⟩ := τ.2
  obtain ⟨sc, hs⟩ := hsec V hV
  exact ⟨sc.comp ⟨fun y => ⟨simp l τ y, hτ ((Convexity.StdSimplex.toStdSimplexSet _).symm y)⟩, (simp l τ).continuous.subtype_mk _⟩,
    fun y => hs _⟩

/-- **The chosen lift of a small simplex.** -/
def liftS (τ : (col l p 𝒱).right) : C(Δl l, E) := (exists_lift hsec l τ).choose

lemma liftS_spec (τ : (col l p 𝒱).right) (y : Δl l) : p (liftS hsec l τ y) = simp l τ y :=
  (exists_lift hsec l τ).choose_spec y

/-- The base of a column element. -/
abbrev baseS {m : ℕ} (x : (col l p 𝒱).left.obj (op ⦋m⦌)) : (col l p 𝒱).right :=
  (col l p 𝒱).hom.app (op ⦋m⦌) x

lemma simp_baseS {m : ℕ} (x : (col l p 𝒱).left.obj (op ⦋m⦌)) (y : Δl l) :
    simp l (baseS l x) y = p ((tup l x y).1 0) := rfl

variable (𝒱) in
/-- Building a column element from a tuple whose base is small. -/
def mkCol {m : ℕ} (g : C(Δl l, Lev p m)) (hg : ∃ V ∈ 𝒱, ∀ y, p ((g y).1 0) ∈ V) :
    (col l p 𝒱).left.obj (op ⦋m⦌) :=
  ⟨(TopCat.of (Lev p m)).toSSetObjEquivSet l |>.symm g, by
    obtain ⟨V, hV, h⟩ := hg
    refine ⟨V, hV, fun y => ?_⟩
    change p (((TopCat.of (Lev p m)).toSSetObjEquiv l
      ((TopCat.of (Lev p m)).toSSetObjEquivSet l |>.symm g) y).1 0) ∈ V
    rw [TopCat.toSSetObjEquiv_apply_eq, Equiv.apply_symm_apply]
    exact h _⟩

variable (𝒱) in
lemma tup_mkCol {m : ℕ} (g : C(Δl l, Lev p m)) (hg : ∃ V ∈ 𝒱, ∀ y, p ((g y).1 0) ∈ V) :
    tup l (mkCol 𝒱 l g hg) = g :=
  Equiv.apply_symm_apply _ _

lemma col_ext {m : ℕ} {x x' : (col l p 𝒱).left.obj (op ⦋m⦌)} (h : ∀ y, (tup l x y).1 = (tup l x' y).1) :
    x = x' := by
  apply Subtype.ext
  apply ((TopCat.of (Lev p m)).toSSetObjEquivSet l).injective
  ext y : 1
  exact Subtype.ext (h y)

lemma right_ext {τ τ' : (col l p 𝒱).right} (h : ∀ y, simp l τ y = simp l τ' y) : τ = τ' := by
  apply Subtype.ext
  apply ((TopCat.of T).toSSetObjEquivSet l).injective
  ext y : 1
  exact h y

/-- The column face/degeneracy operators act by precomposition on tuples. -/
lemma tup_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (x : (col l p 𝒱).left.obj (op ⦋n⦌)) (y : Δl l) :
    (tup l ((col l p 𝒱).left.map α.op x) y).1 = (tup l x y).1 ∘ α.toOrderHom := rfl

lemma baseS_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (x : (col l p 𝒱).left.obj (op ⦋n⦌)) :
    baseS l ((col l p 𝒱).left.map α.op x) = baseS l x :=
  right_ext l fun y => lev_eq p (tup l x y).2 _ _

/-- The tuple of the extra degeneracy. -/
def sTup {m : ℕ} (x : (col l p 𝒱).left.obj (op ⦋m⦌)) : C(Δl l, Lev p (m + 1)) :=
  ⟨fun y => ⟨Fin.cases (liftS hsec l (baseS l x) y) (tup l x y).1, by
      intro i
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        change p ((tup l x y).1 i) = p (liftS hsec l (baseS l x) y)
        rw [liftS_spec, simp_baseS]
        exact (tup l x y).2 i⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    induction i using Fin.cases with
    | zero => exact (liftS hsec l (baseS l x)).continuous
    | succ i =>
      change Continuous fun y => (tup l x y).1 i
      exact (continuous_apply i).comp (continuous_subtype_val.comp (tup l x).continuous)⟩

lemma sTup_small {m : ℕ} (x : (col l p 𝒱).left.obj (op ⦋m⦌)) :
    ∃ V ∈ 𝒱, ∀ y, p ((sTup hsec l x y).1 0) ∈ V := by
  obtain ⟨V, hV, h⟩ := x.2
  refine ⟨V, hV, fun y => ?_⟩
  change p (liftS hsec l (baseS l x) y) ∈ V
  rw [liftS_spec, simp_baseS]
  exact h ((Convexity.StdSimplex.toStdSimplexSet _).symm y)

/-- The constant tuple of a lift. -/
def s'Tup (τ : (col l p 𝒱).right) : C(Δl l, Lev p 0) :=
  ⟨fun y => ⟨fun _ => liftS hsec l τ y, fun _ => rfl⟩,
    ((continuous_pi fun _ => (liftS hsec l τ).continuous).subtype_mk _)⟩

lemma s'Tup_small (τ : (col l p 𝒱).right) : ∃ V ∈ 𝒱, ∀ y, p ((s'Tup hsec l τ y).1 0) ∈ V := by
  obtain ⟨V, hV, h⟩ := τ.2
  refine ⟨V, hV, fun y => ?_⟩
  change p (liftS hsec l τ y) ∈ V
  rw [liftS_spec]
  exact h ((Convexity.StdSimplex.toStdSimplexSet _).symm y)

/-- **Shift naturality of the extra degeneracy.** -/
lemma sTup_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (x : (col l p 𝒱).left.obj (op ⦋n⦌)) (y : Δl l) :
    (sTup hsec l ((col l p 𝒱).left.map α.op x) y).1 =
      (sTup hsec l x y).1 ∘ (ExtraContraction.shift α).toOrderHom := by
  funext j
  induction j using Fin.cases with
  | zero =>
    change liftS hsec l (baseS l ((col l p 𝒱).left.map α.op x)) y = liftS hsec l (baseS l x) y
    rw [baseS_map]
  | succ k => rfl

/-- The extra degeneracy map. -/
def sMap (n : ℕ) : (col l p 𝒱).left.obj (op ⦋n⦌) ⟶ (col l p 𝒱).left.obj (op ⦋n + 1⦌) :=
  ↾fun x => mkCol 𝒱 l (sTup hsec l x) (sTup_small hsec l x)

/-- The augmentation section. -/
def s'Map : (col l p 𝒱).right ⟶ (col l p 𝒱).left.obj (op ⦋0⦌) :=
  ↾fun τ => mkCol 𝒱 l (s'Tup hsec l τ) (s'Tup_small hsec l τ)

lemma tup_sMap {n : ℕ} (x : (col l p 𝒱).left.obj (op ⦋n⦌)) :
    tup l (sMap hsec l n x) = sTup hsec l x := tup_mkCol 𝒱 l _ (sTup_small hsec l x)

lemma tup_s'Map (τ : (col l p 𝒱).right) : tup l (s'Map hsec l τ) = s'Tup hsec l τ :=
  tup_mkCol 𝒱 l _ (s'Tup_small hsec l τ)

/-- **The extra degeneracy of a column.** -/
def colExtra : SimplicialObject.Augmented.ExtraDegeneracy (col l p 𝒱) where
  s' := s'Map hsec l
  s n := sMap hsec l n
  s'_comp_ε := by
    ext τ
    refine right_ext l fun y => ?_
    change p ((tup l (s'Map hsec l τ) y).1 0) = simp l τ y
    rw [tup_s'Map]
    exact liftS_spec hsec l τ y
  s₀_comp_δ₁ := by
    ext x
    refine col_ext l fun y => ?_
    change (tup l (sMap hsec l 0 x) y).1 ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom =
      (tup l (s'Map hsec l (baseS l x)) y).1
    rw [tup_sMap, tup_s'Map]
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  s_comp_δ₀ n := by
    ext x
    refine col_ext l fun y => ?_
    change (tup l (sMap hsec l n x) y).1 ∘ (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom =
      (tup l x y).1
    rw [tup_sMap]
    funext i
    change (sTup hsec l x y).1 ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i) = _
    rw [show (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i = i.succ from
      Fin.succAbove_zero_apply i]
    rfl
  s_comp_δ n i := by
    ext x
    refine col_ext l fun y => ?_
    change (tup l (sMap hsec l (n + 1) x) y).1 ∘ (SimplexCategory.δ i.succ).toOrderHom =
      (tup l (sMap hsec l n ((col l p 𝒱).left.map (SimplexCategory.δ i).op x)) y).1
    rw [tup_sMap, tup_sMap, sTup_map, ExtraContraction.shift_δ]
  s_comp_σ n i := by
    ext x
    refine col_ext l fun y => ?_
    change (tup l (sMap hsec l n x) y).1 ∘ (SimplexCategory.σ i.succ).toOrderHom =
      (tup l (sMap hsec l (n + 1) ((col l p 𝒱).left.map (SimplexCategory.σ i).op x)) y).1
    rw [tup_sMap, tup_sMap, sTup_map, ExtraContraction.shift_σ]

include hsec in
/-- **The column map is a weak equivalence on diagonals** (no small-simplex hypothesis). -/
theorem isWeak_diag_ψ_cech : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (ψ 𝒱 (εC p))) :=
  DiagonalWE.isWeak_diag_of_colwise _ fun l =>
    SSetExtra.isWeak_hom_of_extraDegeneracy (colExtra hsec l)

include hsec in
/-- **Singular-form Čech descent from small simplices.** -/
theorem isWeak_singAug_cech_of_small
    (hrow : ∀ m, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rowSub 𝒱 (εC p) m).ι)
    (hT : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (smallSub 𝒱).ι) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug (εC p)) :=
  isWeak_singAug_of_small 𝒱 (εC p) (isWeak_diag_ψ_cech hsec) hrow hT

end SmallSimplices

end StableAdams.EtaleHomotopyType
