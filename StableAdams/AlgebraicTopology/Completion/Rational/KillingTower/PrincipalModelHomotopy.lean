module

public import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.PrincipalModel
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechStageKan
public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ContractibleTotalSpace
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of the killing model

Let `G` be a simplicial `R`-module whose Moore homology vanishes except in degree `n + 2`, `B` a
Kan complex with one component and `π_{j+1}(B, b₀) = 1` for `j ≤ n`, and `f : B ⟶ U G` bijective
on `π_{n+2}` at `b₀`. For the killing model `kq f : KE f ⟶ B` based at `e₀ = ke₀ f hG0 b₀`:

* `isIso_kFibMap`: the fibre of `kq f` over `b₀` is isomorphic (by `fibreMap`) to the fibre of the based
  path fibration `U(pq G)` over `f b₀`;
* **`kConnecting_bijective`**: the connecting map `π_{n+2}(B, b₀) ⟶ π_{n+1}(F)` is bijective;
* `subsingleton_π_kFib`: `π_m(F) = 1` for `m ≠ n + 1` (all `m`, including `π₀`);
* **`kE_connected`**, **`subsingleton_π_kE`**: `KE f` has one component and `π_{m+1}(KE f, e₀) = 1`
  for `m ≤ n + 1`;
* **`bijective_mapπ_kq`**: `kq f` is bijective on `π_m` at `e₀` for `m ≥ n + 3`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  SSet SSet.modelCategoryQuillen

variable {R : Type u} [CommRing R] {G : SimplicialObject (ModuleCat.{u} R)} (n : ℕ)
  (hG : ∀ j, j ≠ n + 2 → Subsingleton ((moore G).homology j)) [Fibration (kPq G)]
  {B : SSet.{u}} [KanComplex B] (f : B ⟶ StableAdams.ArithmeticFractureSquare.BKCompleteness.U G) (b₀ : B _⦋0⦌)

instance instKanKE : KanComplex (KE f) := kanComplex_FP f

omit [Fibration (kPq G)] in
include hG in
lemma hG0 : Subsingleton ((moore G).homology 0) := hG 0 (by omega)

/-- The base point of the killing model. -/
abbrev kpt : (KE f) _⦋0⦌ := ke₀ f (hG0 n hG) b₀

/-- The fibre of the killing model over `b₀`. -/
abbrev kFib : SSet.{u} := (fibre (kq f) ((kq f).app _ (kpt n hG f b₀)) : SSet.{u})

/-- The fibre of the based path fibration over `f b₀`. -/
abbrev pFib : SSet.{u} :=
  (fibre (kPq G) ((kPq G).app _ ((FPfst f).app _ (kpt n hG f b₀))) : SSet.{u})

/-- The comparison of fibres. -/
abbrev kFibMap : kFib n hG f b₀ ⟶ pFib n hG f b₀ :=
  fibreMap (kq f) (kpt n hG f b₀) (kPq G) (FPfst_q f)

lemma const_app_eq {X Y : SSet.{u}} (y : Y _⦋0⦌) {p : SimplexCategoryᵒᵖ} (a b : X.obj p) :
    (SSet.const y : X ⟶ Y).app p a = (SSet.const y : X ⟶ Y).app p b := rfl

omit [Fibration (kPq G)] [KanComplex B] in
lemma kFibMap_bijective (p : SimplexCategoryᵒᵖ) :
    Function.Bijective ((kFibMap n hG f b₀).app p) := by
  refine ⟨fun y y' h => ?_, fun z => ?_⟩
  · have h1 : y.1.1.1 = y'.1.1.1 := congrArg Subtype.val h
    have hy := (mem_fibre_iff _ y.1).1 y.2
    have hy' := (mem_fibre_iff _ y'.1).1 y'.2
    have h2 : y.1.1.2 = y'.1.1.2 := hy.trans ((const_app_eq _ _ _).trans hy'.symm)
    exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
  · have hz := (mem_fibre_iff _ z.1).1 z.2
    let bp : B.obj p := (SSet.const b₀ : StableAdams.ArithmeticFractureSquare.SimplicialModel.U (P0 G) ⟶ B).app p z.1
    have he : (kPq G).app p z.1 = f.app p bp := by
      rw [hz]
      change _ = (SSet.const b₀ ≫ f).app p z.1
      rw [SSet.const_comp]
      exact congrArg (fun t => (SSet.const t : _ ⟶ StableAdams.ArithmeticFractureSquare.BKCompleteness.U G).app p z.1)
        (kpt n hG f b₀).2
    let e : (KE f).obj p := ⟨(z.1, bp), he⟩
    have hmem : e ∈ (fibre (kq f) ((kq f).app _ (kpt n hG f b₀))).obj p := by
      rw [mem_fibre_iff]
      rfl
    exact ⟨⟨e, hmem⟩, rfl⟩

omit [Fibration (kPq G)] [KanComplex B] in
lemma isIso_kFibMap : IsIso (kFibMap n hG f b₀) := by
  have : ∀ p, IsIso ((kFibMap n hG f b₀).app p) := fun p =>
    (isIso_iff_bijective _).2 (kFibMap_bijective n hG f b₀ p)
  exact NatIso.isIso_of_isIso_app _

omit [KanComplex B] in
lemma bijective_mapπ_kFibMap (m : ℕ) :
    Function.Bijective (KanCx.mapπ (kFibMap n hG f b₀) (fibreMap_app_fibreBase (FPfst_q f)) :
      KanCx.π (kFib n hG f b₀) m (fibreBase _ _) → KanCx.π (pFib n hG f b₀) m (fibreBase _ _)) :=
  have := isIso_kFibMap n hG f b₀
  mapπ_bijective_of_iso (asIso (kFibMap n hG f b₀)) m _

omit [KanComplex B] in
lemma connecting_Pq_bijective (m : ℕ) :
    Function.Bijective (connecting (kPq G) ((FPfst f).app _ (kpt n hG f b₀)) (m + 1)) :=
  connecting_bijective_pos (kPq G) _ (fun k => subsingleton_π_P0 G k _) m

omit [KanComplex B] in
lemma subsingleton_π_pFib_succ (m : ℕ) (hm : m + 2 ≠ n + 2) :
    Subsingleton (KanCx.π (pFib n hG f b₀) (m + 1) (fibreBase _ _)) := by
  have := subsingleton_π_U_of G (m + 1) (hG (m + 2) hm)
    ((kPq G).app _ ((FPfst f).app _ (kpt n hG f b₀)))
  exact (connecting_Pq_bijective n hG f b₀ m).2.subsingleton

omit [KanComplex B] in
lemma subsingleton_π_pFib_zero :
    Subsingleton (KanCx.π (pFib n hG f b₀) 0 (fibreBase _ _)) := by
  have hP : Subsingleton (KanCx.π (StableAdams.ArithmeticFractureSquare.SimplicialModel.U (P0 G)) 0
      ((FPfst f).app _ (kpt n hG f b₀))) := by
    have := subsingleton_π₀_P0 G
    exact (Milnor.π0Equiv _).injective.subsingleton
  refine ⟨fun a b => ?_⟩
  have h1 : Subsingleton (KanCx.π (StableAdams.ArithmeticFractureSquare.BKCompleteness.U G) 1
      ((kPq G).app _ ((FPfst f).app _ (kpt n hG f b₀)))) :=
    subsingleton_π_U_of G 0 (hG 1 (by omega)) _
  obtain ⟨x, hx⟩ := (mapπ_ι_eq_one_iff (p := kPq G) a).1 (hP.elim _ _)
  obtain ⟨y, hy⟩ := (mapπ_ι_eq_one_iff (p := kPq G) b).1 (hP.elim _ _)
  rw [← hx, ← hy, Subsingleton.elim x y]

/-- **The connecting map of the killing model at `π_{n+2}`.** -/
theorem kConnecting_bijective
    (hf : Function.Bijective (KanCx.mapπ f rfl : KanCx.π B (n + 2) b₀ →
      KanCx.π (StableAdams.ArithmeticFractureSquare.BKCompleteness.U G) (n + 2) (f.app _ b₀))) :
    Function.Bijective (connecting (kq f) (kpt n hG f b₀) (n + 1)) := by
  have hsq : (KanCx.mapπ (kFibMap n hG f b₀) (fibreMap_app_fibreBase (FPfst_q f))) ∘
      connecting (kq f) (kpt n hG f b₀) (n + 1) =
        connecting (kPq G) ((FPfst f).app _ (kpt n hG f b₀)) (n + 1) ∘
          KanCx.mapπ f (base_eq (kpt n hG f b₀) (FPfst_q f)) :=
    funext fun x => mapπ_fibreMap_connecting (FPfst_q f) x
  have h2 : Function.Bijective ((KanCx.mapπ (kFibMap n hG f b₀)
      (fibreMap_app_fibreBase (FPfst_q f))) ∘ connecting (kq f) (kpt n hG f b₀) (n + 1)) := by
    have key : ∀ (y) (h : f.app _ ((kq f).app _ (kpt n hG f b₀)) = y), Function.Bijective
        (KanCx.mapπ (n := n + 1 + 1) f h) := by
      rintro y rfl
      exact hf
    have hf' := key _ (base_eq (kpt n hG f b₀) (FPfst_q f))
    rw [hsq]
    have hc := connecting_Pq_bijective n hG f b₀ n
    exact hc.comp hf'
  exact (Function.Bijective.of_comp_iff' (bijective_mapπ_kFibMap n hG f b₀ (n + 1)) _).1 h2

omit [KanComplex B] in
/-- The fibre of the killing model has trivial `π_m` for `m ≠ n + 1`. -/
theorem subsingleton_π_kFib (m : ℕ) (hm : m ≠ n + 1) :
    Subsingleton (KanCx.π (kFib n hG f b₀) m (fibreBase _ _)) := by
  have hb := bijective_mapπ_kFibMap n hG f b₀ m
  rcases m with _ | m
  · have := subsingleton_π_pFib_zero n hG f b₀
    exact hb.1.subsingleton
  · have := subsingleton_π_pFib_succ n hG f b₀ m (by omega)
    exact hb.1.subsingleton

include hG b₀ in
/-- **The killing model has one component.** -/
theorem kE_connected (hB0 : Subsingleton B.π₀) : Subsingleton (KE f).π₀ := by
  have hF := subsingleton_π_kFib n hG f b₀ 0 (by omega)
  have hB : Subsingleton (KanCx.π B 0 ((kq f).app _ (kpt n hG f b₀))) :=
    (Milnor.π0Equiv _).injective.subsingleton
  have hE : Subsingleton (KanCx.π (KE f) 0 (kpt n hG f b₀)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨y, hy⟩ := (mapπ_p_eq_one_iff (p := kq f) a).1 (hB.elim _ _)
    obtain ⟨y', hy'⟩ := (mapπ_p_eq_one_iff (p := kq f) b).1 (hB.elim _ _)
    rw [← hy, ← hy', Subsingleton.elim y y']
  exact (Milnor.π0Equiv (kpt n hG f b₀)).symm.injective.subsingleton

/-- **The killing model is `(n+2)`-connected at `e₀`.** -/
theorem subsingleton_π_kE (hBc : ∀ j < n + 1, Subsingleton (KanCx.π B (j + 1) b₀))
    (hf : Function.Bijective (KanCx.mapπ f rfl : KanCx.π B (n + 2) b₀ →
      KanCx.π (StableAdams.ArithmeticFractureSquare.BKCompleteness.U G) (n + 2) (f.app _ b₀)))
    (m : ℕ) (hm : m ≤ n + 1) : Subsingleton (KanCx.π (KE f) (m + 1) (kpt n hG f b₀)) := by
  suffices h : ∀ z : KanCx.π (KE f) (m + 1) (kpt n hG f b₀), z = 1 from
    ⟨fun a b => by rw [h a, h b]⟩
  intro z
  rcases Nat.lt_or_ge m (n + 1) with hlt | hge
  · have hB : Subsingleton (KanCx.π B (m + 1) ((kq f).app _ (kpt n hG f b₀))) := hBc m hlt
    obtain ⟨y, rfl⟩ := (mapπ_p_eq_one_iff (p := kq f) z).1 (hB.elim _ _)
    by_cases hmn : m = n
    · subst hmn
      exact (mapπ_ι_eq_one_iff y).2 ((kConnecting_bijective m hG f b₀ hf).2 y)
    · have := subsingleton_π_kFib n hG f b₀ (m + 1) (by omega)
      rw [Subsingleton.elim y 1, KanCx.mapπ_one]
      try rfl
  · obtain rfl : m = n + 1 := by omega
    have hx : connecting (kq f) (kpt n hG f b₀) (n + 1) (KanCx.mapπ (kq f) rfl z) = 1 :=
      (connecting_eq_one_iff _).2 ⟨z, rfl⟩
    have h1 : KanCx.mapπ (kq f) rfl z = 1 :=
      (kConnecting_bijective n hG f b₀ hf).1 (hx.trans connecting_one.symm)
    obtain ⟨y, rfl⟩ := (mapπ_p_eq_one_iff (p := kq f) z).1 h1
    have := subsingleton_π_kFib n hG f b₀ (n + 2) (by omega)
    rw [Subsingleton.elim y 1, KanCx.mapπ_one]
    try rfl

/-- **`kq f` is bijective on `π_m` for `m ≥ n + 3`.** -/
theorem bijective_mapπ_kq (k : ℕ) :
    Function.Bijective (KanCx.mapπ (kq f) rfl : KanCx.π (KE f) (k + n + 3) (kpt n hG f b₀) →
      KanCx.π B (k + n + 3) ((kq f).app _ (kpt n hG f b₀))) := by
  refine ⟨?_, fun x => ?_⟩
  · refine (injective_iff_map_eq_one (KanCx.mapπHom (n := k + n + 2) (kq f) rfl)).2
      fun z hz => ?_
    obtain ⟨y, rfl⟩ := (mapπ_p_eq_one_iff (p := kq f) z).1 hz
    have := subsingleton_π_kFib n hG f b₀ (k + n + 3) (by omega)
    rw [Subsingleton.elim y 1, KanCx.mapπ_one]
    try rfl
  · have := subsingleton_π_kFib n hG f b₀ (k + n + 2) (by omega)
    exact (connecting_eq_one_iff (n := k + n + 2) x).1 (Subsingleton.elim _ _)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
