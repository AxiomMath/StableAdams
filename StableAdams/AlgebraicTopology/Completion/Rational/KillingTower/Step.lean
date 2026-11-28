module

public import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.PrincipalModelHomotopy
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.FiberInclusion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ContractibleTotalSpace
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# One step of the killing tower

* `ratCompletionUnit_pt`: the unit sends `x₀` to the zero vertex of `Tot C^•(X, x₀)`;
* `fibInclLift P`: for a principal fibration, the fibre inclusion `Ω ⟶ fibre q (q e₀)` is an
  isomorphism (`isIso_fibInclLift`);
* `Triv K S`: `K` has one component and `π_{j+1}(K, y) = 1` for `S j`, at every vertex;
  `Triv.of_isWeakEquivalence` transfers it along weak equivalences;
* `bijective_mapπ_of_fibre`: a Kan fibration whose fibre has trivial `π_{k+2}` and `π_{k+1}` is
  bijective on `π_{k+2}`;
* **`step_bijective`**: for the killing model `kq f : KE f ⟶ B` of a map `f : B ⟶ U G` with
  `G` a simplicial `ℚ`-module concentrated in degree `n + 2`, bijectivity of the unit of `KE f` on
  `π_m` (`m ≥ n + 3`) gives bijectivity of the unit of `B` on `π_m`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
  StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.Totalization SSet
  SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

/-! ### The unit at the base point -/

lemma x0p_eq {X : SSet.{u}} (x₀ : X _⦋0⦌) (p : SimplexCategoryᵒᵖ) (pt : (Δ[0] : SSet.{u}).obj p) :
    (SSet.yonedaEquiv.symm x₀).app p pt = x0p X x₀ p := by
  induction p using Opposite.rec with
  | op p =>
  rw [SSet.yonedaEquiv_symm_app, x0p,
    show stdSimplex.objEquiv pt = SimplexCategory.isTerminalZero.from p from
      SimplexCategory.isTerminalZero.hom_ext _ _]

/-- **The unit sends the base point to the zero vertex.** -/
theorem ratCompletionUnit_pt (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    (ratCompletionUnit X).app _ x₀ = (resPt (R := Qu.{u}) X x₀).totZero := by
  have h : (SSet.yonedaEquiv.symm x₀ ≫ ratCompletionUnit X :
      (Δ[0] : SSet.{u}) ⟶ Tot.obj (resPt (R := Qu.{u}) X x₀).Z) =
      (resPt (R := Qu.{u}) X x₀).totZeroMap := by
    refine (comp_totLift _ _).trans ?_
    rw [PtLin.totZeroMap]
    congr 1
    ext n p pt
    have hz := PtLin.zeroSection_app_app (resPt (R := Qu.{u}) X x₀) n.len p pt
    rw [E_zero] at hz
    refine Eq.trans ?_ hz.symm
    change (coaug AQ.{u} X n).app p ((SSet.yonedaEquiv.symm x₀).app p pt) = _
    rw [x0p_eq]
    rfl
  exact ((congrArg ((ratCompletionUnit X).app _) (Equiv.apply_symm_apply SSet.yonedaEquiv x₀)).symm.trans
    (SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm x₀) (ratCompletionUnit X)).symm).trans
      (congrArg SSet.yonedaEquiv h)

/-! ### The fibre inclusion of a principal fibration -/

section Principal

variable {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌} {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌}
  (P : PrincipalAct q e₀ Ω ω₀)

/-- The fibre inclusion as a map into the fibre. -/
def fibInclLift : Ω ⟶ (fibre q (q.app _ e₀) : SSet.{u}) :=
  liftFibre _ (fibInclAct P) (by rw [fibIncl_q, SSet.const_comp])

lemma fibInclLift_bijective (p : SimplexCategoryᵒᵖ) :
    Function.Bijective ((fibInclLift P).app p) := by
  refine ⟨fun ω ω' h => ?_, fun x => ?_⟩
  · have h1 : (fibInclAct P).app p ω = (fibInclAct P).app p ω' := congrArg Subtype.val h
    have e1 := congrArg (fun φ => φ.app p ((ω, (SSet.const e₀ : Ω ⟶ E).app p ω) : (Ω ⊗ E).obj p))
      P.dif_act
    have e2 := congrArg (fun φ => φ.app p ((ω', (SSet.const e₀ : Ω ⟶ E).app p ω') :
      (Ω ⊗ E).obj p)) P.dif_act
    change P.dif.app p ⟨((fibInclAct P).app p ω, (SSet.const e₀ : Ω ⟶ E).app p ω), _⟩ = ω at e1
    change P.dif.app p ⟨((fibInclAct P).app p ω', (SSet.const e₀ : Ω ⟶ E).app p ω'), _⟩ = ω' at e2
    refine e1.symm.trans (Eq.trans ?_ e2)
    congr 1
    exact Subtype.ext (Prod.ext h1 rfl)
  · have hx := (mem_fibre_iff _ x.1).1 x.2
    let c : E.obj p := (SSet.const e₀ : E ⟶ E).app p x.1
    have hfp : q.app p x.1 = q.app p c :=
      hx.trans (congrArg (fun φ => φ.app p x.1) (SSet.const_comp e₀ q)).symm
    let z : (FP q q).obj p := ⟨(x.1, c), hfp⟩
    have e3 := congrArg (fun φ => φ.app p z) P.act_dif
    change P.act.app p ((P.dif.app p z, c) : (Ω ⊗ E).obj p) = x.1 at e3
    exact ⟨P.dif.app p z, Subtype.ext e3⟩

instance isIso_fibInclLift : IsIso (fibInclLift P) := by
  have : ∀ p, IsIso ((fibInclLift P).app p) := fun p =>
    (isIso_iff_bijective _).2 (fibInclLift_bijective P p)
  exact NatIso.isIso_of_isIso_app _

lemma fibInclLift_pt : (fibInclLift P).app _ ω₀ = fibreBase q e₀ :=
  Subtype.ext (fibIncl_pt P)

end Principal

/-! ### Triviality of homotopy groups in a set of degrees -/

/-- `K` has one component and `π_{j+1}(K, y) = 1` at every vertex `y` for `S j`. -/
def Triv (K : SSet.{u}) [KanComplex K] (S : ℕ → Prop) : Prop :=
  Subsingleton K.π₀ ∧ ∀ j, S j → ∀ y, Subsingleton (KanCx.π K (j + 1) y)

lemma Triv.of_vertex {K : SSet.{u}} [KanComplex K] {S : ℕ → Prop} (h0 : Subsingleton K.π₀)
    (x : K _⦋0⦌) (h : ∀ j, S j → Subsingleton (KanCx.π K (j + 1) x)) : Triv K S :=
  ⟨h0, fun j hj y => subsingleton_π_of_basepoint h0 x y j (h j hj)⟩

/-- **Transfer along weak equivalences.** -/
theorem Triv.of_isWeakEquivalence {K L : SSet.{u}} [KanComplex K] [KanComplex L] {S : ℕ → Prop}
    (g : K ⟶ L) (hg : SSetW.IsWeakEquivalence g) (x : K _⦋0⦌) (h : Triv K S) : Triv L S := by
  have h0 : Subsingleton L.π₀ := by
    have := h.1
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := hg.bijective_mapπ₀.2 a
    obtain ⟨b, rfl⟩ := hg.bijective_mapπ₀.2 b
    rw [Subsingleton.elim a b]
  refine Triv.of_vertex h0 (g.app _ x) fun j hj => ?_
  have := h.2 j hj x
  exact (bijective_mapπ_of_isWeakEquivalence g hg x j).2.subsingleton

lemma Triv.of_iso {K L : SSet.{u}} [KanComplex K] [KanComplex L] {S : ℕ → Prop}
    (e : K ≅ L) (x : K _⦋0⦌) (h : Triv K S) : Triv L S :=
  h.of_isWeakEquivalence e.hom (SSetW.isWeakEquivalence_of_isIso _) x

/-! ### A Kan fibration with locally trivial fibre -/

section Fibre

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] [KanComplex E] [KanComplex B] (e : E _⦋0⦌)

/-- **A Kan fibration is bijective on `π_{k+2}` when its fibre has trivial `π_{k+2}` and
`π_{k+1}`.** -/
theorem bijective_mapπ_of_fibre (k : ℕ)
    (h2 : Subsingleton (KanCx.π (fibre p (p.app _ e) : SSet.{u}) (k + 2) (fibreBase p e)))
    (h1 : Subsingleton (KanCx.π (fibre p (p.app _ e) : SSet.{u}) (k + 1) (fibreBase p e))) :
    Function.Bijective (KanCx.mapπ p rfl : KanCx.π E (k + 2) e → KanCx.π B (k + 2) (p.app _ e)) := by
  refine ⟨?_, fun x => ?_⟩
  · refine (injective_iff_map_eq_one (KanCx.mapπHom (n := k + 1) p rfl)).2 fun z hz => ?_
    obtain ⟨y, rfl⟩ := (mapπ_p_eq_one_iff (p := p) z).1 hz
    rw [h2.elim y 1, KanCx.mapπ_one]
    try rfl
  · exact (connecting_eq_one_iff (n := k + 1) x).1 (Subsingleton.elim _ _)

end Fibre

/-! ### One killing step -/

lemma bijective_mapπ_of_eq {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (g : X ⟶ Y)
    (x : X _⦋0⦌) (m : ℕ) (h : Function.Bijective (KanCx.mapπ (n := m) g (rfl : g.app _ x = _)))
    (y : Y _⦋0⦌) (hy : g.app _ x = y) : Function.Bijective (KanCx.mapπ (n := m) g hy) := by
  subst hy
  exact h

section Step

variable (n : ℕ) {G : SimplicialObject (ModuleCat.{u} Qu.{u})}
  (hG : ∀ j, j ≠ n + 2 → Subsingleton ((moore G).homology j)) [Fibration (kPq G)]
  {B : SSet.{u}} [KanComplex B] (f : B ⟶ StableAdams.ArithmeticFractureSquare.BKCompleteness.U G) (b₀ : B _⦋0⦌)

/-- The principal structure of the killing model. -/
abbrev kP := kPrincipal f (hG0 n hG) b₀

/-- The resolution of the killing projection. -/
abbrev kQ := Tot.map (resQ Qu.{u} (kq f) (kpt n hG f b₀)).φ

instance fibration_kQ : Fibration (kQ n hG f b₀) :=
  fibration_tot_resHom (R := Qu.{u}) (kq f) rfl (kq_surjective f (hG0 n hG))

omit [KanComplex B] in
lemma triv_kFib : Triv (kFib n hG f b₀) (fun j => j ≠ n) := by
  have h0 : Subsingleton (KanCx.π (kFib n hG f b₀) 0 (fibreBase _ _)) :=
    subsingleton_π_kFib n hG f b₀ 0 (by omega)
  exact Triv.of_vertex ((Milnor.π0Equiv (fibreBase _ _)).symm.injective.subsingleton)
    (fibreBase _ _) fun j hj => subsingleton_π_kFib n hG f b₀ (j + 1) (by omega)

omit [KanComplex B] in
include hG f b₀ in
lemma triv_Ω : Triv (StableAdams.ArithmeticFractureSquare.BKCompleteness.U (ΩN G)) (fun j => j ≠ n) :=
  (triv_kFib n hG f b₀).of_iso (asIso (fibInclLift (kP n hG f b₀))).symm (fibreBase _ _)

include hG in
lemma triv_kerFib (hB0 : Subsingleton B.π₀) :
    Triv (fibre (kQ n hG f b₀) ((kQ n hG f b₀).app _ ((ratCompletionUnit (KE f)).app _
      (kpt n hG f b₀))) : SSet.{u}) (fun j => j ≠ n) := by
  let P := kP n hG f b₀
  let Ω := StableAdams.ArithmeticFractureSquare.BKCompleteness.U (ΩN G)
  let ω₀ : Ω _⦋0⦌ := zeroV (ΩN G)
  have T0 := triv_Ω n hG f b₀
  have : KanComplex (Tot.obj (resPt (R := Qu.{u}) Ω ω₀).Z) := PtLin.kanComplex_tot _
  -- `Ω ⟶ ℚ_∞ Ω`
  have T1 : Triv (Tot.obj (resPt (R := Qu.{u}) Ω ω₀).Z) (fun j => j ≠ n) :=
    T0.of_isWeakEquivalence (ratCompletionUnit Ω : Ω ⟶ Tot.obj (resPt (R := Qu.{u}) Ω ω₀).Z)
      (ratCompletionUnit_module_isWeakEquivalence (ΩN G)) ω₀
  -- the whole `C^• Ω` as a subobject of itself
  have hI : IsIso (Tot.map (subIncLin (PtLin.topSubFam (resPt (R := Qu.{u}) Ω ω₀))).φ) := by
    have := isIso_subInc_top (resPt (R := Qu.{u}) Ω ω₀)
    infer_instance
  have T2 : Triv (Tot.obj (PtLin.sub (PtLin.topSubFam (resPt (R := Qu.{u}) Ω ω₀))).Z)
      (fun j => j ≠ n) :=
    T1.of_iso (asIso (Tot.map (subIncLin (PtLin.topSubFam (resPt (R := Qu.{u}) Ω ω₀))).φ)).symm
      (resPt (R := Qu.{u}) Ω ω₀).totZero
  -- the principal fibration lemma
  have hΩ : Subsingleton Ω.π₀ := T0.1
  have hW := isWeakEquivalence_tot_fibIncl P (kq_surjective f (hG0 n hG)) hΩ
    (kE_connected n hG f b₀ hB0)
  have T3 : Triv (Tot.obj (PtLin.sub (U'0 Qu.{u} (kq f) (kpt n hG f b₀))).Z) (fun j => j ≠ n) :=
    T2.of_isWeakEquivalence _ hW (PtLin.sub (PtLin.topSubFam (resPt (R := Qu.{u}) Ω ω₀))).totZero
  -- the fibre of `Tot C^•(q)` over zero
  have T4 := T3.of_iso (PtLin.totKerIso (resQ Qu.{u} (kq f) (kpt n hG f b₀)))
    (PtLin.sub (U'0 Qu.{u} (kq f) (kpt n hG f b₀))).totZero
  have hpt : (resPt (R := Qu.{u}) B ((kq f).app _ (kpt n hG f b₀))).totZero =
      (kQ n hG f b₀).app _ ((ratCompletionUnit (KE f)).app _ (kpt n hG f b₀)) := by
    rw [ratCompletionUnit_pt]
    exact (PtLin.totZero_map _).symm
  exact T4.of_iso (fibreIsoOfEq _ hpt)
    ((PtLin.totKerIso (resQ Qu.{u} (kq f) (kpt n hG f b₀))).hom.app _
      (PtLin.sub (U'0 Qu.{u} (kq f) (kpt n hG f b₀))).totZero)

/-- **One step of the killing tower.** If the unit of the killing model `KE f` is bijective on
`π_{k+n+3}` at `e₀`, then so is the unit of `B` at `b₀`. -/
theorem step_bijective [KanComplex (ratCompletion (KE f))] [KanComplex (ratCompletion B)]
    (hB0 : Subsingleton B.π₀) (k : ℕ)
    (hE : Function.Bijective (KanCx.mapπ (ratCompletionUnit (KE f)) rfl :
      KanCx.π (KE f) (k + n + 3) (kpt n hG f b₀) → KanCx.π _ (k + n + 3) _)) :
    Function.Bijective (KanCx.mapπ (ratCompletionUnit B) rfl :
      KanCx.π B (k + n + 3) b₀ → KanCx.π _ (k + n + 3) _) := by
  have : KanComplex (Tot.obj (RCech Qu.{u} 0 (Eov (kq f) (kpt n hG f b₀))).Z) :=
    ‹KanComplex (ratCompletion (KE f))›
  have : KanComplex (Tot.obj (resPt (R := Qu.{u}) (KE f) (kpt n hG f b₀)).Z) :=
    ‹KanComplex (ratCompletion (KE f))›
  have : KanComplex (Tot.obj (resPt (R := Qu.{u}) B ((kq f).app _ (kpt n hG f b₀))).Z) :=
    ‹KanComplex (ratCompletion B)›
  let ηE : KE f ⟶ Tot.obj (RCech Qu.{u} 0 (Eov (kq f) (kpt n hG f b₀))).Z := ratCompletionUnit _
  let ηB : B ⟶ Tot.obj (resPt (R := Qu.{u}) B ((kq f).app _ (kpt n hG f b₀))).Z :=
    ratCompletionUnit B
  let Q := kQ n hG f b₀
  have hnat : kq f ≫ ηB = ηE ≫ Q := ratCompletionUnit_naturality (kq f)
  have hq := bijective_mapπ_kq n hG f b₀ k
  have T := triv_kerFib n hG f b₀ hB0
  have hQ := bijective_mapπ_of_fibre Q (ηE.app _ (kpt n hG f b₀)) (k + n + 1)
    (T.2 (k + n + 2) (by omega) _) (T.2 (k + n + 1) (by omega) _)
  have hQ' := bijective_mapπ_of_eq Q _ _ hQ _
    ((congrArg (fun φ => φ.app _ (kpt n hG f b₀)) hnat).symm)
  have hcomp : (KanCx.mapπ ηB rfl) ∘ (KanCx.mapπ (kq f) rfl :
      KanCx.π (KE f) (k + n + 3) (kpt n hG f b₀) → _) =
        (KanCx.mapπ Q ((congrArg (fun φ => φ.app _ (kpt n hG f b₀)) hnat).symm)) ∘
          (KanCx.mapπ ηE rfl) := by
    funext a
    change KanCx.mapπ ηB rfl (KanCx.mapπ (kq f) rfl a) =
      KanCx.mapπ Q _ (KanCx.mapπ ηE rfl a)
    rw [KanCx.mapπ_comp]
    exact (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr hnat _ _ a).trans (KanCx.mapπ_comp ηE Q rfl _ a).symm
  have h2 : Function.Bijective ((KanCx.mapπ ηB rfl) ∘ (KanCx.mapπ (kq f) rfl :
      KanCx.π (KE f) (k + n + 3) (kpt n hG f b₀) → _)) := by
    rw [hcomp]
    exact hQ'.comp hE
  exact (Function.Bijective.of_comp_iff _ hq).1 h2

end Step

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
