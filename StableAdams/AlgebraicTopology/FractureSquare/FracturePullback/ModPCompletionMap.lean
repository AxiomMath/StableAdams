module

public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.IntegralKillingTower
public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
public import StableAdams.AlgebraicTopology.Completion.Rational.SimplyConnected
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual `𝔽_p`-completion as a completion model

For a pointed space `X`, with `Sing X = TopCat.toSSet.obj X` and its vertex `x₀` at `X.base`:

* `XR X = |Sing X|`, based at the realized vertex, and the natural counit
  `|Sing X| ⟶ X`, a weak homotopy equivalence (`isCubicalWeakEquivalence_counit`);
* `XC p X = |completion p (Sing X)|`, the realization of the actual completion
  `Totalization.completion p (Sing X) = Tot (C^•_{A_{𝔽_p}} (Sing X))`, based at the realized unit
  vertex;
* `kappaC p X = |completionUnit p (Sing X)| : XR X ⟶ XC p X`, the realized actual unit;
* **`isPCompletionMap_kappaC`**: for simply connected `X` with finitely generated `π_{k+2}(X)`,
  `kappaC` is a `p`-completion map (`ArithmeticFracture.IsPCompletionMap`). It induces
  `π_{k+2}(XR X) ⊗ ℤ_p ≅ π_{k+2}(XC p X)` with `a ⊗ 1 ↦ kappa_* a`. The proof transports
  `pcAt_simplyConnected` through the realization comparisons `realPiMulEquiv`.
-/

open CategoryTheory Limits Opposite Simplicial TensorProduct

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.SphereDegree
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.ReducedLocalization

variable (p : ℕ) [hp : Fact p.Prime]

section Binding

variable (X : PtSp.{u})

/-- `Sing X`. -/
abbrev singX : SSet.{u} := TopCat.toSSet.obj (TopCat.of X.carrier)

/-- The vertex of `Sing X` at the basepoint. -/
abbrev sx₀ : (singX X) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm X.base

/-- `|Sing X|`, based at the realized vertex. -/
def XR : PtSp.{u} := ⟨SSet.toTop.obj (singX X), realPt (singX X) (sx₀ X)⟩

lemma kan_completion_SX : KanComplex (completion p (singX X)) :=
  kanComplex_affineCompletion (Fp.{u} p) (singX X) (sx₀ X)

/-- The unit vertex of the completion. -/
abbrev cx₀ : (completion p (singX X)) _⦋0⦌ := (completionUnit p (singX X)).app _ (sx₀ X)

/-- **`|completion p (Sing X)|`**, based at the realized unit vertex. -/
def XC : PtSp.{u} :=
  ⟨SSet.toTop.obj (completion p (singX X)),
    realPt (completion p (singX X)) (cx₀ p X)⟩

/-- **The realized actual completion unit** `|Sing X| ⟶ |completion p (Sing X)|`. -/
def kappaC : PtHom (XR X) (XC p X) :=
  letI := kan_completion_SX p X
  ⟨(SSet.toTop.map (completionUnit p (singX X))).hom,
    realMap_base (completionUnit p (singX X)) (x := sx₀ X) rfl⟩

/-! ### The hypotheses on `Sing X` -/

omit hp in
lemma sing_h0 [PathConnectedSpace X.carrier] : Subsingleton (singX X).π₀ := by
  have : Subsingleton (ZerothHomotopy X.carrier) :=
    (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
  exact (singularPiZeroEquiv (TopCat.of X.carrier)).injective.subsingleton

omit hp in
lemma sing_h1 [SimplyConnectedSpace X.carrier] (y : (singX X) _⦋0⦌) :
    Subsingleton (KanCx.π (singX X) 1 y) := by
  have : Subsingleton (HomotopyGroup (Fin 1) (TopCat.of X.carrier)
      ((sSetTopAdj.counit.app (TopCat.of X.carrier)).hom (realPt _ y))) :=
    SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
  exact (singPiMulEquiv (TopCat.of X.carrier) y 0).injective.subsingleton

omit hp in
/-- **Finite generation passes from `X` to `Sing X`.** -/
lemma sing_fg [PathConnectedSpace X.carrier]
    (hfg : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base)))
    (i : ℕ) : FGπ (singX X) (sx₀ X) i := by
  let _ := commGroupOf (singX X) (sx₀ X) (i + 1) (mul_comm_π_kan (singX X) (sx₀ X) i)
  let T := TopCat.of X.carrier
  have δ : Path (X := X.carrier) ((sSetTopAdj.counit.app T).hom (realPt _ (sx₀ X))) X.base :=
    (PathConnectedSpace.joined (X := X.carrier) _ X.base).somePath
  let e : KanCx.π (singX X) (i + 1 + 1) (sx₀ X) ≃* HomotopyGroup (Fin (i + 2)) X.carrier X.base :=
    (singPiMulEquiv T (sx₀ X) (i + 1)).trans (Serre.basepointChangeMulEquiv δ (i + 2))
  have := hfg i
  exact Module.Finite.equiv (MulEquiv.toAdditive e).symm.toIntLinearEquiv

/-! ### The completion map -/

/-- **The realized actual completion unit is a `p`-completion map** for simply connected `X`
with finitely generated `π_{k+2}(X)`. -/
theorem isPCompletionMap_kappaC [SimplyConnectedSpace X.carrier]
    (hfg : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base))) :
    IsPCompletionMap p (kappaC p X) := by
  intro k
  let _ := kan_completion_SX p X
  let _ : KanComplex ((Cp.{u} p).obj (singX X)) := kan_completion_SX p X
  have h := pcAt_simplyConnected p (singX X) (sx₀ X) (sing_h0 X) (sing_h1 X) (sing_fg X hfg) k
  let _ := commGroupOf (singX X) (sx₀ X) (k + 1) (mul_comm_π_kan (singX X) (sx₀ X) k)
  let _ := commGroupOf ((Cp.{u} p).obj (singX X)) (vC p (singX X) (sx₀ X)) (k + 1)
    (mul_comm_π_kan ((Cp.{u} p).obj (singX X)) _ k)
  let eA : Additive (KanCx.π (singX X) (k + 1 + 1) (sx₀ X)) ≃+
      Additive (HomotopyGroup (Fin (k + 2)) (XR X).carrier (XR X).base) :=
    MulEquiv.toAdditive (realPiMulEquiv (singX X) (sx₀ X) (k + 1))
  let eH : Additive (KanCx.π ((Cp.{u} p).obj (singX X)) (k + 1 + 1) (vC p (singX X) (sx₀ X))) ≃+
      Additive (HomotopyGroup (Fin (k + 2)) (XC p X).carrier (XC p X).base) :=
    MulEquiv.toAdditive (realPiMulEquiv (completion p (singX X)) (cx₀ p X) (k + 1))
  refine Zp.IsZpComp.congr (f' := (piMap (kappaC p X) k).toAddMonoidHom) h eA eH fun a => ?_
  change Additive.ofMul (HomotopyGroup.map (kappaC p X).toFun (kappaC p X).map_base
      (realPiMulEquiv (singX X) (sx₀ X) (k + 1) (Additive.toMul a))) =
    Additive.ofMul (realPiMulEquiv (completion p (singX X)) (cx₀ p X) (k + 1)
      (KanCx.mapπ (unitC p (singX X)) rfl (Additive.toMul a)))
  exact congrArg Additive.ofMul (realMap_realPi (completionUnit p (singX X)) rfl (k + 1) _)

/-! ### Simple connectivity of the models -/

omit hp in
lemma simplyConnected_XR [SimplyConnectedSpace X.carrier] :
    SimplyConnectedSpace (XR X).carrier :=
  simplyConnectedSpace_realization (sx₀ X) (sing_h0 X) (sing_h1 X _)

lemma simplyConnected_XC [SimplyConnectedSpace X.carrier] :
    SimplyConnectedSpace (XC p X).carrier := by
  let _ := kan_completion_SX p X
  let _ : KanComplex ((Cp.{u} p).obj (singX X)) := kan_completion_SX p X
  have hc := completion_conn p (singX X) (sx₀ X) 1 (sing_h0 X) fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact sing_h1 X y
  exact simplyConnectedSpace_realization (cx₀ p X) hc.1 (hc.2 0 (by omega) _)

/-! ### Functoriality -/

variable {X} {Y : PtSp.{u}} (f : PtHom X Y)

/-- `|Sing f|`. -/
def singMapPt : PtHom (XR X) (XR Y) :=
  ⟨(SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom f.toFun))).hom, by
    refine (realMap_base (TopCat.toSSet.map (TopCat.ofHom f.toFun)) (x := sx₀ X) ?_)
    exact congrArg (TopCat.toSSetObj₀Equiv (X := TopCat.of Y.carrier)).symm f.map_base⟩

/-- `|completion p (Sing f)|`. -/
def compMapPt : PtHom (XC p X) (XC p Y) :=
  letI := kan_completion_SX p X
  letI := kan_completion_SX p Y
  letI : KanComplex ((completionFunctor p).obj (singX X)) := kan_completion_SX p X
  letI : KanComplex ((completionFunctor p).obj (singX Y)) := kan_completion_SX p Y
  ⟨(SSet.toTop.map ((completionFunctor p).map (TopCat.toSSet.map (TopCat.ofHom f.toFun)))).hom, by
    refine (realMap_base ((completionFunctor p).map (TopCat.toSSet.map (TopCat.ofHom f.toFun)))
      (x := cx₀ p X) ?_)
    refine (completion_map_vertex (Fp.{u} p) _ (sx₀ X)).trans ?_
    exact congrArg ((completionUnit p (singX Y)).app _)
      (congrArg (TopCat.toSSetObj₀Equiv (X := TopCat.of Y.carrier)).symm f.map_base)⟩

/-- **The realized unit is strictly natural**. -/
theorem kappaC_natural : PtHom.comp (kappaC p Y) (singMapPt f) =
    PtHom.comp (compMapPt p f) (kappaC p X) := by
  apply PtHom.ext
  change (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom f.toFun)) ≫
      SSet.toTop.map (completionUnit p (singX Y))).hom =
    (SSet.toTop.map (completionUnit p (singX X)) ≫
      SSet.toTop.map ((completionFunctor p).map (TopCat.toSSet.map (TopCat.ofHom f.toFun)))).hom
  rw [← Functor.map_comp]
  have e := (unitAff_naturality (Fp.{u} p) (TopCat.toSSet.map (TopCat.ofHom f.toFun)))
  exact (congrArg (fun φ => (SSet.toTop.map φ).hom) e).trans
    (congrArg TopCat.Hom.hom (SSet.toTop.map_comp _ _))

end Binding


end StableAdams.ArithmeticFractureSquare.ModP
