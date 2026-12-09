module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.SimplicialMonoidBar
public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.HomotopyFiber
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.AssociativeNaturality
import StableAdams.AlgebraicTopology.SerreSpectralSequence.AcyclicFiber.Transfer
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level one of `∇` of a special Γ-space is the classifying space of a strict simplicial monoid

Universe `1` with canonical lifted integral coefficients. For a special Γ-space `B` (rectification `AB B`, `WB B`, `chiB`, `bLs`):

* `sMonMap h`: the map of strict simplicial monoids induced by an algebra map; **`phi_natural`**;
* **`bRs B : diag circRes (WB B) ⟶ B(sMon (AB B))`**, `weak_bRs`: the right leg of the zigzag
  `∇(B)₁ ←bLs– diag circRes (WB B) –bRs→ B(sMon (AB B))`, both legs weak (`bLs_weak`);
* `bRs_natural`: for `f : A ⟶ B`, `bRs` carries `diag circRes (WB f)` to `bMap (sMonMap (ABmap f))`;
* **`tAcyclic_hofib_nablaOne_of_bMap`**: for a map `f : A ⟶ B` of special Γ-spaces, if every homotopy fibre of
  `|bMap (sMonMap (ABmap f))| : |B(sMon (AB A))| → |B(sMon (AB B))|` is integrally acyclic, then so is every homotopy
  fibre of `|∇(f)₁| : |∇(A)₁| → |∇(B)₁|`;
* **`tAcyclic_hofib_nablaOne`**: the same conclusion from the McDuff–Segal hypotheses on the strict monoid
  map `sMonMap (ABmap f)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.McDuffSegalGroupCompletion.RectifiedBar

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag
  StableAdams.McDuffSegalGroupCompletion.ActionBar StableAdams.McDuffSegalGroupCompletion.Hofib
  StableAdams.McDuffSegalGroupCompletion.IntegralBar

/-! ### Functoriality in algebra maps -/

variable {C C' : Tmonad.{1}.Algebra} (h : C ⟶ C')

/-- **The map of strict simplicial monoids** induced by an algebra map. -/
def sMonMap : sMon C ⟶ sMon C' where
  app k := MonCat.ofHom
    { toFun := fun a => (h.f.app k).toFun a
      map_one' := (h.f.app k).map_point
      map_mul' := fun a b => UniverseGeneralGammaRectification.mul_hom (C := C) h (k := k) b a }
  naturality k k' θ := by
    ext a
    exact congrArg (fun φ => Pointed.Hom.toFun φ a) (h.f.naturality θ)

/-- **The comparison of bars is natural in algebra maps.** -/
theorem phi_natural :
    circResMap (powerDiagram.map h) ≫ phi C' = phi C ≫ ActionBar.barMap (pointHom (sMonMap h)) := by
  ext ⟨⟨p⟩⟩ ⟨⟨q⟩⟩ z
  apply toData_injective (pointAct (sMon C')) (n := op ⦋q⦌) (p := p)
  erw [toData_phiRow]
  change _ = (fun i => (sMonMap h).app (op ⦋q⦌) ((toData (pointAct (sMon C)) (n := op ⦋q⦌) (p := p)
    ((phiRow C p).app (op ⦋q⦌) z)).1 i), PUnit.unit)
  erw [toData_phiRow]
  rfl

/-! ### The right leg -/

variable (B : GammaSpace.{1})

/-- **The right leg** `diag circRes (WB B) → B(sMon (AB B))`. -/
def bRs : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (circRes (WB B)) ⟶
    StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB (pointAct (sMon (AB B)))) :=
  StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (circResMap (chiB B)) ≫ (diagPhi (AB B)).hom

theorem weak_bRs (hB : B.IsSpecial) : SSetW.IsWeakEquivalence (bRs B) :=
  (diag_circRes_weak _ (Rect.chi_weak (XB B) ((isSpecialPi_XB_iff B).2 hB))).comp
    (SSetW.isWeakEquivalence_of_isIso (diagPhi (AB B)).hom)

variable {A B} (f : A ⟶ B)

theorem bRs_natural :
    StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (circResMap (WBmap f)) ≫ bRs B =
      bRs A ≫ bMap (sMonMap (ABmap f)) := by
  have e : circResMap (WBmap f) ≫ circResMap (chiB B) = circResMap (chiB A) ≫
      circResMap (powerDiagram.map (ABmap f)) :=
    congrArg circResFunctor.map (chiB_natural f)
  have e2 := congrArg StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (phi_natural (ABmap f))
  simp only [Functor.map_comp] at e2
  unfold bRs diagPhi
  simp only [Functor.mapIso_hom, asIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc, e2, Category.assoc]

/-! ### Homotopy fibres of `∇(f)₁` -/

/-- **Acyclic homotopy fibres of `|∇(f)₁|` from those of the strict classifying-space map.** -/
theorem tAcyclic_hofib_nablaOne_of_bMap (hA : A.IsSpecial) (hB : B.IsSpecial)
    (hM : ∀ x : SSet.toTop.obj (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB (pointAct (sMon (AB A))))),
      TAcyclic (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop
        (StableAdams.McDuffSegalGroupCompletion.FibreAcyclic.endpointTop (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (bMap (sMonMap (ABmap f)))))
        (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (bMap (sMonMap (ABmap f))) x)))
    (x : SSet.toTop.obj (PtSSet.toSSet.obj (A.nablaLevel 1))) :
    TAcyclic (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop
      (StableAdams.McDuffSegalGroupCompletion.FibreAcyclic.endpointTop (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f 1))))
      (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f 1)) x)) := by
  have : PathConnectedSpace (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel 1))) :=
    StableAdams.ConnectiveComplexKTheory.GammaConnectivity.pathConnectedSpace_nablaLevel B 0
  have hW : ∀ y, TAcyclic (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop
      (StableAdams.McDuffSegalGroupCompletion.FibreAcyclic.endpointTop (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (circResMap (WBmap f)))))
      (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (circResMap (WBmap f))) y)) :=
    tAcyclic_hofib_back _ _ _ _ (bRs_natural f) (weak_bRs A hA) (weak_bRs B hB) hM
  exact tAcyclic_hofib_fwd _ _ _ _ (bLs_natural f) (bLs_weak A) (bLs_weak B) hW x

/-- **McDuff–Segal for special Γ-spaces at level one.** For a map `f : A ⟶ B` of special Γ-spaces, let
`φ = sMonMap (ABmap f) : sMon (AB A) → sMon (AB B)` be the induced map of strict simplicial monoids. If left
translations of the target by vertices are weak, right translation by `φ ℓ` is an integral quasi-isomorphism, and
`H_*(φ)` is the localization at right translation by `ℓ`, then every homotopy fibre of `|∇(f)₁|` is integrally
acyclic. -/
theorem tAcyclic_hofib_nablaOne (hA : A.IsSpecial) (hB : B.IsSpecial) (ℓ : (sMon (AB A)).obj (op ⦋0⦌))
    (hLG : ∀ c : (sMon (AB B)).obj (op ⦋0⦌), SSetW.IsWeakEquivalence (lTr (𝟙 (sMon (AB B))) c))
    (hq : QuasiIso (SSet.chainComplexMap (rTrVia (sMonMap (ABmap f)) ℓ).g liftedIntegerCoefficient))
    (ha : ∀ q (y : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj (sMon (AB B) ⋙ forget MonCat))), ∃ k,
      ∃ x : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj (sMon (AB A) ⋙ forget MonCat)),
      (⇑(SSet.homologyMap (rTrVia (sMonMap (ABmap f)) ℓ).g liftedIntegerCoefficient q))^[k] y =
        SSet.homologyMap (kVia (sMonMap (ABmap f))).g liftedIntegerCoefficient q x)
    (hb : ∀ q (x x' : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj (sMon (AB A) ⋙ forget MonCat))),
      SSet.homologyMap (kVia (sMonMap (ABmap f))).g liftedIntegerCoefficient q x = SSet.homologyMap (kVia (sMonMap (ABmap f))).g liftedIntegerCoefficient q x' →
      ∃ k, (⇑(SSet.homologyMap (rTr ℓ).g liftedIntegerCoefficient q))^[k] x = (⇑(SSet.homologyMap (rTr ℓ).g liftedIntegerCoefficient q))^[k] x')
    (x : SSet.toTop.obj (PtSSet.toSSet.obj (A.nablaLevel 1))) :
    TAcyclic (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop
      (StableAdams.McDuffSegalGroupCompletion.FibreAcyclic.endpointTop (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f 1))))
      (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f 1)) x)) :=
  tAcyclic_hofib_nablaOne_of_bMap f hA hB (tAcyclic_hofib_bMap (sMonMap (ABmap f)) ℓ hLG hq ha hb) x

end StableAdams.McDuffSegalGroupCompletion.RectifiedBar
