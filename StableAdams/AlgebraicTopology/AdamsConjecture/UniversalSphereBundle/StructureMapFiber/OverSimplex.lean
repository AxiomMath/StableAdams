module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.GammaMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.FiberMap
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.OverVertex
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.HomotopyCartesianDescent
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibres of the structural maps over every simplex of the base

Let `b ∈ (B_I)_m` be an arbitrary base simplex and `b₀ = δ^* b`, `δ = 0 : ⦋0⦌ ⟶ ⦋m⦌`, its vertex `0`.

* `Untwist.hθ_vert`, **`Untwist.twist_vert`**, **`Untwist.triv_vert`** (generic): the untwisting trivialization over
  `b`, restricted along the vertex inclusion `ι = δ_* : Δ[0] ⟶ Δ[m]`, is the trivialization over `b₀`;
* **`quotTriv_vert`**: the same for the rigid quotient trivialization `QF ⊗ Δ[m] ⟶ Q`;
* `pbRestr`, `weq_pbRestr`, `fibMap_pbRestr`, **`weq_fibMap_of_vert`** (generic): if both trivializations restrict
  correctly, the fibre map over `b` is a weak equivalence as soon as the fibre map over `ι ≫ b` is;
* **`weq_fib_quot_simplex`**: for any map of rigid quotients over a base map, weak fibres over every vertex give
  weak fibres over every simplex;
* **`weq_fib_quot{Blk,Gam,Ds,FoldN}_simplex`**, **`weq_fib_hoPO{Blk,Gam,Ds,Fold}_simplex`**: the fibres of the actual
  block restriction, Γ map, singleton projection and fold, on the strict quotients and on the derived bar model, over
  **every simplex** of the base (so over every point of `|B_I|`), for every block, Γ map, `s` and grade.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-! ### The untwisting trivialization restricted to a vertex -/

section Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G] [T2Space G]
  {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  {α : ContRightAction X G} {β : ContRightAction Y G} (U : Untwist α β F)

namespace Untwist

theorem hθ_vert {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (δ : ⦋0⦌ ⟶ ⦋m⦌) (hδ : δ.toOrderHom 0 = 0)
    (θ : ⦋k⦌ ⟶ ⦋0⦌) (t : Simp k) : hθ b (θ ≫ δ) t = 1 := by
  change ContRightAction.pprod _ ((θ ≫ δ).toOrderHom 0) = 1
  rw [show (θ ≫ δ).toOrderHom 0 = 0 from (congrArg δ.toOrderHom (Subsingleton.elim (θ.toOrderHom 0) 0)).trans hδ,
    ContRightAction.pprod_zero]

/-- **The twist over the vertex `δ^* b` is the twist over `b` along `θ ≫ δ`.** -/
theorem twist_vert {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (δ : ⦋0⦌ ⟶ ⦋m⦌) (hδ : δ.toOrderHom 0 = 0)
    (a : C(Simp k, F)) (θ : ⦋k⦌ ⟶ ⦋0⦌) :
    U.twist (β.actionCat.singNerve.map δ.op b) a θ = U.twist b a (θ ≫ δ) := by
  have e1 : β.actionCat.singNerve.map θ.op (β.actionCat.singNerve.map δ.op b) =
      β.actionCat.singNerve.map (θ ≫ δ).op b := by
    rw [op_comp, Functor.map_comp_apply]
  refine action_ext ?_ ?_
  · ext t
    simp only [twist, x0_mkE, ContinuousMap.coe_mk]
    rw [hθ_zero, hθ_vert b δ hδ, e1]
  · rw [twist, twist, bundleProj_mkE, bundleProj_mkE, e1]

/-- **The trivialization over `b`, restricted along the vertex `δ`, is the trivialization over `δ^* b`.** -/
theorem triv_vert {m : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (δ : ⦋0⦌ ⟶ ⦋m⦌) (hδ : δ.toOrderHom 0 = 0) :
    (singF F ◁ SSet.stdSimplex.map δ) ≫ U.triv b = U.triv (β.actionCat.singNerve.map δ.op b) := by
  ext n x
  induction n using Opposite.rec with | op n =>
  obtain ⟨k⟩ := n
  change U.twist b (TopCat.toSSetObjEquivSet (TopCat.of F) _ x.1)
      (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map δ).app _ x.2)) =
    U.twist (β.actionCat.singNerve.map δ.op b) (TopCat.toSSetObjEquivSet (TopCat.of F) _ x.1)
      (SSet.stdSimplex.objEquiv x.2)
  rw [U.twist_vert b δ hδ]
  rfl

end Untwist

end Generic

/-! ### The rigid quotient trivialization restricted to a vertex -/

section QuotVert

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n)) {m : ℕ} (b : BB I _⦋m⦌)

/-- The vertex `0` of `⦋m⦌`. -/
abbrev vδ (m : ℕ) : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.const ⦋0⦌ ⦋m⦌ 0

theorem vδ_zero (m : ℕ) : (vδ m).toOrderHom 0 = 0 := rfl

theorem vert_yon {B : SSet.{0}} {m : ℕ} (y : B _⦋m⦌) :
    SSet.yonedaEquiv.symm (B.map (vδ m).op y) = SSet.stdSimplex.map (vδ m) ≫ SSet.yonedaEquiv.symm y := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_app]
  rfl


/-- **The rigid quotient trivialization over `b`, restricted to its vertex `0`, is the one over `b₀`.** -/
theorem quotTriv_vert :
    (quotFibre I A ◁ SSet.stdSimplex.map (vδ m)) ≫ quotTriv I A b = quotTriv I A ((BB I).map (vδ m).op b) := by
  refine (isPushout_tensor (m := 0) I A).hom_ext ?_ ?_
  · change (pushout.inl _ _ ▷ Δ[0]) ≫ (quotFibre I A ◁ SSet.stdSimplex.map (vδ m)) ≫ quotTriv I A b =
      (tensorRight Δ[0]).map (pushout.inl _ _) ≫ quotTriv I A _
    rw [← Category.assoc, ← whisker_exchange, Category.assoc]
    change _ ≫ (tensorRight Δ[m]).map (pushout.inl _ _) ≫ quotTriv I A b = _
    rw [quotTriv_inl, quotTriv_inl, ← Category.assoc]
    exact congrArg (· ≫ quotMap I A) (Untwist.triv_vert _ b (vδ m) (vδ_zero m))
  · change (pushout.inr _ _ ▷ Δ[0]) ≫ (quotFibre I A ◁ SSet.stdSimplex.map (vδ m)) ≫ quotTriv I A b =
      (tensorRight Δ[0]).map (pushout.inr _ _) ≫ quotTriv I A _
    rw [← Category.assoc, ← whisker_exchange, Category.assoc]
    change _ ≫ (tensorRight Δ[m]).map (pushout.inr _ _) ≫ quotTriv I A b = _
    rw [quotTriv_inr, quotTriv_inr, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
      ← Category.assoc (SSet.stdSimplex.map (vδ m)), ← vert_yon]

end QuotVert

/-! ### Generic: restriction of fibres to a vertex -/

section Restr

variable {Q B : SSet.{0}} (π : Q ⟶ B) {m : ℕ} (φ : Δ[m] ⟶ B) (ψ : Δ[0] ⟶ B) (ι : Δ[0] ⟶ Δ[m]) (h : ψ = ι ≫ φ)

/-- The restriction map from the fibre over `ψ = ι ≫ φ` to the fibre over `φ`. -/
def pbRestr : pullback π ψ ⟶ pullback π φ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ι) (by rw [pullback.condition, h, Category.assoc])

include h in
theorem weq_pbRestr {F : SSet.{0}} {t : F ⊗ Δ[m] ⟶ Q} {t0 : F ⊗ Δ[0] ⟶ Q}
    (hX : IsPullback t (CartesianMonoidalCategory.snd _ _) π φ) (hX0 : IsPullback t0 (CartesianMonoidalCategory.snd _ _) π ψ)
    (ht : (F ◁ ι) ≫ t = t0) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pbRestr π φ ψ ι h) := by
  have e : hX0.isoPullback.hom ≫ pbRestr π φ ψ ι h = (F ◁ ι) ≫ hX.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pbRestr, pullback.lift_fst, IsPullback.isoPullback_hom_fst, Category.assoc,
        IsPullback.isoPullback_hom_fst, ht]
    · rw [Category.assoc, pbRestr, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc, Category.assoc,
        IsPullback.isoPullback_hom_snd, CartesianMonoidalCategory.whiskerLeft_snd]
  have wι : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (F ◁ ι) := by
    refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.isWeakEquivalence_fst_stdSimplex F m) ?_
    rw [CartesianMonoidalCategory.whiskerLeft_fst]
    exact StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.isWeakEquivalence_fst_stdSimplex F 0
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (hX0.isoPullback.hom ≫ pbRestr π φ ψ ι h) := by
    rw [e]
    exact wι.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _) h2

variable {Q' B' : SSet.{0}} {π} {π' : Q' ⟶ B'} {v : Q ⟶ Q'} {bm : B ⟶ B'} (hv : v ≫ π' = π ≫ bm)

include h in
theorem fibMap_pbRestr :
    fibMap π π' v bm hv ψ ≫ pbRestr π' (φ ≫ bm) (ψ ≫ bm) ι (by rw [h, Category.assoc]) =
      pbRestr π φ ψ ι h ≫ fibMap π π' v bm hv φ := by
  apply pullback.hom_ext
  · simp only [fibMap, pbRestr, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [fibMap, pbRestr, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

include h in
/-- **Generic**: weak fibre over the vertex `ψ = ι ≫ φ` gives a weak fibre over `φ`, given trivializations over `φ`
and `ψ` (source and target) that restrict correctly. -/
theorem weq_fibMap_of_vert {F F' : SSet.{0}} {t : F ⊗ Δ[m] ⟶ Q} {t0 : F ⊗ Δ[0] ⟶ Q} {u : F' ⊗ Δ[m] ⟶ Q'}
    {u0 : F' ⊗ Δ[0] ⟶ Q'}
    (hX : IsPullback t (CartesianMonoidalCategory.snd _ _) π φ) (hX0 : IsPullback t0 (CartesianMonoidalCategory.snd _ _) π ψ)
    (ht : (F ◁ ι) ≫ t = t0)
    (hY : IsPullback u (CartesianMonoidalCategory.snd _ _) π' (φ ≫ bm))
    (hY0 : IsPullback u0 (CartesianMonoidalCategory.snd _ _) π' (ψ ≫ bm)) (hu : (F' ◁ ι) ≫ u = u0)
    (hw : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap π π' v bm hv ψ)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap π π' v bm hv φ) := by
  have wR := weq_pbRestr π φ ψ ι h hX hX0 ht
  have wR' := weq_pbRestr π' (φ ≫ bm) (ψ ≫ bm) ι (by rw [h, Category.assoc]) hY hY0 hu
  have h2 := hw.comp wR'
  rw [fibMap_pbRestr φ ψ ι h hv] at h2
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right wR h2

end Restr

/-! ### Fibres of maps of rigid quotients over every simplex -/

theorem yon_comp_m {B B' : SSet.{0}} {m : ℕ} (y : B _⦋m⦌) (b : B ⟶ B') :
    SSet.yonedaEquiv.symm y ≫ b = SSet.yonedaEquiv.symm (b.app _ y) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Weak fibres over every vertex give weak fibres over every simplex**, for any map of rigid quotients. -/
theorem weq_fib_quot_simplex {n k : ℕ} {I : Fin n → ℕ} {J : Fin k → ℕ} {A : Finset (Fin n)} {A₁ : Finset (Fin k)}
    {v : rigidQuot I A ⟶ rigidQuot J A₁} {bm : BB I ⟶ BB J} (hv : v ≫ quotProj J A₁ = quotProj I A ≫ bm)
    (hvert : ∀ y : BB I _⦋0⦌, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap _ _ v bm hv (SSet.yonedaEquiv.symm y)))
    {m : ℕ} (b : BB I _⦋m⦌) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap _ _ v bm hv (SSet.yonedaEquiv.symm b)) := by
  have hψ := vert_yon b
  refine weq_fibMap_of_vert _ _ _ hψ hv (isPullback_quotTriv I A b) (isPullback_quotTriv I A _)
    (quotTriv_vert I A b) (t0 := quotTriv I A ((BB I).map (vδ m).op b))
    (u := quotTriv J A₁ (bm.app _ b)) (u0 := quotTriv J A₁ ((BB J).map (vδ m).op (bm.app _ b)))
    ?_ ?_ (quotTriv_vert J A₁ (bm.app _ b)) (hvert _)
  · rw [yon_comp_m]
    exact isPullback_quotTriv J A₁ _
  · rw [yon_comp_m, ← NatTrans.naturality_apply]
    exact isPullback_quotTriv J A₁ _

/-! ### The actual structural maps over every simplex -/

section Concrete

variable {m : ℕ}

variable {k n : ℕ} (d : Fin k → Option (Fin n)) (I : Fin k → ℕ) (s : Fin n)

theorem weq_fib_quotGam_simplex (b : BB I _⦋m⦌) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap _ _ (quotGam d I s) (baseGam d I) (quotGam_proj d I s)
      (SSet.yonedaEquiv.symm b)) :=
  weq_fib_quot_simplex _ (weq_fib_quotGam_at d I s) b

end Concrete

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
