module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerveRowCollapse
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingSubspacePushout
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual `z` is a levelwise homotopy equivalence on the rigid diagonal nerves

In every fixed simplicial degree `s`, the analytic points of `E¹_s` are `∗ ⊔ ℂ ⊔ (SurjLab × ℂ^×)`
and those of `S_s` are `∗ ⊔ ∗ ⊔ (SurjLab × ℂ^×)`; `z` contracts the summand `ℂ` and is the identity on
the rest. Hence:

* `HomotopyEquiv.sumCongr`: homotopy equivalences of disjoint sums (generic support);
* `zComplHE s : DCompl 1 s ≃ₕ SCompl s`, with forward map the actual complement collapse `zCompl`;
* `isWeak_zPowPt`: `P(z^{m+1})_s` is a weak homotopy equivalence; `isWeak_fX_app`: every
  `P((sphereZHom specC).fX n)_s` is, including rank `0`;
* **`isWeak_homDiag_app`**: for every grading `J`, rigid subset `S` and degree `s`, the analytic point map
  of the actual rigid nerve map `homDiag (sphereZHom specC) J S` (the map of `homL`) in degree `s` is a
  weak homotopy equivalence — the input of the levelwise invariance theorem.
-/

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

open StableAdams.SimplicialSpaceRealization GradedPermCat

/-! ### Sums of homotopy equivalences (generic support) -/

section sum

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- The sum of two continuous maps. -/
def sumMapC (f : C(X, Y)) (g : C(Z, W)) : C(X ⊕ Z, Y ⊕ W) := ⟨Sum.map f g, f.continuous.sumMap g.continuous⟩

/-- The sum of two homotopies. -/
def homotopySum {f₀ f₁ : C(X, Y)} {g₀ g₁ : C(Z, W)} (F : ContinuousMap.Homotopy f₀ f₁)
    (G : ContinuousMap.Homotopy g₀ g₁) : ContinuousMap.Homotopy (sumMapC f₀ g₀) (sumMapC f₁ g₁) where
  toFun p := Sum.map (fun a => F (p.1, a)) (fun b => G (p.1, b)) p.2
  continuous_toFun := by
    have h : (fun p : I × (X ⊕ Z) => Sum.map (fun a => F (p.1, a)) (fun b => G (p.1, b)) p.2) =
        Sum.map (fun q : I × X => F q) (fun q : I × Z => G q) ∘ Homeomorph.prodSumDistrib := by
      funext p; rcases p with ⟨t, a | b⟩ <;> rfl
    rw [h]
    exact (F.continuous.sumMap G.continuous).comp Homeomorph.prodSumDistrib.continuous
  map_zero_left x := by rcases x with a | b <;> simp [sumMapC]
  map_one_left x := by rcases x with a | b <;> simp [sumMapC]

lemma sumMapC_comp {X' Z' : Type*} [TopologicalSpace X'] [TopologicalSpace Z'] (f : C(X, Y)) (g : C(Z, W))
    (f' : C(Y, X')) (g' : C(W, Z')) : (sumMapC f' g').comp (sumMapC f g) = sumMapC (f'.comp f) (g'.comp g) := by
  ext x; rcases x with a | b <;> rfl

lemma sumMapC_id : sumMapC (ContinuousMap.id X) (ContinuousMap.id Z) = ContinuousMap.id _ := by
  ext x; rcases x with a | b <;> rfl

/-- **Homotopy equivalences of disjoint sums.** -/
def HomotopyEquiv.sumCongr (h₁ : ContinuousMap.HomotopyEquiv X Y) (h₂ : ContinuousMap.HomotopyEquiv Z W) :
    ContinuousMap.HomotopyEquiv (X ⊕ Z) (Y ⊕ W) where
  toFun := sumMapC h₁.toFun h₂.toFun
  invFun := sumMapC h₁.invFun h₂.invFun
  left_inv := by
    rw [sumMapC_comp, ← sumMapC_id]
    exact ⟨homotopySum h₁.left_inv.some h₂.left_inv.some⟩
  right_inv := by
    rw [sumMapC_comp, ← sumMapC_id]
    exact ⟨homotopySum h₁.right_inv.some h₂.right_inv.some⟩

end sum

/-! ### The complement collapse -/

/-- **The complement collapse is a homotopy equivalence**: it contracts `ℂ` and fixes the mixed part. -/
def zComplHE (s : SimplexCategory) : ContinuousMap.HomotopyEquiv (DCompl 1 s) (SCompl s) :=
  HomotopyEquiv.sumCongr (ContractibleSpace.hequiv_unit (Fin 1 → ℂ)).some (ContinuousMap.HomotopyEquiv.refl _)

lemma zComplHE_apply (s : SimplexCategory) (c : DCompl 1 s) : (zComplHE s).toFun c = zCompl c := by
  rcases c with a | q
  · show Sum.inl _ = Sum.inl ()
    rfl
  · rfl

/-- **`P(z^{m+1})` in degree `s` is a weak homotopy equivalence.** -/
theorem isWeak_zPowPt (m : ℕ) (s : SimplexCategory) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((SimpOver.ptSimpMap (zigzagZ SpecC (m + 1))).app (op s)).hom := by
  let φ := (HomotopyEquiv.sumCongr (ContinuousMap.HomotopyEquiv.refl Unit)
    (ContinuousMap.HomotopyEquiv.piCongrRight fun _ : Fin (m + 1) => zComplHE s)).toFun
  refine isWeak_of_homeo_square (EPowHomeo s m).symm (SPowHomeo s m).symm (φ := φ) (fun c => ?_)
    (isWeak_of_homotopyEquiv _)
  obtain ⟨h1, h2⟩ := zPowPt_coord s m
  rw [Homeomorph.eq_symm_apply]
  rcases c with ⟨⟩ | y
  · exact h1
  · refine (h2 y).trans ?_
    show _ = Sum.inr ((ContinuousMap.HomotopyEquiv.piCongrRight fun _ : Fin (m + 1) => zComplHE s).toFun y)
    congr 1
    funext j
    exact (zComplHE_apply s (y j)).symm

/-- **Every `P((sphereZHom specC).fX n)` is a levelwise weak homotopy equivalence**, rank `0` included. -/
theorem isWeak_fX_app (n : ℕ) (s : SimplexCategoryᵒᵖ) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((Functor.whiskerRight ((sphereZHom SpecC).fX n) ptFunctor).app s).hom := by
  cases n
  case succ m => exact isWeak_zPowPt m s.unop
  case zero =>
    have h1 : Subsingleton ((anSO (PEN.X 0)).obj s) :=
      ⟨fun a b => (TopCat.homeoOfIso ((enIso 0).app s)).injective
        ((subsingleton_DPt_of_isEmpty (U := fun _ : Fin 0 => Upunct 1) (A := fun _ => Fin 1 → ℂ) s.unop).elim _ _)⟩
    have h2 : Subsingleton ((anSO (PSN.X 0)).obj s) :=
      ⟨fun a b => (TopCat.homeoOfIso ((snIso 0).app s)).injective
        ((subsingleton_DPt_of_isEmpty (U := fun _ : Fin 0 => Upunct 1) (A := fun _ => Unit) s.unop).elim _ _)⟩
    let p : (anSO (PEN.X 0)).obj s := PEN.ptAn 0 s
    have e : ((Functor.whiskerRight ((sphereZHom SpecC).fX 0) ptFunctor).app s).hom =
        (homeoOfSubsingleton p (((Functor.whiskerRight ((sphereZHom SpecC).fX 0) ptFunctor).app s) p) : C(_, _)) :=
      ContinuousMap.ext fun _ => Subsingleton.elim _ _
    rw [e]
    exact isWeak_of_homeomorph _

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- Row `r` of `z`, degree `s`, is a weak homotopy equivalence. -/
theorem isWeak_rowZ_app (r : ℕ) (s : SimplexCategoryᵒᵖ) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((Functor.whiskerRight (rowZ J S r) ptFunctor).app s).hom := by
  refine isWeak_of_homeo_square (BlockPres.rowPtHomeo (P := PEN) J S r s).symm (BlockPres.rowPtHomeo (P := PSN) J S r s).symm
    (φ := (ContinuousMap.id _).prodMap (ContinuousMap.piMap fun k =>
      ((Functor.whiskerRight ((sphereZHom SpecC).fX (BlockPres.rS J S k)) ptFunctor).app s).hom))
    (fun c => ?_) (isWeak_prodMap StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id
      (isWeak_piMap _ fun k => isWeak_fX_app _ s))
  apply (BlockPres.rowPtHomeo (P := PSN) J S r s).injective
  have hy := (BlockPres.rowPtHomeo (P := PEN) J S r s).apply_symm_apply c
  refine (rowPtHomeo_rowZ J S r s _).trans (Eq.trans ?_ ((BlockPres.rowPtHomeo (P := PSN) J S r s).apply_symm_apply _).symm)
  refine Prod.ext ?_ (funext fun k => ?_)
  · show ((BlockPres.rowPtHomeo (P := PEN) J S r s) ((BlockPres.rowPtHomeo (P := PEN) J S r s).symm c)).1 = c.1
    exact congrArg Prod.fst hy
  · show ((Functor.whiskerRight ((sphereZHom SpecC).fX (BlockPres.rS J S k)) ptFunctor).app s)
        (((BlockPres.rowPtHomeo (P := PEN) J S r s) ((BlockPres.rowPtHomeo (P := PEN) J S r s).symm c)).2 k) =
      ((Functor.whiskerRight ((sphereZHom SpecC).fX (BlockPres.rS J S k)) ptFunctor).app s) (c.2 k)
    exact congrArg _ (congrFun (congrArg Prod.snd hy) k)

/-- **The actual rigid nerve map of `z` is a levelwise weak homotopy equivalence** on analytic points,
for every grading, every rigid subset and every degree. -/
theorem isWeak_homDiag_app (s : SimplexCategoryᵒᵖ) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      ((Functor.whiskerRight (homDiag (sphereZHom SpecC) J S) ptFunctor).app s).hom :=
  isWeak_rowZ_app J S s.unop.len s

end

end StableAdams.AlgebraicPermutativeCategories
