module

public import StableAdams.AlgebraicTopology.Completion.UniverseLift.MonadResolution
public import Mathlib.Algebra.Module.ULift
public import Mathlib.GroupTheory.GroupAction.Ring
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.AffineMonad
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The universe-and-coefficient comparison of the affine monads

For a commutative ring `R : Type u`, the comparison `λ : ULift (A_R X) ⟶ A_{ULift R} (ULift X)`,
`Σ aₓ [x] ↦ Σ ↑aₓ [↑x]`, is a comparison of monads along `uliftFunctor` (`affineCompare`): it is natural and
respects units and multiplications. It is a bijection (`isIso_affineLam`). Degreewise it gives a comparison of
the simplicial affine monads along `SSet.uliftFunctor` (`MonadCompare.postcomp`, `sAffineCompare`), and hence
an **isomorphism of Bousfield–Kan resolutions**
`ulift ∘ resolution_{A_{ZMod p}} X ≅ resolution_{A_{F_p}} (ulift X)` (`resUlift`, `isIso_resUlift`),
natural in `X` (`resUlift_natural`) and compatible with the coaugmentations (`coaug_resUlift`).
Here `F_p = ULift (ZMod p)` is the coefficient ring of
the canonical completion `completion p` (`Fp`, `Ap`), and `ZMod p` that of the literal completion
`completion₀ p` used in the paper's Γ-space models.
-/

open CategoryTheory Finsupp

noncomputable section

universe w v u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

open StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution

/-! ### Lifting along `Monad.postcomp` -/

namespace MonadCompare

variable {C : Type*} [Category C] {D : Type*} [Category D] {E : Type*} [Category E]
  {F : C ⥤ D} {T : Monad C} {T' : Monad D}

/-- **A comparison of monads acts degreewise** on diagrams `E ⥤ _`. -/
def postcomp (M : MonadCompare F T T') :
    MonadCompare ((Functor.whiskeringRight E C D).obj F) (Affine.Monad.postcomp T) (Affine.Monad.postcomp T') where
  lam S := { app := fun e => M.lam (S.obj e), naturality := fun _ _ g => (M.nat (S.map g)) }
  nat φ := NatTrans.ext (funext fun e => M.nat (φ.app e))
  eta S := NatTrans.ext (funext fun e => M.eta (S.obj e))
  mu S := NatTrans.ext (funext fun e => M.mu (S.obj e))

theorem postcomp_lam_app (M : MonadCompare F T T') (S : E ⥤ C) (e : E) :
    ((postcomp (E := E) M).lam S).app e = M.lam (S.obj e) := rfl

end MonadCompare

/-! ### The affine comparison -/

variable (R : Type u) [CommRing R]

/-- `Σ aₓ [x] ↦ Σ ↑aₓ [↑x]` on finitely supported functions. -/
def liftFs {X : Type u} (b : X →₀ R) : ULift.{v} X →₀ ULift.{v} R :=
  (b.mapDomain ULift.up).mapRange ULift.up rfl

variable {R}

theorem liftFs_single {X : Type u} (x : X) (c : R) :
    liftFs.{v} R (single x c) = single (ULift.up x) (ULift.up c) := by
  simp [liftFs, mapDomain_single, mapRange_single]

theorem liftFs_add {X : Type u} (b b' : X →₀ R) :
    liftFs.{v} R (b + b') = liftFs.{v} R b + liftFs.{v} R b' := by
  simp only [liftFs, mapDomain_add]
  exact mapRange_add (fun _ _ => rfl) _ _

theorem liftFs_zero {X : Type u} : liftFs.{v} R (0 : X →₀ R) = 0 := by
  simp [liftFs]

theorem aug_liftFs {X : Type u} (b : X →₀ R) : aug (ULift.{v} R) (liftFs.{v} R b) = ULift.up (aug R b) := by
  induction b using Finsupp.induction_linear with
  | zero => rw [liftFs_zero]; simp [aug]; rfl
  | add b b' hb hb' => rw [liftFs_add, aug_add, aug_add, hb, hb']; rfl
  | single x c => rw [liftFs_single, aug_single, aug_single]

theorem liftFs_smul {X : Type u} (c : R) (b : X →₀ R) :
    liftFs.{v} R (c • b) = (ULift.up.{v} c : ULift.{v} R) • liftFs.{v} R b := by
  induction b using Finsupp.induction_linear with
  | zero => rw [smul_zero, liftFs_zero, smul_zero]
  | add b b' hb hb' => rw [smul_add, liftFs_add, liftFs_add, hb, hb', smul_add]
  | single x d => rw [smul_single, liftFs_single, liftFs_single, smul_single]; rfl

theorem liftFs_mapDomain {X Y : Type u} (φ : X → Y) (b : X →₀ R) :
    liftFs.{v} R (mapDomain φ b) = mapDomain (fun x : ULift.{v} X => ULift.up (φ x.down)) (liftFs.{v} R b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp [liftFs_zero]
  | add b b' hb hb' => rw [mapDomain_add, liftFs_add, liftFs_add, hb, hb', mapDomain_add]
  | single x c => rw [mapDomain_single, liftFs_single, liftFs_single, mapDomain_single]

variable (R)

/-- **The comparison** `ULift (A_R X) ⟶ A_{ULift R} (ULift X)`. -/
def affineLamFun (X : Type u) (a : ULift.{v} (A R X)) : A (ULift.{v} R) (ULift.{v} X) :=
  ⟨liftFs.{v} R a.down.1, by rw [aug_liftFs, a.down.2]; rfl⟩

variable {R}

theorem liftFs_flat {X : Type u} (w : A R X →₀ R) :
    liftFs.{v} R (flat w) = flat (mapDomain (affineLamFun.{v} R X) (liftFs.{v} R w)) := by
  induction w using Finsupp.induction_linear with
  | zero => simp [liftFs_zero, flat]
  | add w w' hw hw' => rw [flat_add, liftFs_add, liftFs_add, hw, hw', mapDomain_add, flat_add]
  | single a c => rw [flat_single, liftFs_smul, liftFs_single, mapDomain_single, flat_single]; rfl

/-- **The comparison of affine monads along `uliftFunctor`.** -/
def affineCompare : MonadCompare uliftFunctor.{v, u} (Affine.monad R) (Affine.monad (ULift.{v} R)) where
  lam X := TypeCat.ofHom (affineLamFun.{v} R X)
  nat φ := by
    ext a
    exact Subtype.ext (liftFs_mapDomain _ a.down.1)
  eta X := by
    ext x
    exact Subtype.ext (liftFs_single x.down (1 : R))
  mu X := by
    ext v
    exact Subtype.ext (liftFs_flat v.down.1)

/-- The inverse on finitely supported functions. -/
def lowerFs {X : Type u} (b : ULift.{v} X →₀ ULift.{v} R) : X →₀ R :=
  (b.mapDomain ULift.down).mapRange ULift.down rfl

theorem lowerFs_liftFs {X : Type u} (b : X →₀ R) : lowerFs (liftFs.{v} R b) = b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [lowerFs, liftFs]
  | add b b' hb hb' =>
    rw [liftFs_add]
    simp only [lowerFs, mapDomain_add] at hb hb' ⊢
    rw [mapRange_add (fun _ _ => rfl), hb, hb']
  | single x c => simp [lowerFs, liftFs_single, mapDomain_single, mapRange_single]

theorem liftFs_lowerFs {X : Type u} (b : ULift.{v} X →₀ ULift.{v} R) : liftFs.{v} R (lowerFs b) = b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [lowerFs, liftFs]
  | add b b' hb hb' =>
    have : lowerFs (b + b') = lowerFs b + lowerFs b' := by
      simp only [lowerFs, mapDomain_add]; exact mapRange_add (fun _ _ => rfl) _ _
    rw [this, liftFs_add, hb, hb']
  | single x c =>
    simp only [lowerFs, mapDomain_single, mapRange_single]
    rw [liftFs_single]

theorem affineLamFun_bijective (X : Type u) : Function.Bijective (affineLamFun.{v} R X) := by
  refine ⟨fun a b h => ?_, fun a' => ?_⟩
  · have h1 := congrArg (fun z : A (ULift.{v} R) (ULift.{v} X) => lowerFs z.1) h
    simp only [affineLamFun, lowerFs_liftFs] at h1
    exact ULift.ext (Subtype.ext h1)
  · refine ⟨ULift.up ⟨lowerFs a'.1, ?_⟩, Subtype.ext (liftFs_lowerFs _)⟩
    have h := aug_liftFs.{v} (lowerFs a'.1)
    rw [liftFs_lowerFs, a'.2] at h
    exact (congrArg ULift.down h).symm

theorem isIso_affineLam (X : Type u) : IsIso ((affineCompare.{v} (R := R)).lam X) :=
  (isIso_iff_bijective _).2 (affineLamFun_bijective X)

/-! ### Simplicial sets and the resolutions -/

/-- **The degreewise comparison** of the simplicial affine monads along `SSet.uliftFunctor`. -/
def sAffineCompare :
    MonadCompare SSet.uliftFunctor.{v, u} (simplicialMonad R) (simplicialMonad (ULift.{v} R)) :=
  MonadCompare.postcomp (affineCompare.{v} (R := R))

theorem isIso_sAffineLam (S : SSet.{u}) : IsIso ((sAffineCompare.{v} (R := R)).lam S) := by
  have : ∀ k, IsIso (((sAffineCompare.{v} (R := R)).lam S).app k) := fun k => isIso_affineLam _
  exact NatIso.isIso_of_isIso_app _

/-- **The comparison of Bousfield–Kan resolutions** `ulift ∘ resolution_R X ⟶ resolution_{ULift R} (ulift X)`. -/
abbrev resUlift (X : SSet.{u}) :
    resolution (simplicialMonad R) X ⋙ SSet.uliftFunctor.{v, u} ⟶
      resolution (simplicialMonad (ULift.{v} R)) (SSet.uliftFunctor.{v, u}.obj X) :=
  (sAffineCompare.{v} (R := R)).resCompare X

/-- **It is an isomorphism.** -/
theorem isIso_resUlift (X : SSet.{u}) : IsIso (resUlift.{v} (R := R) X) :=
  MonadCompare.isIso_resCompare _ X (isIso_sAffineLam (R := R))

/-- **Compatibility with the coaugmentations.** -/
theorem coaug_resUlift (X : SSet.{u}) (x : SimplexCategory) :
    SSet.uliftFunctor.{v, u}.map (coaug (simplicialMonad R) X x) ≫ (resUlift.{v} (R := R) X).app x =
      coaug (simplicialMonad (ULift.{v} R)) (SSet.uliftFunctor.{v, u}.obj X) x :=
  (sAffineCompare.{v} (R := R)).coaug_compare X x

/-- **Naturality.** -/
theorem resUlift_natural {X Y : SSet.{u}} (φ : X ⟶ Y) :
    Functor.whiskerRight (resolutionMap (simplicialMonad R) φ) SSet.uliftFunctor.{v, u} ≫ resUlift.{v} (R := R) Y =
      resUlift.{v} (R := R) X ≫ resolutionMap (simplicialMonad (ULift.{v} R)) (SSet.uliftFunctor.{v, u}.map φ) :=
  (sAffineCompare.{v} (R := R)).resCompare_natural X φ

end StableAdams.ArithmeticFractureSquare.ModP.Et
