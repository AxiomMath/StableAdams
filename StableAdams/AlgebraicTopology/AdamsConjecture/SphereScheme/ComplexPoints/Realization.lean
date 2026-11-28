module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.ConeSmash
import all Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import all Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all Mathlib.Topology.Compactness.CompactlyCoherentSpace
import all Mathlib.Topology.Defs.Filter
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.BlockConcatenation
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.Homeomorph
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.ConeSphereEquivFormula
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized analytic sphere models and the realized collapse `z`

Realization is the coend with its k-final topology, `StableAdams.SimplicialSpaceRealization.Qk`.

* `kifyCoherentHomeo`: for Hausdorff `X`, the test-generated `kify X` and Mathlib's compact
  coherentification `𝐤 X` are the same space (identity on points); `kSmashBridge` transports the
  `k`-product smash `StableAdams.SimplicialSpaceRealization.KSmash` to the local `KSmash` (identity on tuples). (Generic support.)
* `DReal n : |D^n(ℂ)^{an}| ≃ₜ Cone (ℂ^n ∖ 0 ↪ ℂ^n)`, the coend comparison `coneHomeoK` composed with
  the identity-on-representatives `mconeHomeo`; the representatives `(x, t)` go to the tip, the end,
  or `cyl v (τ_l t)`.
* `EReal m`, `SPowReal m`: the same for the positive powers through `smashHomeoK`.
* `SPowReal_z`: the realization of the actual `zigzagZ (m+1)` is the smash power of the actual
  collapse `ConeTop.collapse`.
* `zPowRealEquiv`: the realized `z^{m+1}` is a pointed homotopy equivalence, whose forward map is
  exactly the realization of the actual `zigzagZ (m+1)` (`zPowRealEquiv_toFun`).
-/

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest CompactCoherentification unitInterval

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### `kify` and `𝐤` agree on Hausdorff spaces -/

section kbridge

variable (X : Type) [TopologicalSpace X]

/-- Generic support: for Hausdorff `X`, `kify X ≃ₜ 𝐤 X` by the identity on points. -/
@[no_expose] def kifyCoherentHomeo [T2Space X] : kify.{0} X ≃ₜ 𝐤X where
  toEquiv := WithGeneratedByTopology.equiv.trans (CompactCoherentification.mk X)
  continuous_toFun := by
    rw [WithGeneratedByTopology.continuous_from_iff]
    intro K g
    exact continuous_rng_of_compactSpace.2 g.continuous
  continuous_invFun := by
    rw [continuous_dom_iff]
    intro K hK
    rw [continuousOn_iff_continuous_domRestrict]
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
    exact (WithGeneratedByTopology.continuous_from_iff (X := tests.{0})
      (id : kify.{0} X → kify.{0} X)).1 continuous_id (i := CompHaus.of K)
      ⟨Subtype.val, continuous_subtype_val⟩

variable {ι : Type} (Y : ι → Type) [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] (b : ∀ i, Y i)

/-- Generic support: the `k`-product smash `StableAdams.SimplicialSpaceRealization.KSmash` is the local `KSmash`, by the identity on
tuples. -/
@[no_expose] def kSmashBridge : StableAdams.SimplicialSpaceRealization.KSmash Y b ≃ₜ KSmash Y b where
  toFun := Quot.lift (fun p => (Quotient.mk (kSmashSetoid Y b) (kifyCoherentHomeo _ p) : KSmash Y b))
    fun _ _ h => Quotient.sound (Or.inr ⟨h.1, h.2⟩)
  invFun := Quotient.lift (fun a => (Quot.mk _ ((kifyCoherentHomeo _).symm a) : StableAdams.SimplicialSpaceRealization.KSmash Y b))
    fun a a' h => by
      rcases h with h | ⟨h1, h2⟩
      · exact congrArg _ (congrArg _ ((CompactCoherentification.mk _).symm.injective h))
      · exact Quot.sound ⟨h1, h2⟩
  left_inv d := by induction d using Quot.ind; rfl
  right_inv d := by induction d using Quotient.ind; rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quotient_mk'.comp (kifyCoherentHomeo _).continuous)
  continuous_invFun := (continuous_quot_mk.comp (kifyCoherentHomeo _).symm.continuous).quotient_lift _

variable {Y b}

@[simp] lemma kSmashBridge_smashOf (x : ∀ i, Y i) :
    kSmashBridge Y b (StableAdams.SimplicialSpaceRealization.smashOf x) = KSmash.mk Y b x := (rfl)

end kbridge

/-! ### Smash of homeomorphisms -/

section congr

variable {ι : Type} {X Y : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
  {b : ∀ i, X i} {b' : ∀ i, Y i}

/-- The smash `StableAdams.SimplicialSpaceRealization.KSmash` of based homeomorphisms. -/
def rSmashCongr (e : ∀ j, X j ≃ₜ Y j) (he : ∀ j, e j (b j) = b' j) :
    StableAdams.SimplicialSpaceRealization.KSmash X b ≃ₜ StableAdams.SimplicialSpaceRealization.KSmash Y b' where
  toFun := StableAdams.SimplicialSpaceRealization.smashMap (fun j => (e j : C(X j, Y j))) he
  invFun := StableAdams.SimplicialSpaceRealization.smashMap (fun j => ((e j).symm : C(Y j, X j)))
    fun j => by rw [← he]; exact (e j).symm_apply_apply _
  left_inv d := by
    obtain ⟨x, rfl⟩ := StableAdams.SimplicialSpaceRealization.smashOf_surjective d
    rw [StableAdams.SimplicialSpaceRealization.smashMap_smashOf, StableAdams.SimplicialSpaceRealization.smashMap_smashOf]
    congr 1; funext j; exact (e j).symm_apply_apply _
  right_inv d := by
    obtain ⟨x, rfl⟩ := StableAdams.SimplicialSpaceRealization.smashOf_surjective d
    rw [StableAdams.SimplicialSpaceRealization.smashMap_smashOf, StableAdams.SimplicialSpaceRealization.smashMap_smashOf]
    congr 1; funext j; exact (e j).apply_symm_apply _
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

@[simp] lemma rSmashCongr_smashOf (e : ∀ j, X j ≃ₜ Y j) (he : ∀ j, e j (b j) = b' j) (x : ∀ j, X j) :
    rSmashCongr e he (StableAdams.SimplicialSpaceRealization.smashOf x) = StableAdams.SimplicialSpaceRealization.smashOf fun j => e j (x j) := rfl

end congr

/-! ### Instances -/

instance (n : ℕ) : IsGeneratedBy tests.{0} (Fin n → ℂ) := isGeneratedBy_of_locallyCompact _
instance (n : ℕ) : IsGeneratedBy tests.{0} (Upunct n) := isGeneratedBy_of_locallyCompact _
instance : IsGeneratedBy tests.{0} Unit := isGeneratedBy_of_locallyCompact _

instance (n : ℕ) : IsGeneratedBy tests.{0} (Cone (punctIncl n)) :=
  haveI : CompactlyGeneratedSpace (Cone (punctIncl n)) := ConeTop.compactlyGenerated_cone _
  isGeneratedBy_of_uCompactlyGeneratedSpace _

instance (n : ℕ) : IsGeneratedBy tests.{0} (Cone (ConeTop.toPt (Upunct n))) :=
  haveI : CompactlyGeneratedSpace (Cone (ConeTop.toPt (Upunct n))) := ConeTop.compactlyGenerated_cone _
  isGeneratedBy_of_uCompactlyGeneratedSpace _

/-! ### `|D^n|` and `|S|` -/

/-- The realization basepoint of a simplicial space, the class of a degree-zero point. -/
def realBase (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) (z : Z.obj (op (SimplexCategory.mk 0))) :
    StableAdams.SimplicialSpaceRealization.Qk Z :=
  WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (SimplexCategory.mk 0) z StableAdams.SimplicialSpaceRealization.pt0)

variable (n : ℕ)

/-- The actual realization `|D^n(ℂ)^{an}|` is the mapping cone of `ℂ^n ∖ 0 ↪ ℂ^n`. -/
def DReal : StableAdams.SimplicialSpaceRealization.Qk (Dover SpecC n).ptSimp ≃ₜ Cone (punctIncl n) :=
  ((kifyHomeomorph (StableAdams.SimplicialSpaceRealization.qIso (DConeIso n))).trans (StableAdams.SimplicialSpaceRealization.coneHomeoK (punctIncl n))).trans
    ((kifyHomeomorph (mconeHomeo (punctIncl n))).trans IsGeneratedBy.homeomorph)

/-- The realization basepoint of `D^n`. -/
abbrev dBase : StableAdams.SimplicialSpaceRealization.Qk (Dover SpecC n).ptSimp :=
  realBase _ ((DPtHomeo n (SimplexCategory.mk 0)).symm (Sum.inl ()))

variable {n}

theorem DReal_mk (s : SimplexCategory) (x : (Dover SpecC n).ptSimp.obj (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    DReal n (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s x t)) =
      mconeHomeo (punctIncl n) (StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl n) s (DConeHomeo n s x, t)) := rfl

/-- The realization basepoint of `S`. -/
abbrev sBase : StableAdams.SimplicialSpaceRealization.Qk (sphereSplitS SpecC).toOver.ptSimp :=
  realBase _ ((SPtHomeo (SimplexCategory.mk 0)).symm (Sum.inl ()))

/-! ### Positive powers -/

variable (m : ℕ)

/-- Positive powers, analytic `E^{m+1}`:
`|E^{m+1}(ℂ)^{an}| ≃ₜ ⋀^{m+1} M(ℂ^× ↪ ℂ)` through the actual coend comparison `smashHomeoK`. -/
def EReal : StableAdams.SimplicialSpaceRealization.Qk (gradedE SpecC (m + 1)).ptSimp ≃ₜ
    KSmash (fun _ : Fin (m + 1) => Cone (punctIncl 1)) fun _ => Cone.tip _ :=
  ((kifyHomeomorph (StableAdams.SimplicialSpaceRealization.qIso (EConeIso m))).trans (StableAdams.SimplicialSpaceRealization.smashHomeoK (eFam m))).trans
    ((rSmashCongr (fun _ => mconeHomeo (punctIncl 1)) fun _ => rfl).trans (kSmashBridge _ _))

/-- Positive powers, analytic `S^{m+1}`. -/
def SPowReal : StableAdams.SimplicialSpaceRealization.Qk (gradedS SpecC (m + 1)).ptSimp ≃ₜ
    KSmash (fun _ : Fin (m + 1) => Cone (ConeTop.toPt (Upunct 1))) fun _ => Cone.tip _ :=
  ((kifyHomeomorph (StableAdams.SimplicialSpaceRealization.qIso (SPowConeIso m))).trans (StableAdams.SimplicialSpaceRealization.smashHomeoK (sFam m))).trans
    ((rSmashCongr (fun _ => mconeHomeo sTerm) fun _ => rfl).trans (kSmashBridge _ _))

/-- The realization basepoint of `E^{m+1}`. -/
abbrev eBase : StableAdams.SimplicialSpaceRealization.Qk (gradedE SpecC (m + 1)).ptSimp :=
  realBase _ ((EPowHomeo (SimplexCategory.mk 0) m).symm (Sum.inl ()))

/-- The realization basepoint of `S^{m+1}`. -/
abbrev sPowBase : StableAdams.SimplicialSpaceRealization.Qk (gradedS SpecC (m + 1)).ptSimp :=
  realBase _ ((SPowHomeo (SimplexCategory.mk 0) m).symm (Sum.inl ()))

variable {m}

theorem EReal_mk (s : SimplexCategory) (x : (gradedE SpecC (m + 1)).ptSimp.obj (op s))
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) (d : ∀ j : Fin (m + 1), StableAdams.SimplicialSpaceRealization.CP
      (U := fun _ : Fin (m + 1) => Upunct 1) (A := fun _ => Fin 1 → ℂ) j s)
    (hd : EConeHomeo m s x = StableAdams.SimplicialSpaceRealization.smashOf d) :
    EReal m (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s x t)) =
      KSmash.mk _ _ fun j => mconeHomeo (punctIncl 1) (StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl 1) s (d j, t)) := by
  show kSmashBridge _ _ (rSmashCongr _ _ (StableAdams.SimplicialSpaceRealization.fwdS (eFam m) s (EConeHomeo m s x, t))) = _
  rw [hd]; exact rfl

theorem SPowReal_mk (s : SimplexCategory) (x : (gradedS SpecC (m + 1)).ptSimp.obj (op s))
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) (d : ∀ j : Fin (m + 1), StableAdams.SimplicialSpaceRealization.CP
      (U := fun _ : Fin (m + 1) => Upunct 1) (A := fun _ => Unit) j s)
    (hd : SPowConeHomeo m s x = StableAdams.SimplicialSpaceRealization.smashOf d) :
    SPowReal m (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s x t)) =
      KSmash.mk _ _ fun j => mconeHomeo sTerm (StableAdams.SimplicialSpaceRealization.fwdFun sTerm s (d j, t)) := by
  show kSmashBridge _ _ (rSmashCongr _ _ (StableAdams.SimplicialSpaceRealization.fwdS (sFam m) s (SPowConeHomeo m s x, t))) = _
  rw [hd]; exact rfl

/-- `EReal` on representatives: the basepoint goes to the smash basepoint; a tuple `y` at `t` goes
to the smash class of the coordinatewise cone points. -/
theorem EReal_cases (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    EReal m (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s ((EPowHomeo s m).symm (Sum.inl ())) t)) =
        KSmash.mk _ _ (fun _ => Cone.tip _) ∧
    ∀ y : Fin (m + 1) → DCompl 1 s,
      EReal m (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s ((EPowHomeo s m).symm (Sum.inr y)) t)) =
        KSmash.mk _ _ fun j => mconeHomeo (punctIncl 1)
          (StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl 1) s (Sum.inr (dKappa s (y j)), t)) :=
  ⟨EReal_mk s _ t _ (EConeHomeo_base s), fun y => EReal_mk s _ t _ (EConeHomeo_tuple s y)⟩

theorem SPowReal_cases (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    SPowReal m (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s ((SPowHomeo s m).symm (Sum.inl ())) t)) =
        KSmash.mk _ _ (fun _ => Cone.tip _) ∧
    ∀ y : Fin (m + 1) → SCompl s,
      SPowReal m (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s ((SPowHomeo s m).symm (Sum.inr y)) t)) =
        KSmash.mk _ _ fun j => mconeHomeo sTerm
          (StableAdams.SimplicialSpaceRealization.fwdFun sTerm s (Sum.inr (sKappa s (y j)), t)) :=
  ⟨SPowReal_mk s _ t _ (SPowConeHomeo_base s), fun y => SPowReal_mk s _ t _ (SPowConeHomeo_tuple s y)⟩

lemma EReal_base : EReal m (eBase m) = KSmash.mk _ _ (fun _ => Cone.tip _) := (EReal_cases _ _).1

lemma SPowReal_base : SPowReal m (sPowBase m) = KSmash.mk _ _ (fun _ => Cone.tip _) := (SPowReal_cases _ _).1

/-- Realized smash powers of `z`: the realization of
the actual `zigzagZ (m+1)` is the smash power of the actual collapse. -/
theorem SPowReal_z (p : StableAdams.SimplicialSpaceRealization.Qk (gradedE SpecC (m + 1)).ptSimp) :
    SPowReal m (StableAdams.SimplicialSpaceRealization.kmap (SimpOver.ptSimpMap (zigzagZ SpecC (m + 1))) p) =
      (zSmashPowEquiv (m + 1)).toFun (EReal m p) := by
  obtain ⟨q, rfl⟩ := WithGeneratedByTopology.equiv.symm.surjective p
  obtain ⟨s, x, t, rfl⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective q
  obtain ⟨c, rfl⟩ := (EPowHomeo s m).symm.surjective x
  obtain ⟨h1, h2⟩ := zPowPt_coord s m
  show SPowReal m (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s (zPowPt s m ((EPowHomeo s m).symm c)) t)) = _
  rcases c with ⟨⟩ | y
  · rw [show zPowPt s m ((EPowHomeo s m).symm (Sum.inl ())) = (SPowHomeo s m).symm (Sum.inl ()) from
      (SPowHomeo s m).eq_symm_apply.mpr h1, (SPowReal_cases s t).1, (EReal_cases s t).1,
      (conePunctEquiv_toFun_spec one_pos).2]
    rfl
  · rw [show zPowPt s m ((EPowHomeo s m).symm (Sum.inr y)) = (SPowHomeo s m).symm (Sum.inr fun j => zCompl (y j)) from
      (SPowHomeo s m).eq_symm_apply.mpr (h2 y), (SPowReal_cases s t).2, (EReal_cases s t).2,
      (conePunctEquiv_toFun_spec one_pos).2]
    congr 1
    funext j
    rcases y j with a | ⟨l, v⟩ <;> rfl

/-! ### The realized sphere equivalences -/

variable (n m)

/-- The realized `z^{m+1}` is a pointed homotopy
equivalence. -/
def zPowRealEquiv :
    PointedHomotopyEquiv (StableAdams.SimplicialSpaceRealization.Qk (gradedE SpecC (m + 1)).ptSimp)
      (StableAdams.SimplicialSpaceRealization.Qk (gradedS SpecC (m + 1)).ptSimp) (eBase m) (sPowBase m) :=
  (PointedHomotopyEquiv.ofHomeomorph (EReal m) EReal_base).trans
    ((zSmashPowEquiv (m + 1)).trans (PointedHomotopyEquiv.ofHomeomorph (SPowReal m).symm
      ((SPowReal m).symm_apply_eq.mpr SPowReal_base.symm)))

/-- The forward map of `zPowRealEquiv` is the realization of the actual `zigzagZ (m+1)`. -/
theorem zPowRealEquiv_toFun (p : StableAdams.SimplicialSpaceRealization.Qk (gradedE SpecC (m + 1)).ptSimp) :
    (zPowRealEquiv m).toFun p = StableAdams.SimplicialSpaceRealization.kmap (SimpOver.ptSimpMap (zigzagZ SpecC (m + 1))) p := by
  show (SPowReal m).symm ((zSmashPowEquiv (m + 1)).toFun (EReal m p)) = _
  rw [(SPowReal m).symm_apply_eq, SPowReal_z]

end

end StableAdams.AlgebraicPermutativeCategories
