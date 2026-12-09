module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Reindex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# The forward rigid sections and their nerves, without value-unit inversion

For continuous fixed-smash action data `P` (in particular `toFixedSmash hC hpt` of a graded topological
permutative category with constant symmetry labels) and a grade `I`, the **forward** May category is
`fwdK P I` (forward coherent-family coordinates, k-ified). Using only the forward reset — no inversion hypothesis:

* `fwdSet S = {a | r_S a = a}`; the objects and both-endpoint arrows of the full subcategory are
  continuous retracts, hence compactly generated (`cg_fwdSet`, `cg_fwdMorSet`);
* **`fwdRigidK P I S`**: the forward rigid section `𝓜_I^S(A)` with the k-ified inherited subspace
  topologies (`KSub.fullSubSp`);
* `resetFwdK S`: the reset as a continuous internal endofunctor; **`lowerFwd S`** (lowering),
  `inclFwd S` (the inclusion `ι_S`), `lowerFwd_incl_ob/_mor` (`r_S ι_S = 1`);
* **`reindexFwdK d b₀ S`** (restricted pointed inverse image) and the mixed squares
  `reindexFwd_lower_ob/_mor`;
* composites of continuous internal functors (`compK`) and their internal nerves (`nerveMap_compK`):
  `compK_incl_lower` (`r_S ∘ ι_S = 1`), `compK_reindex_lower`;
* **all singleton spaces points** (`∀ i, Subsingleton (P.V i)`): `resetFwd_allPts`, `resetMor_allPts`,
  `incl_lower_allPts_ob/_mor`: every rigid map is the identity, on objects and arrows.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.SectionedFibrationClassification.KBar Topology
  StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub

universe u

namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [Fintype A] {a₀ : A} {I : NatGrade A a₀}

/-! ### The forward rigid section -/

variable (P I) in
/-- The `r_S`-fixed forward objects. -/
def fwdSet (S : RigidSubset A a₀) : Set (fwdK P I).Ob := {a | resetFwd S a = a}

omit [Fintype A] in
theorem resetFwd_idem (S : RigidSubset A a₀) (a : FwdOb P I) : resetFwd S (resetFwd S a) = resetFwd S a := by
  rw [resetFwd_resetFwd, rInter_self]

/-- An arrow with fixed endpoints is fixed by the reset. -/
theorem resetMor_of_fixed (S : RigidSubset A a₀) (f : FwdMor P I) (hs : resetFwd S f.srcOb = f.srcOb)
    (ht : resetFwd S f.tgtOb = f.tgtOb) : resetMor S f = f :=
  (fixMor_iff' S f).1 ((fixMor_iff S f).2 ⟨(fixOb_iff S _).2 hs, (fixOb_iff S _).2 ht⟩)

/-- The reset as a retraction onto the fixed objects. -/
def resetRetr (S : RigidSubset A a₀) : C(FwdOb P I, fwdSet P I S) :=
  ⟨fun a => ⟨resetFwd S a, resetFwd_idem S a⟩, (continuous_resetFwd S).subtype_mk _⟩

theorem cg_fwdSet (S : RigidSubset A a₀) : UCompactlyGeneratedSpace.{u} (fwdSet P I S) := by
  have hq : IsQuotientMap (resetRetr (P := P) (I := I) S) :=
    IsQuotientMap.of_inverse continuous_subtype_val (resetRetr S).continuous fun a => Subtype.ext a.2
  exact uCompactlyGeneratedSpace_of_coinduced (resetRetr S).continuous hq.eq_coinduced

/-- The reset as a retraction onto the both-endpoint fixed arrows. -/
def resetMorRetr (S : RigidSubset A a₀) : C(FwdMor P I, subMorK (fwdK P I) (fwdSet P I S)) :=
  ⟨fun f => ⟨resetMor S f, resetFwd_idem S f.srcOb, resetFwd_idem S f.tgtOb⟩,
    (continuous_resetMor S).subtype_mk _⟩

theorem cg_fwdMorSet (S : RigidSubset A a₀) :
    UCompactlyGeneratedSpace.{u} (subMorK (fwdK P I) (fwdSet P I S)) := by
  have hq : IsQuotientMap (resetMorRetr (P := P) (I := I) S) :=
    IsQuotientMap.of_inverse continuous_subtype_val (resetMorRetr S).continuous fun f =>
      Subtype.ext (resetMor_of_fixed S f.1 f.2.1 f.2.2)
  exact uCompactlyGeneratedSpace_of_coinduced (resetMorRetr S).continuous hq.eq_coinduced

variable (P I) in
/-- **The forward rigid section `𝓜_I^S(A)`** with k-ified inherited subspace topologies. -/
def fwdRigidK (S : RigidSubset A a₀) : KArrowCat.{u} :=
  fullSubSp (fwdK P I) (fwdSet P I S) (cg_fwdSet S) (cg_fwdMorSet S)

/-! ### Lowering and inclusion -/

variable (P I) in
/-- The reset as a continuous internal endofunctor of the forward May category. -/
def resetFwdK (S : RigidSubset A a₀) : KArrowFunctor (fwdK P I) (fwdK P I) where
  obMap := resetFwd S
  morMap := resetMor S
  continuous_obMap := continuous_resetFwd S
  continuous_morMap := continuous_resetMor S
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := resetMor_ident S a
  morMap_comp f g h := resetMor_comp S f g h _

variable (P I) in
/-- **Lowering** `r_S : 𝓜_I(A) → 𝓜_I^S(A)`. -/
def lowerFwd (S : RigidSubset A a₀) : KArrowFunctor (fwdK P I) (fwdRigidK P I S) :=
  coRestrictF (resetFwdK P I S) _ _ (resetFwd_idem S)

variable (P I) in
/-- The inclusion `ι_S : 𝓜_I^S(A) → 𝓜_I(A)`. -/
def inclFwd (S : RigidSubset A a₀) : KArrowFunctor (fwdRigidK P I S) (fwdK P I) := inclF _ _ _

/-- `r_S ι_S = 1` on objects. -/
theorem lowerFwd_incl_ob (S : RigidSubset A a₀) (a : (fwdRigidK P I S).Ob) :
    (lowerFwd P I S).obMap ((inclFwd P I S).obMap a) = a := Subtype.ext a.2

/-- `r_S ι_S = 1` on arrows. -/
theorem lowerFwd_incl_mor (S : RigidSubset A a₀) (f : (fwdRigidK P I S).Mor) :
    (lowerFwd P I S).morMap ((inclFwd P I S).morMap f) = f :=
  Subtype.ext (resetMor_of_fixed S f.1 f.2.1 f.2.2)

/-! ### Restricted reindexing and mixed squares -/

section Reindex

variable {B : Type} [DecidableEq B] [Fintype B] (d : A → B) (b₀ : B)

variable (P I) in
/-- **The restricted pointed inverse image** `𝓜_I^S(A) → 𝓜_{d_* I}^{d_I S}(B)` (forward model). -/
def reindexFwdK (S : RigidSubset A a₀) :
    KArrowFunctor (fwdRigidK P I S) (fwdRigidK P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S)) :=
  restrictF (reindexK d b₀ rfl) _ _ _ _ fun a ha => reindexOb_fix d b₀ S a ha

theorem reindexFwd_lower_ob (S : RigidSubset A a₀) (a : FwdOb P I) :
    (reindexFwdK P I d b₀ S).obMap ((lowerFwd P I S).obMap a) =
      (lowerFwd P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S)).obMap ((reindexK (P := P) d b₀ rfl).obMap a) :=
  Subtype.ext (reindexOb_resetFwd d b₀ S a)

theorem reindexFwd_lower_mor (S : RigidSubset A a₀) (f : FwdMor P I) :
    (reindexFwdK P I d b₀ S).morMap ((lowerFwd P I S).morMap f) =
      (lowerFwd P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S)).morMap ((reindexK (P := P) d b₀ rfl).morMap f) :=
  Subtype.ext (reindexMor_resetMor d b₀ S f)

end Reindex

/-! ### Internal nerves -/

/-- Composite of continuous internal functors of k-space internal categories. -/
def compK {X Y Z : KArrowCat.{u}} (Φ : KArrowFunctor X Y) (Ψ : KArrowFunctor Y Z) : KArrowFunctor X Z where
  obMap := Ψ.obMap ∘ Φ.obMap
  morMap := Ψ.morMap ∘ Φ.morMap
  continuous_obMap := Ψ.continuous_obMap.comp Φ.continuous_obMap
  continuous_morMap := Ψ.continuous_morMap.comp Φ.continuous_morMap
  src_morMap f := by simp [Ψ.src_morMap, Φ.src_morMap]
  tgt_morMap f := by simp [Ψ.tgt_morMap, Φ.tgt_morMap]
  morMap_ident a := by simp [Φ.morMap_ident, Ψ.morMap_ident]
  morMap_comp f g h := by simp only [Function.comp, Φ.morMap_comp, Ψ.morMap_comp]

theorem kfext {X Y : KArrowCat.{u}} {Φ Ψ : KArrowFunctor X Y} (hob : ∀ a, Φ.obMap a = Ψ.obMap a)
    (hmor : ∀ f, Φ.morMap f = Ψ.morMap f) : Φ = Ψ := by
  cases Φ; cases Ψ
  dsimp only at hob hmor
  obtain rfl := funext hob
  obtain rfl := funext hmor
  rfl

theorem nerveMap_compK {X Y Z : KArrowCat.{u}} (Φ : KArrowFunctor X Y) (Ψ : KArrowFunctor Y Z) :
    (compK Φ Ψ).nerveMap = Φ.nerveMap ≫ Ψ.nerveMap := rfl

theorem nerveMap_idF (X : KArrowCat.{u}) : (idF X).nerveMap = 𝟙 _ := rfl

theorem compK_incl_lower (S : RigidSubset A a₀) : compK (inclFwd P I S) (lowerFwd P I S) = idF _ :=
  kfext (lowerFwd_incl_ob S) (lowerFwd_incl_mor S)

theorem compK_reindex_lower {B : Type} [DecidableEq B] [Fintype B] (d : A → B) (b₀ : B) (S : RigidSubset A a₀) :
    compK (lowerFwd P I S) (reindexFwdK P I d b₀ S) =
      compK (reindexK (P := P) d b₀ rfl) (lowerFwd P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S)) :=
  kfext (reindexFwd_lower_ob d b₀ S) (reindexFwd_lower_mor d b₀ S)

/-! ### All singleton spaces points -/

section AllPts

variable (hpts : ∀ i, Subsingleton (P.V i))
include hpts

omit [Fintype A] in
theorem isPt_allPts (x : P.Ob) : P.IsPt x := by
  refine ⟨(P.obEquiv x).1, ?_⟩
  rcases hx : P.obEquiv x with ⟨k, v⟩
  have := hpts k
  rw [Subsingleton.elim v (P.pt k)]

omit [Fintype A] in
/-- **Every reset is the identity on objects.** -/
theorem resetFwd_allPts (S : RigidSubset A a₀) (a : FwdOb P I) : resetFwd S a = a :=
  (fixed_iff_singletons S a).2 fun _ _ => isPt_allPts hpts _

/-- **Every reset is the identity on arrows.** -/
theorem resetMor_allPts (S : RigidSubset A a₀) (f : FwdMor P I) : resetMor S f = f :=
  resetMor_of_fixed S f (resetFwd_allPts hpts S _) (resetFwd_allPts hpts S _)

/-- **All rigid maps are identities** (objects): `ι_S r_S = 1` as well as `r_S ι_S = 1`. -/
theorem incl_lower_allPts_ob (S : RigidSubset A a₀) (a : FwdOb P I) :
    (inclFwd P I S).obMap ((lowerFwd P I S).obMap a) = a := resetFwd_allPts hpts S a

/-- **All rigid maps are identities** (arrows). -/
theorem incl_lower_allPts_mor (S : RigidSubset A a₀) (f : FwdMor P I) :
    (inclFwd P I S).morMap ((lowerFwd P I S).morMap f) = f := resetMor_allPts hpts S f

end AllPts

end StableAdams.ConnectiveComplexKTheory.ForwardMay
