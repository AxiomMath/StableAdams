module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Truncation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Segal spectra of Γ-spaces are strictly cofibrant

* `slice X Y x : X ∧ Y ⟶ Y`: keep the slice `x`, collapse the others; `smashLeft_slice_self`,
  `smashLeft_slice_ne`;
* **`mono_nablaStruct`**: every structure map `Σ ∧ ∇(B)ₙ ⟶ ∇(B)ₙ₊₁` of the actual Segal spectrum is a
  monomorphism (the slice retraction and reducedness `act_zeroHom`);
* **`nabla_strictCof`**: `⊥ ⟶ ∇(B)` is a strict cofibration (`isStrictCofibration_fromZero_of_mono`,
  `isStrictCofibration_initial_of_fromZero`), for every Γ-space `B`.
-/

open CategoryTheory Limits Opposite StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

open Classical in
/-- The slice retraction `X ∧ Y ⟶ Y` at `x`. -/
def slice (X Y : FinPt) (x : X.Elt) : FinPt.smashObj X Y ⟶ Y where
  toFun k := if hk : k = 0 then 0 else
    if (finProdFinEquiv.symm (k.pred hk)).1.succ = x then (finProdFinEquiv.symm (k.pred hk)).2.succ else 0
  map_zero := by simp

open Classical in
theorem slice_smashPair (X Y : FinPt) (x : X.Elt) (hx : x ≠ 0) (i : X.Elt) (j : Y.Elt) :
    (slice X Y x).toFun (FinPt.smashPair i j) = if i = x then j else 0 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
  · simp [slice, Ne.symm hx]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
  · simp [slice]
  rw [FinPt.smashPair_succ_succ]
  simp only [slice, Fin.succ_ne_zero, dite_false, Fin.pred_succ, Equiv.symm_apply_apply]

theorem smashLeft_slice_self (X Y : FinPt) (x : X.Elt) (hx : x ≠ 0) :
    FinPt.smashLeft X x Y ≫ slice X Y x = 𝟙 Y :=
  FinPt.hom_ext fun s => by simp [slice_smashPair X Y x hx]

theorem smashLeft_slice_ne (X Y : FinPt) (x y : X.Elt) (hx : x ≠ 0) (hy : y ≠ x) :
    FinPt.smashLeft X y Y ≫ slice X Y x = FinPt.zeroHom Y Y :=
  FinPt.hom_ext fun s => by simp [slice_smashPair X Y x hx, hy, FinPt.zeroHom]

variable (B : GammaSpace.{0})

/-- **Every structure map of the actual Segal spectrum is a monomorphism.** -/
theorem mono_nablaStruct (n : ℕ) : Mono (B.nabla.σ n) := by
  rw [PtSSet.mono_iff_injective]
  intro K z z' h
  obtain ⟨x, b, rfl⟩ := PointedSmash.mk_surjective z
  obtain ⟨x', b', rfl⟩ := PointedSmash.mk_surjective z'
  let C := circle.obj K
  let S := (sphere n).obj K
  let v : C.Elt → (B.obj.obj S).obj K → (B.obj.obj (FinPt.smashObj C S)).obj K :=
    fun y c => B.act (FinPt.smashLeft C y S) K c
  change v x.down b = v x'.down b' at h
  have hv0 : ∀ c, v 0 c = ((B.obj.obj (FinPt.smashObj C S)).obj K).point := fun c => by
    change B.act _ K c = _
    rw [FinPt.smashLeft_zero]
    exact B.act_zeroHom _ _ K c
  have hvp : ∀ y, v y ((B.obj.obj S).obj K).point = ((B.obj.obj (FinPt.smashObj C S)).obj K).point :=
    fun y => B.act_point _ K
  have hret : ∀ (y w : C.Elt) (c), w ≠ 0 → B.act (slice C S w) K (v y c) =
      if y = w then c else ((B.obj.obj S).obj K).point := fun y w c hw => by
    change B.act (slice C S w) K (B.act (FinPt.smashLeft C y S) K c) = _
    rw [← B.act_comp]
    split_ifs with hy
    · subst hy
      rw [smashLeft_slice_self C S y hw, B.act_id]
    · rw [smashLeft_slice_ne C S w y hw hy]
      exact B.act_zeroHom _ _ K c
  rw [PointedSmash.mk_eq_mk_iff]
  by_cases hw : x.down = 0 ∨ b = ((B.obj.obj S).obj K).point
  · right
    refine ⟨?_, ?_⟩
    · rcases hw with hw | hw
      · exact Or.inl (ULift.ext hw)
      · exact Or.inr hw
    · have hpt : v x.down b = ((B.obj.obj (FinPt.smashObj C S)).obj K).point := by
        rcases hw with hw | hw
        · rw [hw]; exact hv0 b
        · rw [hw]; exact hvp _
      by_cases hx' : x'.down = 0
      · exact Or.inl (ULift.ext hx')
      · right
        have := hret x'.down x'.down b' hx'
        simp only [↓reduceIte] at this
        rw [← h, hpt, B.act_point] at this
        exact this.symm
  · push Not at hw
    obtain ⟨hx, hb⟩ := hw
    have e1 := hret x.down x.down b hx
    simp only [↓reduceIte] at e1
    rw [h, hret x'.down x.down b' hx] at e1
    by_cases hxx : x'.down = x.down
    · simp only [hxx, ↓reduceIte] at e1
      left
      exact ⟨ULift.ext hxx.symm, e1.symm⟩
    · simp only [hxx, ↓reduceIte] at e1
      exact absurd e1.symm hb

/-- **The actual Segal spectrum of a Γ-space is strictly cofibrant.** -/
theorem nabla_strictCof : Spectrum.IsStrictCofibration (initial.to B.nabla) :=
  StableAdams.ConnectiveComplexKTheory.SymStab.Trunc.isStrictCofibration_initial_of_fromZero _
    (StableAdams.ConnectiveComplexKTheory.SymStab.Trunc.isStrictCofibration_fromZero_of_mono _ (mono_nablaStruct B))

end StableAdams.AlgebraicPermutativeCategories.RankLocal
