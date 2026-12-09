module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingletonPointedMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.GammaMap
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual pointed-map structure `phiBarGL` is the iterated block smash over the ordered fibres

For a pointed map `f : 𝐧 → 𝐦` (`StableAdams.GammaSpaceHomotopyTheory.FinPt.of n ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of m`), let `ptD f : Fin n → Option (Fin m)`
be its restriction to non-basepoints, with fibres `gPre (ptD f) u = f⁻¹(u+1)`. Then:

* `smashL`: the right-folded block smash `x_{a₁} ∧ (x_{a₂} ∧ (⋯ ∧ pt))` over a list; `smashL_ofFn`:
  over `List.ofFn e` it is `smashIt` (as dependent pairs);
* **`toT_Wpt`**: the ordered tensor `Wpt` of the actual `GL^top(ℂ, 𝕊)` data `PGL` is `smashL`
  (after the sphere coordinate `toT`);
* **`ordList_pullback_single`**: the ordered fibre list `ordList (f^*{0, u})` is the increasing
  enumeration `eSucc ∘ blkE (f⁻¹(u+1))`;
* **`phiS_ob_smash`**, **`phiBarGL_ob_smash`**: the `u`-th point coordinates of the actual
  pointed-map functors `phiS PGL f I S` and `phiBarGL f I S` are exactly the iterated actual block
  smash of the coordinates over the ordered fibre, i.e. the coordinates of `gamX (ptD f)` (identity
  of dependent pairs);
* `gamI_ptD`: the grade `gamI (ptD f)` is `push f I`.
-/

open StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Lists

variable {ι : Type} (J : ι → ℕ)

/-- The right-folded actual block smash over a list. -/
def smashL (y : ∀ a, SphT (J a)) : (l : List ι) → SphT ((l.map J).sum)
  | [] => sphBase 0
  | a :: l => tT (J a) _ (y a, smashL y l)

theorem sigma_tT {i j j' : ℕ} (x : SphT i) {b : SphT j} {b' : SphT j'}
    (h : (⟨j, b⟩ : Σ k, SphT k) = ⟨j', b'⟩) : (⟨i + j, tT i j (x, b)⟩ : Σ k, SphT k) = ⟨i + j', tT i j' (x, b')⟩ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  rfl

theorem smashL_ofFn : ∀ (k : ℕ) (e : Fin k → ι) (y : ∀ a, SphT (J a)),
    (⟨_, smashL J y (List.ofFn e)⟩ : Σ i, SphT i) = ⟨_, smashIt k (fun u => J (e u)) (fun u => y (e u))⟩
  | 0, e, y => by rw [List.ofFn_zero]; rfl
  | k + 1, e, y => by
    rw [List.ofFn_succ]
    exact sigma_tT (y (e 0)) (smashL_ofFn k (fun u => e u.succ) y)

variable {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A} (I : StableAdams.SectionedFibrationClassification.NatGrade A a₀)

omit [DecidableEq A] [LinearOrder A] in

/-- **The ordered point tensor of `GL^top(ℂ, 𝕊)` is the right-folded actual block smash.** -/
theorem toT_Wpt (v : ∀ t : {t : A // t ≠ a₀}, PGL.V (I (t : A))) : ∀ l : List {t : A // t ≠ a₀},
    toT _ (StableAdams.SectionedFibrationClassification.InversePair.Wpt (P := PGL) (I := I) v l) =
      smashL (fun t : {t : A // t ≠ a₀} => I (t : A)) (fun t => toT _ (v t)) l
  | [] => rfl
  | s :: l => by
    have ih := toT_Wpt v l
    change toT _ (tXs (v s) (StableAdams.SectionedFibrationClassification.InversePair.Wpt (P := PGL) (I := I) v l)) =
      tT _ _ (toT _ (v s), smashL (fun t : {t : A // t ≠ a₀} => I (t : A)) (fun t => toT _ (v t)) l)
    rw [← ih]
    change _ = toT _ (tXs (ofT _ (toT _ (v s))) (ofT _ (toT _ (StableAdams.SectionedFibrationClassification.InversePair.Wpt (P := PGL) (I := I) v l))))
    exact congrArg (fun z => toT _ z) (congrArg₂ (fun a b => tXs a b) (ofT_toT _ (v s)).symm (ofT_toT _ _).symm)

end Lists

theorem sigma_toT {i j : ℕ} {x : SphX i} {y : SphX j} (h : (⟨i, x⟩ : Σ k, SphX k) = ⟨j, y⟩) :
    (⟨i, toT i x⟩ : Σ k, SphT k) = ⟨j, toT j y⟩ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  rfl

/-! ### The fibres of a pointed map -/

variable {n m : ℕ}

/-- The restriction of a pointed map `𝐧 → 𝐦` to non-basepoints, `none` for the basepoint. -/
def ptD (f : Fin (n + 1) → Fin (m + 1)) : Fin n → Option (Fin m) :=
  fun t => if h : f t.succ = 0 then none else some (Fin.pred (f t.succ) h)

theorem mem_gPre_ptD (f : Fin (n + 1) → Fin (m + 1)) (u : Fin m) (t : Fin n) :
    t ∈ gPre (ptD f) u ↔ f t.succ = u.succ := by
  rw [mem_gPre]
  unfold ptD
  by_cases h : f t.succ = 0
  · simp only [h, ↓reduceDIte]
    exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h'.symm (Fin.succ_ne_zero u)⟩
  · simp only [h, ↓reduceDIte]
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [← Fin.succ_pred (f t.succ) h, Option.some_injective _ h']
    · congr 1
      rw [Fin.pred_eq_iff_eq_succ]
      exact h'

/-- **The ordered fibre list is the increasing enumeration of the fibre.** -/
theorem ordList_pullback_single (f : Fin (n + 1) → Fin (m + 1)) (u : Fin m) :
    StableAdams.SectionedFibrationClassification.ordList (StableAdams.SectionedFibrationClassification.RigidSubset.pullback (a₀ := (0 : Fin (n + 1))) f 0
        (StableAdams.SectionedFibrationClassification.single (eSucc m u))) =
      List.ofFn (fun i => eSucc n (blkE (gPre (ptD f) u) i)) := by
  have hmono : ∀ a ∈ gPre (ptD f) u, ∀ b ∈ gPre (ptD f) u,
      (a ≤ b ↔ (eSucc n).toEmbedding a ≤ (eSucc n).toEmbedding b) := fun a _ b _ => by
    change a ≤ b ↔ a.succ ≤ b.succ
    exact Fin.succ_le_succ_iff.symm
  have h1 : List.ofFn (fun i => eSucc n (blkE (gPre (ptD f) u) i)) =
      ((gPre (ptD f) u).map (eSucc n).toEmbedding).sort (· ≤ ·) := by
    rw [List.ofFn_eq_map, show (fun i => eSucc n (blkE (gPre (ptD f) u) i)) =
      (eSucc n).toEmbedding ∘ (gPre (ptD f) u).orderEmbOfFin rfl from rfl, ← List.map_map,
      Finset.listMap_orderEmbOfFin_finRange]
    exact Finset.map_sort (eSucc n).toEmbedding _ _ _ hmono
  rw [h1]
  unfold StableAdams.SectionedFibrationClassification.ordList
  congr 1
  ext s
  obtain ⟨t, rfl⟩ := (eSucc n).surjective s
  rw [Finset.mem_subtype, Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_gPre_ptD,
    StableAdams.SectionedFibrationClassification.RigidSubset.mem_pullback]
  change (t.succ = 0 ∨ (f t.succ ∈ ({0, u.succ} : Finset (Fin (m + 1))) ∧ f t.succ ≠ 0)) ↔ f t.succ = u.succ
  constructor
  · rintro (h | ⟨h, h0⟩)
    · exact absurd h (Fin.succ_ne_zero t)
    · rw [Finset.mem_insert, Finset.mem_singleton] at h
      exact h.resolve_left h0
  · intro h
    refine Or.inr ⟨?_, ?_⟩
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [h]; exact Fin.succ_ne_zero u

/-! ### The pointed-map functors in coordinates -/

variable (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of n ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of m) (I : Vec n) (S : RS n)

/-- **Points of `phiS PGL f`**: the `u`-th singleton point is the iterated actual block smash of the
points over the ordered fibre `f⁻¹(u+1)`. -/
theorem phiS_ob_smash (v : (StableAdams.ConnectiveComplexKTheory.MayGamma.singRigidK PGL (MayGamma.toNG I) S).Ob) (u : Fin m) :
    (⟨_, toT _ ((show StableAdams.ConnectiveComplexKTheory.MayGamma.VI PGL (MayGamma.toNG (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push f I)) from
        ((phiS PGL f I S).obMap v).1) (eSucc m u))⟩ : Σ k, SphT k) =
      ⟨_, smashIt _ (blkI (Iv I) (gPre (ptD f.toFun) u)) (fun i =>
        toT _ ((show StableAdams.ConnectiveComplexKTheory.MayGamma.VI PGL (MayGamma.toNG I) from v.1)
          (eSucc n (blkE (gPre (ptD f.toFun) u) i))))⟩ := by
  have h := sigma_toT (phiS_ob PGL f I S v (eSucc m u))
  rw [ordList_pullback_single, toT_Wpt] at h
  exact h.trans (smashL_ofFn _ _ _ _)

/-- **Points of the action-bar pointed map `phiBarGL f`**: coordinate `u` is the iterated actual block smash of
the coordinates over the ordered fibre `f⁻¹(u+1)` (the coordinate of `gamX (ptD f)`). -/
theorem phiBarGL_ob_smash (w : (barG I S).Ob) (u : Fin m) :
    (⟨_, ((phiBarGL f I S).obMap w u).1⟩ : Σ k, SphT k) =
      ⟨_, smashIt _ (blkI (Iv I) (gPre (ptD f.toFun) u)) (fun i => (w (blkE (gPre (ptD f.toFun) u) i)).1)⟩ := by
  refine (phiS_ob_smash f I S ((psiG' I S).obMap w) u).trans ?_
  have e : (fun i => toT _ ((show StableAdams.ConnectiveComplexKTheory.MayGamma.VI PGL (MayGamma.toNG I) from
      ((psiG' I S).obMap w).1) (eSucc n (blkE (gPre (ptD f.toFun) u) i)))) =
      fun i => (w (blkE (gPre (ptD f.toFun) u) i)).1 :=
    funext fun i => (congrArg (toT _) (obG'_apply I S w _)).trans (toT_ofT _ _)
  exact congrArg (fun y : (∀ i, SphT (blkI (Iv I) (gPre (ptD f.toFun) u) i)) =>
    (⟨_, smashIt _ (blkI (Iv I) (gPre (ptD f.toFun) u)) y⟩ : Σ k, SphT k)) e

/-- **The pushed-forward grade `gamI` is `push f I`**: `d(I)_u = Σ_{t ∈ f⁻¹(u+1)} i_t`. -/
theorem gamI_ptD (u : Fin m) : gamI (ptD f.toFun) (Iv I) u = Iv (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push f I) u :=
  (congrArg Sigma.fst (phiBarGL_ob_smash f I ⊥ (bpt n (Iv I) (Sv ⊥)) u)).symm

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
