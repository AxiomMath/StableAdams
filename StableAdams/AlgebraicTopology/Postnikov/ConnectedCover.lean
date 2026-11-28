module

public import StableAdams.Topology.Homotopy.SerreFibration.FiberAction
import all Mathlib.Basic.Real.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.Postnikov.FiniteTower
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The connected cover `Z⟨n⟩`: homotopy groups and monodromy on `π_n`

Let `Z` be a pointed, path-connected space of pointed CW type with abelian `π₁` (in the package
this is derived from simplicity), and `(P, base, unit, proj)` the finite Postnikov tower
`StableAdams.ArithmeticFractureSquare.PostnikovTower`. For `n = k + 2 ≥ 2` write `u = u_{n-1} = unit (k + 1)`:

* `Tot k = M_u` is the mapping-path total space of `u`, `totProj k = endpointMap u : M_u → P_{n-1}`
  its endpoint (Serre) fibration and `totPr k : M_u → Z` the projection;
* `Cov k = Z⟨n⟩` is the actual mapping-path fiber `totProj⁻¹(base_{n-1}) ⊆ M_u`, pointed at
  `covBase k = (z₀, const)`, and `coverMap k = totPr ∘ ι : Z⟨n⟩ → Z`.

Results:

* `pathConnectedSpace_Cov`, `subsingleton_homotopyGroup_Cov_lt`: `Z⟨n⟩` is `(n - 1)`-connected
  (path connected, `πᵢ = 0` for `i < n` at every point);
* `bijective_map_covIncl`, `bijective_map_coverMap`: for `i ≥ n` the inclusion
  `Z⟨n⟩ → M_u` and `coverMap = pr ∘ ι` are bijective on `πᵢ`;
* `baseMonodromy`: the monodromy action of `π₁(P_{n-1})` on `π_n Z⟨n⟩`: a base loop class is
  represented by a (unique, `piOneTotEquiv`) total-space loop class `α`, which acts by the fibre
  transport `Serre.loopAct` (lifting cube families whose boundary follows the total loop);
  `loopAct_eq_baseMonodromy` (every total loop acts through its projection);
* `map_coverMap_baseMonodromy`: under the inverse unit identification `π₁ P_{n-1} ≅ π₁ Z`,
  `coverMap_* ∘ baseMonodromy β = ordAct (u_*⁻¹ β) ∘ coverMap_*` (the ordinary action);
* `baseMonodromy_eq_self`: for simple `Z` the monodromy is trivial.
-/

open Set Topology StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.PostnikovTower
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ConnectedCover

set_option linter.unusedSectionVars false

/-! ### Generic lemmas -/

section Generic

/-- **Forgetting the fiber condition**: the fibre transport `loopAct` along a total-space loop,
followed by the fiber inclusion, is the ordinary action of that loop in the total space. -/
theorem map_fiberIncl_loopAct {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ)
    (g : HomotopyGroup (Fin 1) E e.1) (c : HomotopyGroup (Fin n) (fiber p b) e) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) (loopAct hp e n g c) =
      ordAct E e.1 n g (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) rfl c) := by
  induction g using Quotient.inductionOn with
  | h ℓ =>
  induction c using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L, hL⟩ := exists_isLoopLift hp e ℓ γ
  have h := ordAct_mk ℓ (StableAdams.CubicalRelativeHomotopy.GenLoop.map (fiberIncl p b) rfl γ) L (fun y => hL.1 y) hL.2.1
  rw [loopAct_mk hp e ℓ γ hL]
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
    exact congrArg _ (GenLoop.ext _ _ fun y => rfl)
  · rfl

/-- Based homotopy-equivalence data as a based homotopy equivalence. -/
def basedHomotopyEquivOfData {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A}
    {b₀ : B} (D : BasedHtpyEquivData A B a₀ b₀) : BasedHomotopyEquiv A B a₀ b₀ where
  toFun := D.e
  invFun := D.c
  map_base := D.e_mem a₀ rfl
  inv_map_base := D.c_mem b₀ rfl
  left :=
    { toHomotopy := D.η
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        change D.η (t, a₀) = D.c (D.e a₀)
        rw [D.η_const a₀ rfl t, D.e_mem a₀ rfl, D.c_mem b₀ rfl] }
  right :=
    { toHomotopy := D.ε
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        change D.ε (t, b₀) = D.e (D.c b₀)
        rw [D.ε_const b₀ rfl t, D.c_mem b₀ rfl, D.e_mem a₀ rfl] }

/-- Simplicity in degree one forces `π₁` to be commutative (the action is conjugation). -/
theorem comm_of_ordAct_one {X : Type u} [TopologicalSpace X] {x : X}
    (hs : ∀ g c : HomotopyGroup (Fin 1) X x, ordAct X x 1 g c = c) (a b : π_ 1 X x) :
    a * b = b * a := by
  have h := hs a b
  rw [ordAct_one_eq_conj] at h
  exact mul_inv_eq_iff_eq_mul.mp h

end Generic

/-! ### The connected cover -/

section Cover

variable {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a) (k : ℕ)

/-- The unit `u_{n-1} = u_{k+1} : Z → P_{k+1}`, for `n = k + 2`. -/
abbrev uC : C(Z, P hZ hab (k + 1)) := unit hZ hab (k + 1)

/-- The mapping-path total space `M_u` of `u_{n-1}`. -/
abbrev Tot : Set (Z × C(I, P hZ hab (k + 1))) := mappingPath (uC hZ hab k)

/-- The endpoint fibration `M_u → P_{n-1}`. -/
abbrev totProj : C(Tot hZ hab k, P hZ hab (k + 1)) := endpointMap (uC hZ hab k)

/-- The projection `M_u → Z`. -/
abbrev totPr : C(Tot hZ hab k, Z) := mappingPathPr (uC hZ hab k)

/-- **The connected cover `Z⟨n⟩`**, `n = k + 2`: the actual mapping-path fiber of `u_{n-1}` over
the base point of `P_{n-1}`. -/
abbrev Cov : Set (Tot hZ hab k) := fiber (totProj hZ hab k) (base hZ hab (k + 1))

/-- The base point `(z₀, const)` of `Z⟨n⟩`. -/
def covBase : Cov hZ hab k := ⟨mappingPathBase (uC hZ hab k) (unit_base hZ hab (k + 1)), rfl⟩

/-- The base point of `M_u`. -/
abbrev totBase : Tot hZ hab k := (covBase hZ hab k).1

/-- The inclusion `Z⟨n⟩ → M_u`. -/
abbrev covIncl : C(Cov hZ hab k, Tot hZ hab k) := fiberIncl (totProj hZ hab k) (base hZ hab (k + 1))

/-- The map `Z⟨n⟩ → Z`: inclusion into the total space followed by the projection. -/
def coverMap : C(Cov hZ hab k, Z) := (totPr hZ hab k).comp (covIncl hZ hab k)

theorem coverMap_apply (q : Cov hZ hab k) : coverMap hZ hab k q = q.1.1.1 := rfl

/-- **The endpoint map is a Serre fibration.** -/
theorem isSerreFibration_totProj : IsSerreFibration (totProj hZ hab k) :=
  isSerreFibration_endpointMap (uC hZ hab k)

/-- **The endpoint map is a Hurewicz fibration.** -/
theorem isHurewicz_totProj : CompactTest.IsHurewicz.{u} (totProj hZ hab k) :=
  isHurewicz_endpointMap (uC hZ hab k)

/-- The projection `M_u → Z` is bijective on every `πᵢ` at the base point. -/
theorem bijective_map_totPr (i : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) (totPr hZ hab k)
      (rfl : totPr hZ hab k (totBase hZ hab k) = z₀)) :=
  (isCubicalWeakEquivalence_mappingPathPr (uC hZ hab k)).2.2 i _

/-- The constant section sends `z₀` to the base point of `M_u`. -/
theorem const_base : mappingPathConst (uC hZ hab k) z₀ = totBase hZ hab k :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => unit_base hZ hab (k + 1)))

theorem map_const_totPr (i : ℕ) (b : π_ i (Tot hZ hab k) (totBase hZ hab k)) :
    HomotopyGroup.map (N := Fin i) (mappingPathConst (uC hZ hab k)) (const_base hZ hab k)
      (HomotopyGroup.map (N := Fin i) (totPr hZ hab k)
        (rfl : totPr hZ hab k (totBase hZ hab k) = z₀) b) = b := by
  apply (bijective_map_totPr hZ hab k i).1
  exact HomotopyGroup.map_map_of_comp_eq_id _ _ (const_base hZ hab k) rfl
    (mappingPathPr_comp_const _) _

/-- **The endpoint map is `u_* ∘ pr_*` on homotopy groups** at the base point. -/
theorem map_totProj_eq (i : ℕ) (b : π_ i (Tot hZ hab k) (totBase hZ hab k)) :
    HomotopyGroup.map (N := Fin i) (totProj hZ hab k)
        (rfl : totProj hZ hab k (totBase hZ hab k) = base hZ hab (k + 1)) b =
      HomotopyGroup.map (N := Fin i) (uC hZ hab k) (unit_base hZ hab (k + 1))
        (HomotopyGroup.map (N := Fin i) (totPr hZ hab k)
        (rfl : totPr hZ hab k (totBase hZ hab k) = z₀) b) := by
  conv_lhs => rw [← map_const_totPr hZ hab k i b]
  exact congrFun (HomotopyGroup.map_comp_map_of_comp_eq (endpointMap_comp_const _) rfl
    (const_base hZ hab k) (unit_base hZ hab (k + 1))) _

/-- The endpoint map is bijective on `πᵢ` for `i ≤ n - 1`. -/
theorem bijective_map_totProj (i : ℕ) (hi : i ≤ k + 1) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) (totProj hZ hab k)
      (rfl : totProj hZ hab k (totBase hZ hab k) = base hZ hab (k + 1))) := by
  have h : HomotopyGroup.map (N := Fin i) (totProj hZ hab k)
      (rfl : totProj hZ hab k (totBase hZ hab k) = base hZ hab (k + 1)) =
      HomotopyGroup.map (N := Fin i) (uC hZ hab k) (unit_base hZ hab (k + 1)) ∘
        HomotopyGroup.map (N := Fin i) (totPr hZ hab k) rfl :=
    funext (map_totProj_eq hZ hab k i)
  rw [h]
  exact (bijective_map_unit hZ hab (k + 1) i hi).comp (bijective_map_totPr hZ hab k i)

/-- The endpoint map is surjective on `πᵢ` for `i ≤ n`. -/
theorem surjective_map_totProj (i : ℕ) (hi : i ≤ k + 2) :
    Function.Surjective (HomotopyGroup.map (N := Fin i) (totProj hZ hab k)
      (rfl : totProj hZ hab k (totBase hZ hab k) = base hZ hab (k + 1))) := by
  rcases Nat.lt_or_ge i (k + 2) with h | h
  · exact (bijective_map_totProj hZ hab k i (by omega)).2
  · have : Subsingleton (HomotopyGroup (Fin i) (P hZ hab (k + 1))
        (totProj hZ hab k (totBase hZ hab k))) :=
      subsingleton_homotopyGroup_P hZ hab (k + 1) (base hZ hab (k + 1)) i (by omega)
    exact fun _ => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩

/-- `πᵢ Z⟨n⟩ = 0` for `i < n` at the base point (`i = 0` as pointed sets). -/
theorem subsingleton_homotopyGroup_Cov_lt_base (i : ℕ) (hi : i < k + 2) :
    Subsingleton (π_ i (Cov hZ hab k) (covBase hZ hab k)) :=
  PostnikovFibers.subsingleton_fiber_of_injective_of_surjective
    (isSerreFibration_totProj hZ hab k) (covBase hZ hab k) i
    (bijective_map_totProj hZ hab k i (by omega)).1
    (surjective_map_totProj hZ hab k (i + 1) (by omega))

/-- **`Z⟨n⟩` is path connected.** -/
theorem pathConnectedSpace_Cov : PathConnectedSpace (Cov hZ hab k) :=
  PostnikovFibers.pathConnectedSpace_of_subsingleton_pi0 (covBase hZ hab k)
    (subsingleton_homotopyGroup_Cov_lt_base hZ hab k 0 (by omega))

/-- **`Z⟨n⟩` is `(n - 1)`-connected**: `πᵢ Z⟨n⟩ = 0` for `i < n`, at every point. -/
theorem subsingleton_homotopyGroup_Cov_lt (q : Cov hZ hab k) (i : ℕ) (hi : i < k + 2) :
    Subsingleton (π_ i (Cov hZ hab k) q) :=
  have := pathConnectedSpace_Cov hZ hab k
  PostnikovFibers.subsingleton_homotopyGroup_of_joined
    (PathConnectedSpace.joined (covBase hZ hab k) q) i
    (subsingleton_homotopyGroup_Cov_lt_base hZ hab k i hi)

/-- **For `i ≥ n` the inclusion `Z⟨n⟩ → M_u` is bijective on `πᵢ`.** -/
theorem bijective_map_covIncl (i : ℕ) (hi : k + 2 ≤ i) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) (covIncl hZ hab k)
      (rfl : covIncl hZ hab k (covBase hZ hab k) = totBase hZ hab k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact PostnikovFibers.bijective_map_fiberIncl_of (isSerreFibration_totProj hZ hab k)
    (covBase hZ hab k) j
    (by
      have := subsingleton_homotopyGroup_P hZ hab (k + 1) (base hZ hab (k + 1)) (j + 2) (by omega)
      exact fun _ => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩)
    (subsingleton_homotopyGroup_P hZ hab (k + 1) (base hZ hab (k + 1)) (j + 1) (by omega))

/-- `coverMap_* = pr_* ∘ ι_*`. -/
theorem map_coverMap (i : ℕ) (c : π_ i (Cov hZ hab k) (covBase hZ hab k)) :
    HomotopyGroup.map (N := Fin i) (coverMap hZ hab k) rfl c =
      HomotopyGroup.map (N := Fin i) (totPr hZ hab k) rfl
        (HomotopyGroup.map (N := Fin i) (covIncl hZ hab k) rfl c) :=
  (HomotopyGroup.map_comp_apply (totPr hZ hab k) rfl (covIncl hZ hab k) rfl c).symm

/-- **For `i ≥ n`, inclusion followed by projection, `Z⟨n⟩ → M_u → Z`, is bijective on `πᵢ`.** -/
theorem bijective_map_coverMap (i : ℕ) (hi : k + 2 ≤ i) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) (coverMap hZ hab k)
      (rfl : coverMap hZ hab k (covBase hZ hab k) = z₀)) := by
  have h : HomotopyGroup.map (N := Fin i) (coverMap hZ hab k)
      (rfl : coverMap hZ hab k (covBase hZ hab k) = z₀) =
      HomotopyGroup.map (N := Fin i) (totPr hZ hab k) rfl ∘
        HomotopyGroup.map (N := Fin i) (covIncl hZ hab k) rfl :=
    funext (map_coverMap hZ hab k i)
  rw [h]
  exact (bijective_map_totPr hZ hab k i).comp (bijective_map_covIncl hZ hab k i hi)

/-! ### Monodromy on `π_n Z⟨n⟩` -/

/-- `π₁ M_u ≃* π₁ P_{n-1}`, induced by the endpoint map (`n ≥ 2`). -/
def piOneTotEquiv : π_ 1 (Tot hZ hab k) (totBase hZ hab k) ≃* π_ 1 (P hZ hab (k + 1))
    (base hZ hab (k + 1)) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin 1) (totProj hZ hab k)
    (rfl : totProj hZ hab k (totBase hZ hab k) = base hZ hab (k + 1)))
    (bijective_map_totProj hZ hab k 1 (by omega))

theorem piOneTotEquiv_apply (α : π_ 1 (Tot hZ hab k) (totBase hZ hab k)) :
    piOneTotEquiv hZ hab k α = HomotopyGroup.map (N := Fin 1) (totProj hZ hab k)
        (rfl : totProj hZ hab k (totBase hZ hab k) = base hZ hab (k + 1)) α := rfl

/-- **The monodromy action of `π₁ P_{n-1}` on `π_n Z⟨n⟩`**: a base loop class `β` is represented
by the total-space loop class `α = piOneTotEquiv⁻¹ β` (the unique one over `β`), and acts by
the fibre transport along `α` (`Serre.loopAct`: transport a representative sphere of the fiber
while moving its marked point along the closed total-space loop). -/
def baseMonodromy (β : π_ 1 (P hZ hab (k + 1)) (base hZ hab (k + 1)))
    (c : π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k)) :
    π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k) :=
  loopAct (isSerreFibration_totProj hZ hab k) (covBase hZ hab k) (k + 2)
    ((piOneTotEquiv hZ hab k).symm β) c

/-- **Independence of the chosen total loop**: every total-space loop class acts on `π_n Z⟨n⟩`
through its image in `π₁ P_{n-1}`. -/
theorem loopAct_eq_baseMonodromy (α : π_ 1 (Tot hZ hab k) (totBase hZ hab k))
    (c : π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k)) :
    loopAct (isSerreFibration_totProj hZ hab k) (covBase hZ hab k) (k + 2) α c =
      baseMonodromy hZ hab k (HomotopyGroup.map (N := Fin 1) (totProj hZ hab k)
        (rfl : totProj hZ hab k (totBase hZ hab k) = base hZ hab (k + 1)) α) c := by
  exact congrArg (fun a => loopAct (isSerreFibration_totProj hZ hab k) (covBase hZ hab k) (k + 2)
    a c) ((piOneTotEquiv hZ hab k).symm_apply_apply α).symm

/-- The projection of the total loop over `β` is the inverse unit identification of `β`. -/
theorem map_totPr_piOneTotEquiv_symm (β : π_ 1 (P hZ hab (k + 1)) (base hZ hab (k + 1))) :
    HomotopyGroup.map (N := Fin 1) (totPr hZ hab k)
        (rfl : totPr hZ hab k (totBase hZ hab k) = z₀) ((piOneTotEquiv hZ hab k).symm β) =
      (unitEquiv hZ hab (k + 1) 1 (by omega)).symm β := by
  apply (unitEquiv hZ hab (k + 1) 1 (by omega)).injective
  rw [Equiv.apply_symm_apply]
  change HomotopyGroup.map (N := Fin 1) (uC hZ hab k) (unit_base hZ hab (k + 1)) _ = β
  exact (map_totProj_eq hZ hab k 1 _).symm.trans ((piOneTotEquiv hZ hab k).apply_symm_apply β)

/-- **The total-space loop action is the ordinary action**: for every loop class `α` of `M_u`,
`coverMap_* (loopAct α c) = ordAct (pr_* α) (coverMap_* c)`. -/
theorem map_coverMap_loopAct (α : π_ 1 (Tot hZ hab k) (totBase hZ hab k))
    (c : π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k)) :
    HomotopyGroup.map (N := Fin (k + 2)) (coverMap hZ hab k) rfl
        (loopAct (isSerreFibration_totProj hZ hab k) (covBase hZ hab k) (k + 2) α c) =
      ordAct Z z₀ (k + 2) (HomotopyGroup.map (N := Fin 1) (totPr hZ hab k)
        (rfl : totPr hZ hab k (totBase hZ hab k) = z₀) α)
        (HomotopyGroup.map (N := Fin (k + 2)) (coverMap hZ hab k) rfl c) := by
  have h1 := map_fiberIncl_loopAct (isSerreFibration_totProj hZ hab k) (covBase hZ hab k)
    (k + 2) α c
  have h2 := ordAct_natural (totPr hZ hab k) (totBase hZ hab k) (k + 2) α
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (covIncl hZ hab k) rfl c)
  exact (map_coverMap hZ hab k (k + 2) _).trans
    ((congrArg (HomotopyGroup.map (N := Fin (k + 2)) (totPr hZ hab k) rfl) h1).trans
      (h2.symm.trans (congrArg _ (map_coverMap hZ hab k (k + 2) c).symm)))

/-- **Monodromy on `π_n Z⟨n⟩` is the ordinary action of `π₁ Z` on `π_n Z`**, under the inverse
unit identification `π₁ P_{n-1} ≅ π₁ Z`: `coverMap_* (β · c) = (u_*⁻¹ β) · coverMap_* c`. -/
theorem map_coverMap_baseMonodromy (β : π_ 1 (P hZ hab (k + 1)) (base hZ hab (k + 1)))
    (c : π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k)) :
    HomotopyGroup.map (N := Fin (k + 2)) (coverMap hZ hab k) rfl (baseMonodromy hZ hab k β c) =
      ordAct Z z₀ (k + 2) ((unitEquiv hZ hab (k + 1) 1 (by omega)).symm β)
        (HomotopyGroup.map (N := Fin (k + 2)) (coverMap hZ hab k) rfl c) := by
  exact (map_coverMap_loopAct hZ hab k _ c).trans
    (congrArg (fun g => ordAct Z z₀ (k + 2) g
      (HomotopyGroup.map (N := Fin (k + 2)) (coverMap hZ hab k) rfl c))
      (map_totPr_piOneTotEquiv_symm hZ hab k β))

/-- **For simple `Z` the monodromy on `π_n Z⟨n⟩` is trivial.** -/
theorem baseMonodromy_eq_self
    (hs : ∀ (g : π_ 1 Z z₀) (c : π_ (k + 2) Z z₀), ordAct Z z₀ (k + 2) g c = c)
    (β : π_ 1 (P hZ hab (k + 1)) (base hZ hab (k + 1)))
    (c : π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k)) :
    baseMonodromy hZ hab k β c = c := by
  apply (bijective_map_coverMap hZ hab k (k + 2) le_rfl).1
  rw [map_coverMap_baseMonodromy, hs]
  rfl

/-- For simple `Z` every total-space loop acts trivially on `π_n Z⟨n⟩`. -/
theorem loopAct_eq_self
    (hs : ∀ (g : π_ 1 Z z₀) (c : π_ (k + 2) Z z₀), ordAct Z z₀ (k + 2) g c = c)
    (α : π_ 1 (Tot hZ hab k) (totBase hZ hab k))
    (c : π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k)) :
    loopAct (isSerreFibration_totProj hZ hab k) (covBase hZ hab k) (k + 2) α c = c := by
  rw [loopAct_eq_baseMonodromy, baseMonodromy_eq_self hZ hab k hs]

end Cover

end StableAdams.ArithmeticFractureSquare.ConnectedCover
