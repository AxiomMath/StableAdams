module

public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.KanFiberContraction
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Relative nerves over a simplex contract onto the last fiber

For a diagram `Z : P ⥤ sSet` on a preorder with a greatest element `⊤` (no Kan condition), the
inclusion of the top fiber `Z(⊤) → R_P Z` has an explicit simplicial retraction
`ρ(b, y) = Z(b(q) → ⊤) y_{[q]}` and an explicit homotopy to the identity fixing that fiber: for a flag
`ε : [q] → [1]` put `v(k) = b(k)` if `ε(k) = 0` and `v(k) = ⊤` otherwise, and give the new simplex the data
`J ↦ y_J` followed by `Z(b(max J) → v(max J))`. At the all-zero flag this is the identity, at the all-one
flag the retraction followed by the inclusion, and it is constant on the top fiber. Applied to
`P = [r]` and a base simplex `τ : [r] → B`, `R_{[r]}(τ^* Y)` is the pullback of `R_B Y` along `τ`
(`baseMap_isPullback`), so this is the last-fiber contraction of `(R_B Y)_τ`.
-/

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification

universe u

namespace RelNerve

variable {P : Type u} [Preorder P] [OrderTop P] (Z : P ⥤ SSet.{u})

/-- The chain `v(k) = b(k)` if `ε(k) = 0`, else `⊤`. -/
def vchain {q : ℕ} (b : ComposableArrows P q) (ε : ⦋q⦌ ⟶ ⦋1⦌) : ComposableArrows P q :=
  Monotone.functor (f := fun k => if ε.toOrderHom k = 0 then b.obj k else ⊤) (by
    intro k k' h
    dsimp only
    split_ifs with h1 h2 h2
    · exact leOfHom (b.map (homOfLE h))
    · exact le_top
    · exfalso
      have hk := ε.toOrderHom.monotone h
      rw [h2] at hk
      exact h1 (nonpos_iff_eq_zero.1 hk)
    · exact le_rfl)

lemma vchain_obj {q : ℕ} (b : ComposableArrows P q) (ε : ⦋q⦌ ⟶ ⦋1⦌) (k : Fin (q + 1)) :
    (vchain b ε).obj k = if ε.toOrderHom k = 0 then b.obj k else ⊤ := rfl

lemma le_vchain {q : ℕ} (b : ComposableArrows P q) (ε : ⦋q⦌ ⟶ ⦋1⦌) (k : Fin (q + 1)) :
    b.obj k ≤ (vchain b ε).obj k := by
  rw [vchain_obj]; split_ifs
  · exact le_rfl
  · exact le_top

variable {Z}

/-- In a preorder, composites of transports are transports. -/
lemma map_comp_eq {a b c : P} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) : Z.map f ≫ Z.map g = Z.map h := by
  rw [← Z.map_comp]; exact congrArg Z.map (Subsingleton.elim _ _)

/-- **The homotopy family**: last-vertex values `Z(b(β m') → v(β m')) (ev s β)`. -/
noncomputable def hFam {q : ℕ} (s : Simp Z q) (ε : ⦋q⦌ ⟶ ⦋1⦌) : LVFam Z (vchain s.b ε) where
  z β := (Z.map (homOfLE (le_vchain s.b ε _))).app _ (ev s β)
  nat β θ := by
    rw [← NatTrans.naturality_apply, ev_map]
    change ((tr Z s.b _ ≫ Z.map (homOfLE (le_vchain s.b ε _))).app _ _) =
      ((Z.map (homOfLE (le_vchain s.b ε _)) ≫ tr Z (vchain s.b ε) _).app _ _)
    rw [map_comp_eq, map_comp_eq (homOfLE (le_vchain s.b ε _)) (((vchain s.b ε).map _))
      (homOfLE ((le_vchain s.b ε _).trans (leOfHom ((vchain s.b ε).map (homOfLE
        (β.toOrderHom.monotone (Fin.le_last (θ.toOrderHom (Fin.last _))))))))) ]

/-- The homotopy on simplices. -/
noncomputable def hSimp {q : ℕ} (s : Simp Z q) (ε : ⦋q⦌ ⟶ ⦋1⦌) : Simp Z q := (hFam s ε).toSimp

lemma hSimp_b {q : ℕ} (s : Simp Z q) (ε : ⦋q⦌ ⟶ ⦋1⦌) : (hSimp s ε).b = vchain s.b ε := rfl

lemma ev_hSimp {q m' : ℕ} (s : Simp Z q) (ε : ⦋q⦌ ⟶ ⦋1⦌) (β : ⦋m'⦌ ⟶ ⦋q⦌) :
    ev (hSimp s ε) β = (Z.map (homOfLE (le_vchain s.b ε _))).app _ (ev s β) := LVFam.ev_toSimp _ β

/-! ### Endpoint and naturality lemmas -/

lemma heq_map_app {a a' : P} (e : a = a') (h : a ⟶ a') {U : SimplexCategoryᵒᵖ} (x : (Z.obj a).obj U) :
    HEq ((Z.map h).app U x) x := by
  subst e
  rw [Subsingleton.elim h (𝟙 a), Z.map_id]
  rfl

lemma heq_map_app₂ {a b b' : P} (e : b = b') (h : a ⟶ b) (h' : a ⟶ b') {U : SimplexCategoryᵒᵖ}
    (x : (Z.obj a).obj U) : HEq ((Z.map h).app U x) ((Z.map h').app U x) := by
  subst e
  rw [Subsingleton.elim h h']

lemma vchain_whisker {q q' : ℕ} (b : ComposableArrows P q) (ε : ⦋q⦌ ⟶ ⦋1⦌) (θ : ⦋q'⦌ ⟶ ⦋q⦌) :
    vchain (b.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor) (θ ≫ ε) =
      (vchain b ε).whiskerLeft (SimplexCategory.toCat.map θ).toFunctor :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

lemma vchain_zero {q : ℕ} (b : ComposableArrows P q) (ε : ⦋q⦌ ⟶ ⦋1⦌) (hε : ∀ k, ε.toOrderHom k = 0) :
    vchain b ε = b :=
  CategoryTheory.Functor.ext (fun k => by rw [vchain_obj, ite_eq_left (hε k)]) (fun _ _ _ => Subsingleton.elim _ _)

lemma vchain_one {q : ℕ} (b : ComposableArrows P q) (ε : ⦋q⦌ ⟶ ⦋1⦌) (hε : ∀ k, ε.toOrderHom k = 1) :
    vchain b ε = (Functor.const _).obj ⊤ :=
  CategoryTheory.Functor.ext (fun k => by rw [vchain_obj, ite_eq_right (by rw [hε k]; decide)]; rfl) (fun _ _ _ => Subsingleton.elim _ _)

lemma vchain_const_top {q : ℕ} (ε : ⦋q⦌ ⟶ ⦋1⦌) :
    vchain ((Functor.const (Fin (q + 1))).obj (⊤ : P)) ε = (Functor.const _).obj ⊤ :=
  CategoryTheory.Functor.ext (fun k => by rw [vchain_obj]; split_ifs <;> rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- **The homotopy is simplicial.** -/
lemma hSimp_mapSimp {q q' : ℕ} (s : Simp Z q) (ε : ⦋q⦌ ⟶ ⦋1⦌) (θ : ⦋q'⦌ ⟶ ⦋q⦌) :
    hSimp (mapSimp Z θ s) (θ ≫ ε) = mapSimp Z θ (hSimp s ε) := by
  refine ext_ev (vchain_whisker s.b ε θ) fun m' β => ?_
  rw [ev_hSimp, ev_comp, ev_comp, ev_hSimp]
  exact HEq.rfl

/-- The top value of a fiber simplex. -/
lemma topv_fiberSimp {c : P} {q : ℕ} (x : (Z.obj c).obj (op ⦋q⦌)) : topv (fiberSimp Z c x) = x := by
  change (tr Z ((Functor.const _).obj c) (Fin.le_last _)).app _
    ((stdSimplex.face Finset.univ).ι.app _ (fs _ (𝟙 _) (fun _ => Finset.mem_univ _)) |>
      (yonedaEquiv.symm x).app _) = x
  change (Z.map (𝟙 c)).app _ _ = x
  rw [Z.map_id]
  change (yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm (𝟙 _)) = x
  exact (yonedaEquiv_symm_app_objEquiv_symm x (𝟙 _)).trans (by rw [op_id, Functor.map_id_apply])

/-- The last-vertex values of a fiber simplex are its restrictions. -/
lemma ev_fiberSimp {c : P} {q m' : ℕ} (x : (Z.obj c).obj (op ⦋q⦌)) (β : ⦋m'⦌ ⟶ ⦋q⦌) :
    ev (fiberSimp Z c x) β = (Z.obj c).map β.op x := by
  change topv (mapSimp Z β (fiberSimp Z c x)) = _
  have := congrArg (fun F => F x) ((fiberIncl Z c).naturality β.op)
  change fiberSimp Z c ((Z.obj c).map β.op x) = mapSimp Z β (fiberSimp Z c x) at this
  exact eq_of_heq ((topv_heq this).symm.trans (heq_of_eq (topv_fiberSimp _)))

variable (Z)

/-- **The retraction** `ρ(b, y) = Z(b(q) → ⊤) y_{[q]}`. -/
noncomputable def retr : RN Z ⟶ Z.obj ⊤ where
  app U := ↾fun s => (Z.map (homOfLE (le_top : (s : Simp Z U.unop.len).b.obj (Fin.last _) ≤ ⊤))).app _
    (topv (s : Simp Z U.unop.len))
  naturality U V θ := by
    ext s
    change (Z.map (homOfLE le_top)).app _ (topv (mapSimp Z θ.unop s)) =
      (Z.obj ⊤).map θ ((Z.map (homOfLE le_top)).app _ (topv (s : Simp Z U.unop.len)))
    rw [← NatTrans.naturality_apply]
    erw [topv_map]
    change _ = ((tr Z (s : Simp Z U.unop.len).b _ ≫ Z.map (homOfLE le_top)).app _ _)
    rw [map_comp_eq _ _ (homOfLE le_top)]
    rfl

/-- **The homotopy** `H : R Z × Δ[1] → R Z`. -/
noncomputable def homot : RN Z ⊗ Δ[1] ⟶ RN Z where
  app U := ↾fun p => hSimp (p.1 : Simp Z U.unop.len) (stdSimplex.objEquiv (p.2 : (Δ[1] : SSet.{u}).obj U))
  naturality U V θ := by
    ext p
    exact hSimp_mapSimp (Z := Z) (p.1 : Simp Z U.unop.len) (stdSimplex.objEquiv (p.2 : (Δ[1] : SSet.{u}).obj U)) θ.unop

open KanFib in
/-- **The top fiber is a deformation retract of the relative nerve**, for any diagram (no Kan
condition): `ρ` retracts the inclusion, `H` is a homotopy from the identity to the inclusion after `ρ`,
and `H` is constant on the top fiber. -/
theorem top_contraction :
    fiberIncl Z ⊤ ≫ retr Z = 𝟙 _ ∧ endIncl (RN Z) 0 ≫ homot Z = 𝟙 _ ∧
      endIncl (RN Z) 1 ≫ homot Z = retr Z ≫ fiberIncl Z ⊤ ∧
      (fiberIncl Z ⊤ ▷ Δ[1]) ≫ homot Z = fst _ _ ≫ fiberIncl Z ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext U x
    exact eq_of_heq ((heq_map_app (Z := Z) rfl _ _).trans (heq_of_eq (topv_fiberSimp (Z := Z) (c := ⊤) x)))
  · ext U s
    change hSimp (s : Simp Z U.unop.len) (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op (vtx 0))) = s
    have hε : ∀ k, (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op (vtx 0))).toOrderHom k = 0 :=
      fun k => objEquiv_vtx_apply _ k
    refine ext_ev (vchain_zero _ _ hε) fun m' β => ?_
    refine (heq_of_eq (ev_hSimp _ _ _)).trans ?_
    exact heq_map_app (by rw [vchain_obj, ite_eq_left (hε _)]) _ _
  · ext U s
    change hSimp (s : Simp Z U.unop.len) (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op (vtx 1))) =
      fiberSimp Z ⊤ ((Z.map (homOfLE le_top)).app _ (topv (s : Simp Z U.unop.len)))
    have hε : ∀ k, (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op (vtx 1))).toOrderHom k = 1 :=
      fun k => objEquiv_vtx_apply _ k
    refine ext_ev (vchain_one _ _ hε) fun m' β => ?_
    refine (heq_of_eq (ev_hSimp _ _ _)).trans ?_
    rw [ev_fiberSimp, ← NatTrans.naturality_apply]
    erw [topv_map]
    change HEq _ ((tr Z (s : Simp Z U.unop.len).b _ ≫ Z.map (homOfLE le_top)).app _ _)
    rw [map_comp_eq _ _ (homOfLE le_top)]
    change HEq ((Z.map (homOfLE (le_vchain _ _ _))).app _ (ev _ β)) ((Z.map (homOfLE le_top)).app _ (ev _ β))
    have e : (vchain (s : Simp Z U.unop.len).b (stdSimplex.objEquiv
        ((Δ[1] : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op (vtx 1)))).obj (β.toOrderHom (Fin.last m')) = ⊤ := by
      rw [vchain_obj, ite_eq_right (by rw [hε _]; decide)]
    exact heq_map_app₂ e _ _ _
  · ext U ⟨x, ε⟩
    change hSimp (fiberSimp Z ⊤ x) (stdSimplex.objEquiv ε) = fiberSimp Z ⊤ x
    refine ext_ev (vchain_const_top _) fun m' β => ?_
    refine (heq_of_eq (ev_hSimp _ _ _)).trans ?_
    exact heq_map_app (by rw [vchain_obj]; split_ifs <;> rfl) _ _

end RelNerve

end StableAdams.SectionedFibrationClassification
