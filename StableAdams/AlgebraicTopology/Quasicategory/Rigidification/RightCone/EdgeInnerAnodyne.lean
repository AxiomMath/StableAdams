module

public import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornFiltration
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.MappingSpaceComparison
import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornCell
import StableAdams.AlgebraicTopology.Quasicategory.Slice.JoinIdentification
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The right-cone edge is inner anodyne

For every `n`, the edge `n → n + 1` gives an
endpoint-preserving inner anodyne map `Δ[1] ⟶ Rⁿ`.

* `ia_op`: reversal preserves inner anodyne extensions;
* `revSub B`: the reversal of a subcomplex of `Δ[N]`; `ia_revSub`: its inclusion is inner anodyne
  when that of `B` is;
* `Ae N = Δ^{0,…,N-1} ∪ Δ^{N-1,N} ⊆ Δ[N]`; **`ae_ia`**: its inclusion is inner anodyne. For
  `N = m + 2` it is the reversal of the right-horn join domain `(Λ¹[1] ⋆ Δ[m]) ∪ (Δ[1] ⋆ ∅)`
  (`revB_eq`), inner anodyne by the filtration `OrdJoin.hornDom_innerAnodyne`;
* **`rc_edge_inner`**: `rcEdge n : Δ[1] ⟶ Rⁿ` is inner anodyne: a lifting problem against an
  inner fibration is pulled back to `Ae (n + 1) ↪ Δ[n + 1]` along the quotient `Δ[n + 1] → Rⁿ` and
  the collapse `Δ[n + 1] → Δ[1]`, and the lift descends through `hat` (it is constant on the
  collapsed face). `rcEdge_r0`, `rcEdge_r1`: it preserves the endpoints.
-/

open CategoryTheory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.SectionedFibrationClassification

/-! ### Reversal -/

/-- **Reversal preserves inner anodyne extensions.** -/
lemma ia_op {A B : SSet.{u}} {i : A ⟶ B} (hi : innerAnodyneExtensions i) :
    innerAnodyneExtensions (opFunctor.map i) := by
  intro X Y p hp
  have h1 : HasLiftingProperty i (opFunctor.map p) := hi _ ((innerFibrations_op_iff p).2 hp)
  have h2 := (hasLiftingProperty_op_iff i (opFunctor.map p)).2 h1
  exact (HasLiftingProperty.iff_of_arrow_iso_right (opFunctor.map i)
    (CategoryTheory.Arrow.isoMk (opFunctorCompOpFunctorIso.app X) (opFunctorCompOpFunctorIso.app Y)
      (opFunctorCompOpFunctorIso.hom.naturality p).symm)).1 h2

variable {N : ℕ}

/-- The reversal of a subcomplex of `Δ[N]`. -/
def revSub (B : (Δ[N] : SSet.{u}).Subcomplex) : (Δ[N] : SSet.{u}).Subcomplex :=
  B.op.preimage (stdSimplex.opIso.{u} ⦋N⦌).inv

/-- The reversal map `Bᵒᵖ ⟶ rev B`. -/
noncomputable def revLift (B : (Δ[N] : SSet.{u}).Subcomplex) :
    (B : SSet.{u}).op ⟶ (revSub B : SSet.{u}) :=
  Subcomplex.lift (opFunctor.map B.ι ≫ (stdSimplex.opIso ⦋N⦌).hom) (by
    rintro U _ ⟨x, rfl⟩
    change ((stdSimplex.opIso ⦋N⦌).inv.app U ((stdSimplex.opIso ⦋N⦌).hom.app U
      ((opFunctor.map B.ι).app U x))) ∈ B.op.obj U
    rw [← NatTrans.comp_app_apply, Iso.hom_inv_id, NatTrans.id_app, types_id_apply]
    exact x.2)

instance isIso_revLift (B : (Δ[N] : SSet.{u}).Subcomplex) : IsIso (revLift B) := by
  have : ∀ U, IsIso ((revLift B).app U) := fun U => by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun z => ?_⟩
    · have h' := congrArg (fun w => ((stdSimplex.opIso ⦋N⦌).inv.app U w.1)) h
      simp only at h'
      change (stdSimplex.opIso ⦋N⦌).inv.app U ((stdSimplex.opIso ⦋N⦌).hom.app U _) =
        (stdSimplex.opIso ⦋N⦌).inv.app U ((stdSimplex.opIso ⦋N⦌).hom.app U _) at h'
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Iso.hom_inv_id] at h'
      exact Subtype.ext h'
    · refine ⟨⟨_, z.2⟩, Subtype.ext ?_⟩
      change (stdSimplex.opIso ⦋N⦌).hom.app U ((stdSimplex.opIso ⦋N⦌).inv.app U z.1) = z.1
      rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app, types_id_apply]
  exact NatIso.isIso_of_isIso_app _

/-- Reversal of a subcomplex inclusion. -/
noncomputable def revArrowIso (B : (Δ[N] : SSet.{u}).Subcomplex) :
    CategoryTheory.Arrow.mk (opFunctor.map B.ι) ≅ CategoryTheory.Arrow.mk (revSub B).ι :=
  CategoryTheory.Arrow.isoMk (asIso (revLift B)) (stdSimplex.opIso ⦋N⦌) rfl

lemma ia_revSub {B : (Δ[N] : SSet.{u}).Subcomplex} (h : innerAnodyneExtensions B.ι) :
    innerAnodyneExtensions (revSub B).ι :=
  (innerAnodyneExtensions.arrow_mk_iso_iff (revArrowIso B)).1 (ia_op h)

lemma mem_revSub (B : (Δ[N] : SSet.{u}).Subcomplex) {d : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d⦌) :
    x ∈ (revSub B).obj _ ↔
      SSet.opObjEquiv ((stdSimplex.opIso.{u} ⦋N⦌).inv.app _ x) ∈ B.obj _ := Iff.rfl

lemma rev_apply {d : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (SSet.opObjEquiv ((stdSimplex.opIso.{u} ⦋N⦌).inv.app _ x) : (Δ[N] : SSet.{u}) _⦋d⦌) i =
      (x i.rev).rev := by
  simp only [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]

/-! ### The domain `Δ^{0,…,N-1} ∪ Δ^{N-1,N}` -/

/-- `Ae N = Δ^{0,…,N-1} ∪ Δ^{N-1,N} ⊆ Δ[N]`. -/
def Ae (N : ℕ) : (Δ[N] : SSet.{u}).Subcomplex :=
  stdSimplex.face (Finset.univ.filter fun v : Fin (N + 1) => v.val < N) ⊔
    stdSimplex.face (Finset.univ.filter fun v : Fin (N + 1) => N - 1 ≤ v.val)

lemma mem_Ae {d : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d⦌) :
    x ∈ (Ae N).obj _ ↔ (∀ i, (x i).val < N) ∨ (∀ i, N - 1 ≤ (x i).val) := by
  change x ∈ (stdSimplex.face _).obj _ ∨ x ∈ (stdSimplex.face _).obj _ ↔ _
  simp only [stdSimplex.mem_face_iff, Finset.mem_filter, Finset.mem_univ, true_and]

lemma face_le_bot_iff {n : ℕ} (P : Finset (Fin (n + 1))) :
    stdSimplex.face.{u} P ≤ ⊥ ↔ P = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact h _ ((stdSimplex.obj₀Equiv_symm_mem_face_iff P j).2 hj)
  · rintro rfl
    rw [stdSimplex.face_empty]

open OrdJoin in
/-- **The reversal of `(Λ¹[1] ⋆ Δ[m]) ∪ (Δ[1] ⋆ ∅)` is `Ae (m + 2)`.** -/
lemma revB_eq (m : ℕ) :
    revSub (hornDom (r := 1) (m := m) 1 ⊤ ⊥ : (Δ[1 + 1 + m] : SSet.{u}).Subcomplex) =
      Ae (1 + 1 + m) := by
  ext ⟨⟨d⟩⟩ x
  rw [mem_revSub, mem_hornDom, mem_Ae, face_le_bot_iff,
    OrdJoin.face_le_horn_iff (by omega)]
  set z := (SSet.opObjEquiv ((stdSimplex.opIso.{u} ⦋1 + 1 + m⦌).inv.app _ x) :
    (Δ[1 + 1 + m] : SSet.{u}) _⦋d⦌)
  have hz : ∀ i, z i = (x i.rev).rev := rev_apply x
  have hzv : ∀ i, (z i).val = 1 + 1 + m - (x i.rev).val := fun i => by
    rw [hz, Fin.val_rev]; omega
  have key1 : (∃ j : Fin 2, j ≠ 1 ∧ j ∉ preSet (stdSimplex.objEquiv z)) ↔
      ∀ i, (x i).val < 1 + 1 + m := by
    constructor
    · rintro ⟨j, hj1, hj⟩ i
      have hj0 : j = 0 := by omega
      subst hj0
      by_contra hc
      apply hj
      rw [mem_preSet]
      refine ⟨i.rev, Fin.ext ?_⟩
      change (z i.rev).val = 0
      rw [hzv, Fin.rev_rev]
      have := (x i).isLt
      omega
    · intro h
      refine ⟨0, by decide, fun hm => ?_⟩
      obtain ⟨k, hk⟩ := (mem_preSet _ _).1 hm
      have hk' : (z k).val = 0 := congrArg Fin.val hk
      rw [hzv] at hk'
      have := h k.rev
      omega
  have key2 : sufSet (stdSimplex.objEquiv z) = ∅ ↔ ∀ i, 1 + 1 + m - 1 ≤ (x i).val := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h i
      by_contra hc
      apply h ⟨(z i.rev).val - 2, by have := (z i.rev).isLt; omega⟩
      rw [mem_sufSet]
      refine ⟨i.rev, Fin.ext ?_⟩
      change (z i.rev).val = 1 + 1 + ((z i.rev).val - 2)
      rw [hzv, Fin.rev_rev]
      have := (x i).isLt
      omega
    · intro h j hj
      obtain ⟨k, hk⟩ := (mem_sufSet _ _).1 hj
      have hk' : (z k).val = 1 + 1 + j.val := congrArg Fin.val hk
      rw [hzv] at hk'
      have := h k.rev
      omega
  rw [key1, key2]
  constructor
  · rintro (⟨h, -⟩ | h)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, le_top⟩
    · exact Or.inr h

lemma Ae_one : Ae.{u} 1 = ⊤ := by
  ext ⟨⟨d⟩⟩ x
  change x ∈ (Ae 1).obj (op ⦋d⦌) ↔ True
  rw [mem_Ae, iff_true]
  exact Or.inr fun i => Nat.zero_le _

/-- **`Δ^{0,…,N-1} ∪ Δ^{N-1,N} ↪ Δ[N]` is inner anodyne** (`N ≥ 1`). -/
theorem ae_ia (n : ℕ) : innerAnodyneExtensions (Ae.{u} (n + 1)).ι := by
  cases n with
  | zero =>
    rw [Ae_one]
    exact innerAnodyneExtensions.of_isIso _
  | succ m =>
    rw [show m + 1 + 1 = 1 + 1 + m by omega, ← revB_eq]
    apply ia_revSub
    have h := OrdJoin.hornDom_innerAnodyne (r := 1) (m := m) (1 : Fin 2) (by decide)
      (bot_le : (⊥ : (Δ[m] : SSet.{u}).Subcomplex) ≤ ⊤)
    have e : Subcomplex.homOfLE (OrdJoin.hornDom_le (1 : Fin 2) ⊤ (bot_le :
        (⊥ : (Δ[m] : SSet.{u}).Subcomplex) ≤ ⊤)) ≫ (OrdJoin.join ⊤ ⊤ :
          (Δ[1 + 1 + m] : SSet.{u}).Subcomplex).ι = (OrdJoin.hornDom (r := 1) 1 ⊤ ⊥).ι := rfl
    rw [← e]
    refine innerAnodyneExtensions.comp_mem _ _ h ?_
    rw [OrdJoin.join_top_top]
    exact innerAnodyneExtensions.of_isIso _

/-! ### The edge, the collapse and the quotient -/

variable (n : ℕ)

/-- The collapse `[n + 1] → [1]` (the tip to `1`, all else to `0`). -/
def kap : ⦋n + 1⦌ ⟶ ⦋1⦌ := extT (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)

/-- The edge `n → n + 1`. -/
def eE : ⦋1⦌ ⟶ ⦋n + 1⦌ := extT (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))

lemma eE_last : (eE n).toOrderHom (Fin.last 1) = Fin.last (n + 1) := extT_last _

/-- **The right-cone edge** `Δ[1] ⟶ Rⁿ`, `n → n + 1`. -/
noncomputable def rcEdge : (Δ[1] : SSet.{u}) ⟶ RC.{u} n :=
  yonedaEquiv.symm (ts (eE n) (eE_last n))

/-- The quotient `Δ[n + 1] ⟶ Rⁿ`. -/
noncomputable def rcQ : (Δ[n + 1] : SSet.{u}) ⟶ RC.{u} n := yonedaEquiv.symm (topR n)

lemma kap_apply (v : Fin (n + 2)) :
    (kap n).toOrderHom v = if v = Fin.last (n + 1) then 1 else 0 := by
  induction v using Fin.lastCases with
  | last => rw [ite_eq_left rfl]; exact extT_last _
  | cast v =>
    rw [ite_eq_right (Fin.castSucc_ne_last v)]
    exact extT_castSucc _ v

lemma eE_apply (w : Fin 2) :
    (eE n).toOrderHom w = if w = 1 then Fin.last (n + 1) else (Fin.last n).castSucc := by
  induction w using Fin.lastCases with
  | last => rw [ite_eq_left (show Fin.last 1 = (1 : Fin 2) from rfl)]; exact extT_last _
  | cast w =>
    obtain rfl : w = 0 := Subsingleton.elim _ _
    rw [ite_eq_right (by decide)]
    exact extT_castSucc _ 0

variable {n}

/-- On `Ae`, `κ ≫ e` does not change the simplex up to the quotient. -/
lemma kap_eE_of_edge {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 1⦌) (h : ∀ i, n + 1 - 1 ≤ (g.toOrderHom i).val) :
    g ≫ kap n ≫ eE n = g := by
  ext i : 3
  change (eE n).toOrderHom ((kap n).toOrderHom (g.toOrderHom i)) = g.toOrderHom i
  rw [kap_apply, eE_apply]
  have hi : n ≤ (g.toOrderHom i).val := by have := h i; omega
  have hl : (g.toOrderHom i).val < n + 2 := (g.toOrderHom i).isLt
  by_cases hg : g.toOrderHom i = Fin.last (n + 1)
  · rw [ite_eq_left hg, ite_eq_left rfl, hg]
  · rw [ite_eq_right hg, ite_eq_right (by decide)]
    apply Fin.ext
    have : (g.toOrderHom i).val ≠ n + 1 := fun e => hg (Fin.ext e)
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- **The quotient and the edge agree on `Ae`.** -/
lemma ae_square : (Ae.{u} (n + 1)).ι ≫ rcQ n =
    (Ae.{u} (n + 1)).ι ≫ SSet.stdSimplex.map (kap n) ≫ rcEdge n := by
  ext ⟨⟨d⟩⟩ ⟨x, hx⟩
  change (RC.{u} n).map (stdSimplex.objEquiv x).op (topR n) =
    (RC.{u} n).map (stdSimplex.objEquiv x ≫ kap n).op (ts (eE n) (eE_last n))
  rw [mem_Ae] at hx
  rcases hx with h | h
  · have h1 : ¬ (stdSimplex.objEquiv x ≫ 𝟙 _).toOrderHom (Fin.last d) = Fin.last (n + 1) := by
      intro e
      have := h (Fin.last d)
      change ((stdSimplex.objEquiv x).toOrderHom (Fin.last d)).val < n + 1 at this
      rw [show (stdSimplex.objEquiv x ≫ 𝟙 _) = stdSimplex.objEquiv x from
        Category.comp_id _] at e
      rw [e] at this
      simp at this
    have h2 : ¬ ((stdSimplex.objEquiv x ≫ kap n) ≫ eE n).toOrderHom (Fin.last d) =
        Fin.last (n + 1) := by
      intro e
      change (eE n).toOrderHom ((kap n).toOrderHom _) = _ at e
      rw [kap_apply, ite_eq_right] at e
      · rw [eE_apply, ite_eq_right (by decide)] at e
        exact Fin.castSucc_ne_last _ e
      · intro e'
        have := h (Fin.last d)
        change ((stdSimplex.objEquiv x).toOrderHom (Fin.last d)).val < n + 1 at this
        rw [e'] at this
        simp at this
    exact (map_ts_neg _ _ _ h1).trans (map_ts_neg _ _ _ h2).symm
  · have e : (stdSimplex.objEquiv x ≫ kap n) ≫ eE n = stdSimplex.objEquiv x ≫ 𝟙 _ := by
      rw [Category.assoc, kap_eE_of_edge _ h, Category.comp_id]
    have ht : topR.{u} n = ts (𝟙 ⦋n + 1⦌) (by simp) := rfl
    rw [ht]
    by_cases hc : (stdSimplex.objEquiv x ≫ 𝟙 _).toOrderHom (Fin.last d) = Fin.last (n + 1)
    · rw [map_ts_pos _ _ _ hc, map_ts_pos _ _ _ (by rw [e]; exact hc)]
      exact ts_eq e.symm _ _
    · rw [map_ts_neg _ _ _ hc, map_ts_neg _ _ _ (by rw [e]; exact hc)]

/-! ### The edge preserves the endpoints -/

lemma rcEdge_vertex (w : Fin 2) :
    (rcEdge.{u} n).app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ w)) =
      (RC.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ w).op (ts (eE n) (eE_last n)) := rfl

lemma rcEdge_r0 : (rcEdge.{u} n).app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    = r0 n := by
  rw [rcEdge_vertex]
  refine map_ts_neg _ _ _ fun e => ?_
  change (eE n).toOrderHom 0 = _ at e
  rw [eE_apply, ite_eq_right (by decide)] at e
  exact Fin.castSucc_ne_last _ e

lemma rcEdge_r1 : (rcEdge.{u} n).app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    = r1 n := by
  rw [rcEdge_vertex, map_ts_pos _ _ _ (by
    change (eE n).toOrderHom 1 = _
    rw [eE_apply, ite_eq_left rfl])]
  refine ts_eq ?_ _ _
  ext t : 3
  obtain rfl : t = 0 := Subsingleton.elim _ _
  change (eE n).toOrderHom 1 = Fin.last (n + 1)
  rw [eE_apply, ite_eq_left rfl]

/-! ### The lifting property -/

section Lift

variable {X Y : SSet.{u}} (p : X ⟶ Y) (a : (Δ[1] : SSet.{u}) ⟶ X) (b : RC.{u} n ⟶ Y)

lemma app_objEquiv_symm {k : ℕ} (τ : (Δ[k] : SSet.{u}) ⟶ X) {d : ℕ} (g : ⦋d⦌ ⟶ ⦋k⦌) :
    τ.app _ (stdSimplex.objEquiv.symm g) = X.map g.op (yonedaEquiv τ) := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply τ]
  rfl

end Lift

/-- The edge `n → n + 1` is an inner anodyne map
`Δ[1] ⟶ Rⁿ`. -/
theorem rc_edge_inner (n : ℕ) : innerAnodyneExtensions (rcEdge.{u} n) := by
  intro X Y p hp
  have hAp : HasLiftingProperty (Ae.{u} (n + 1)).ι p := ae_ia n _ hp
  constructor
  intro a b sq
  have sq' : CommSq ((Ae.{u} (n + 1)).ι ≫ SSet.stdSimplex.map (kap n) ≫ a) (Ae.{u} (n + 1)).ι p
      (rcQ n ≫ b) := ⟨by
    rw [← Category.assoc (Ae.{u} (n + 1)).ι (rcQ n) b, ae_square]
    simp only [Category.assoc, sq.w]⟩
  let τ := sq'.lift
  let σ := yonedaEquiv τ
  have hτA : ∀ {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 1⦌) (hg : stdSimplex.objEquiv.symm g ∈ (Ae.{u} (n + 1)).obj _),
      X.map g.op σ = a.app _ (stdSimplex.objEquiv.symm (g ≫ kap n)) := by
    intro d g hg
    rw [← app_objEquiv_symm τ g]
    exact congrArg (fun f => f.app _ (⟨_, hg⟩ : ((Ae.{u} (n + 1) : SSet.{u})) _⦋d⦌)) sq'.fac_left
  let x0 := a.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
  let x1 := a.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
  have hini : X.map (StableAdams.SectionedFibrationClassification.MappingSpace.ini n).op σ = StableAdams.SectionedFibrationClassification.MappingSpace.cst n x0 := by
    rw [hτA _ (by
      rw [mem_Ae]
      refine Or.inl fun i => ?_
      change ((Fin.last _).succAbove i).val < n + 1
      rw [Fin.succAbove_last]
      exact i.isLt)]
    have e : StableAdams.SectionedFibrationClassification.MappingSpace.ini n ≫ kap n =
        SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
      ext i : 3
      change (kap n).toOrderHom ((Fin.last _).succAbove i) = 0
      rw [Fin.succAbove_last, kap_apply, ite_eq_right (Fin.castSucc_ne_last i)]
    rw [e]
    change a.app _ ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) = _
    rw [NatTrans.naturality_apply]
    rfl
  have hfin : X.map (StableAdams.SectionedFibrationClassification.MappingSpace.fin n).op σ = x1 := by
    rw [hτA _ (by
      rw [mem_Ae]
      refine Or.inr fun i => ?_
      change n + 1 - 1 ≤ (Fin.last (n + 1)).val
      simp)]
    congr 2
    ext i : 3
    change (kap n).toOrderHom (Fin.last _) = 1
    rw [kap_apply, ite_eq_left rfl]
  let s : (StableAdams.SectionedFibrationClassification.MappingSpace.RMap x0 x1).obj (op ⦋n⦌) := ⟨σ, hini, hfin⟩
  refine ⟨⟨{ l := hatR s, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, rcEdge, Equiv.apply_symm_apply, hatR_app_ts]
    change X.map (eE n).op σ = _
    rw [hτA _ (by
      rw [mem_Ae]
      refine Or.inr fun i => ?_
      change n + 1 - 1 ≤ ((eE n).toOrderHom i).val
      rw [eE_apply]
      split_ifs <;> simp)]
    have e : eE n ≫ kap n = 𝟙 _ := by
      ext i : 3
      change (kap n).toOrderHom ((eE n).toOrderHom i) = i
      rw [eE_apply, kap_apply]
      by_cases hi : i = 1
      · rw [ite_eq_left hi, ite_eq_left rfl, hi]
      · rw [ite_eq_right hi, ite_eq_right (Fin.castSucc_ne_last _)]
        apply Fin.ext
        have h1 : i.val < 2 := i.isLt
        have h2 : i.val ≠ 1 := fun h => hi (Fin.ext h)
        change 0 = i.val
        omega
    rw [e]
    exact (app_objEquiv_symm a (𝟙 _)).trans (by rw [op_id, Functor.map_id_apply])
  · refine rc_hom_ext ?_ ?_
    · change p.app _ ((hatR s).app _ (r0 n)) = b.app _ (r0 n)
      rw [hatR_r0, ← rcEdge_r0]
      change p.app _ x0 = (rcEdge n ≫ b).app _ _
      rw [← sq.w]
      rfl
    · change p.app _ ((hatR s).app _ (topR n)) = b.app _ (topR n)
      rw [hatR_top]
      have h := congrArg (fun f => f.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) sq'.fac_right
      change p.app _ (τ.app _ _) = b.app _ ((rcQ n).app _ _) at h
      rw [app_objEquiv_symm τ, op_id, Functor.map_id_apply] at h
      refine h.trans ?_
      congr 1
      change (RC.{u} n).map (𝟙 ⦋n + 1⦌).op (topR n) = topR n
      rw [op_id, Functor.map_id_apply]

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
