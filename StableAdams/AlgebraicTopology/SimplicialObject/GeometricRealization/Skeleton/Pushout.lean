module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingMap
public import StableAdams.Topology.Homotopy.Cofibration.Pushout
import Mathlib.Algebra.Order.Star.Int
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The skeletal pushout squares (`proper-simplicial-skeletal-coend`, part 2)

For a simplicial CGWH space `Z` and `n : ℕ`, the actual ordinary quotient `Q_n(Z)` is the ordinary
pushout of `Q_{n-1}(Z) ← P_n(Z) ⊂ Zₙ × Δⁿ` along the attaching map `φ`:

* **`skelHomeo : NDR.Pushout (phi hZ n) ≃ₜ QT Z n`**, with `inX ↦` the stage inclusion and
  `inB ↦` the class of the top-dimensional generator (`skelHomeo_inX`, `skelHomeo_inB`);
* its inverse is defined on all generators of `Q_n`, so it respects **every** relation of the
  truncated coend, including the non-identity endomorphisms of `[n]` (which are neither injective
  nor surjective: `not_injective_of_ne_id`), the face relations and the proper degeneracies.
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}

/-! ### Ordinal facts -/

theorem not_surjective_of_len_lt {a b : SimplexCategory} (α : a ⟶ b) (h : a.len < b.len) :
    ¬ Function.Surjective α := by
  intro hs
  have := Fintype.card_le_of_surjective _ hs
  simp at this
  omega

theorem not_injective_of_len_lt {a b : SimplexCategory} (α : a ⟶ b) (h : b.len < a.len) :
    ¬ Function.Injective α := by
  intro hi
  have := Fintype.card_le_of_injective _ hi
  simp at this
  omega

/-- A non-identity endomorphism of `[n]` is not injective. -/
theorem not_injective_of_ne_id {a : SimplexCategory} (α : a ⟶ a) (h : α ≠ 𝟙 a) :
    ¬ Function.Injective α := by
  intro hi
  apply h
  have hsm : StrictMono α := α.toOrderHom.monotone.strictMono_of_injective hi
  have hsurj : Function.Surjective α := Finite.injective_iff_surjective.1 hi
  have := Set.range_injOn_strictMono_of_wellFoundedLT hsm (strictMono_id (α := Fin (a.len + 1)))
    (by rw [hsurj.range_eq, Set.range_id])
  ext i : 3
  exact congrFun this i

theorem not_surjective_of_ne_id {a : SimplexCategory} (α : a ⟶ a) (h : α ≠ 𝟙 a) :
    ¬ Function.Surjective α := fun hs =>
  not_injective_of_ne_id α h (Finite.injective_iff_surjective.2 hs)

theorem mem_bdry_of_not_surjective {a b : SimplexCategory} (α : a ⟶ b) (h : ¬ Function.Surjective α)
    (t : Δ.{u} a) : simplexMap α t ∈ bdry b := by
  simp only [Function.Surjective, not_forall, not_exists] at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, coord_mono_notMem α t (by rintro ⟨i, hi⟩; exact hj i hi)⟩

theorem mem_degenUnion_of_not_injective {n : ℕ} {b : SimplexCategory}
    (α : SimplexCategory.mk n ⟶ b) (h : ¬ Function.Injective α) (z : Z.obj (op b)) :
    Z.map α.op z ∈ degenUnion Z n := by
  set e := factorThruImage α
  set μ := image.ι α
  have hlen : (image α).len < n := by
    by_contra hge
    push Not at hge
    apply h
    have h1 := SimplexCategory.len_le_of_epi e
    simp only [SimplexCategory.len_mk] at h1
    have hs : Function.Surjective e := SimplexCategory.epi_iff_surjective.1 inferInstance
    have hie : Function.Injective e := by
      have : (image α).len = n := le_antisymm h1 hge
      exact (Finite.injective_iff_surjective_of_equiv
        (Fin.castOrderIso (by simp [this])).toEquiv).2 hs
    have him : Function.Injective μ := SimplexCategory.mono_iff_injective.1 inferInstance
    have hfac : (α : _ → _) = μ ∘ e := by
      funext i
      change α.toOrderHom i = (e ≫ μ).toOrderHom i
      rw [image.fac]
    rw [hfac]
    exact him.comp hie
  refine Set.mem_iUnion.2 ⟨⟨(image α).len, hlen, e, inferInstance⟩, Z.map μ.op z, ?_⟩
  change (Z.map μ.op ≫ Z.map e.op) z = Z.map α.op z
  rw [← Z.map_comp, ← op_comp, image.fac]

/-! ### The homeomorphism -/

theorem phiFun_congr {n : ℕ} {p p' : attachSet Z n}
    (h : nf ⟨SimplexCategory.mk n, p.1.1, p.1.2⟩ = nf ⟨SimplexCategory.mk n, p'.1.1, p'.1.2⟩) :
    phiFun n p = phiFun n p' :=
  mkT_congr_sigma _ h _ _

/-- Transport of a generator along `k = [n]`. -/
def castGen {k : SimplexCategory} {n : ℕ} (h : k = SimplexCategory.mk n)
    (p : Z.obj (op k) × Δ.{u} k) : Z.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n) := by
  subst h; exact p

theorem continuous_castGen {k : SimplexCategory} {n : ℕ} (h : k = SimplexCategory.mk n) :
    Continuous (castGen (Z := Z) h) := by
  subst h; exact continuous_id

variable (hZ : IsCGWHSimplicial Z) (n : ℕ)

theorem le_pred_or_eq {k : SimplexCategory} (hk : (k.len : ℤ) ≤ n) (h : ¬ (k.len : ℤ) ≤ (n : ℤ) - 1) :
    k = SimplexCategory.mk n :=
  SimplexCategory.ext (by simp only [SimplexCategory.len_mk]; omega)

/-- The forward map `Pushout φ → Q_n`. -/
def skelFwd : C(StableAdams.ArithmeticFractureSquare.NDR.Pushout (phi hZ n), QT Z n) where
  toFun := StableAdams.ArithmeticFractureSquare.NDR.Pushout.desc
    (fun b => mkT (n : ℤ) (SimplexCategory.mk n) (by simp) b.1 b.2)
    (truncMap Z (by omega : (n : ℤ) - 1 ≤ n)) fun a => by
      rw [mkT_of_isNF _ _ (nf_spec ⟨SimplexCategory.mk n, a.1.1, a.1.2⟩)]
      exact mkT_congr_sigma _ rfl _ _
  continuous_toFun := StableAdams.ArithmeticFractureSquare.NDR.Pushout.continuous_of (continuous_mkT _ _ _)
    (truncMap Z _).continuous

/-- The inverse on generators. -/
def skelBwd0 (g : GenT Z n) : StableAdams.ArithmeticFractureSquare.NDR.Pushout (phi hZ n) :=
  if h : (g.1.1.len : ℤ) ≤ (n : ℤ) - 1 then
    StableAdams.ArithmeticFractureSquare.NDR.Pushout.inX _ (mkT _ g.1.1 h g.2.1 g.2.2)
  else StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB _ (castGen (le_pred_or_eq n g.1.2 h) g.2)

theorem inB_eq_inX_phi {p : Z.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n)}
    (hp : p ∈ attachSet Z n) :
    StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB (phi hZ n) p =
      StableAdams.ArithmeticFractureSquare.NDR.Pushout.inX (phi hZ n) (phiFun n ⟨p, hp⟩) :=
  StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB_eq_inX (f := phi hZ n) ⟨p, hp⟩

theorem skelBwd0_rel {a b : {k : SimplexCategory // (k.len : ℤ) ≤ n}} (α : a.1 ⟶ b.1)
    (z : Z.obj (op b.1)) (t : Δ.{u} a.1) :
    skelBwd0 hZ n ⟨a, Z.map α.op z, t⟩ = skelBwd0 hZ n ⟨b, z, simplexMap α t⟩ := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  simp only [skelBwd0]
  by_cases h1 : (a.len : ℤ) ≤ (n : ℤ) - 1 <;> by_cases h2 : (b.len : ℤ) ≤ (n : ℤ) - 1
  · rw [dite_eq_left h1, dite_eq_left h2, mkT_rel]
  · rw [dite_eq_left h1, dite_eq_right h2]
    obtain rfl := le_pred_or_eq n hb h2
    change _ = StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB _ (z, simplexMap α t)
    have hmem : (z, simplexMap α t) ∈ attachSet Z n := mem_attachSet.2 (Or.inr
      (mem_bdry_of_not_surjective α (not_surjective_of_len_lt α (by simp at h1 ⊢; omega)) t))
    rw [inB_eq_inX_phi hZ n hmem, phi_eq _ a h1 _ _ (nf_rel' α z t).symm]
  · rw [dite_eq_right h1, dite_eq_left h2]
    obtain rfl := le_pred_or_eq n ha h1
    change StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB _ (Z.map α.op z, t) = _
    have hmem : (Z.map α.op z, t) ∈ attachSet Z n := mem_attachSet.2 (Or.inl
      (mem_degenUnion_of_not_injective α (not_injective_of_len_lt α (by simp at h2 ⊢; omega)) z))
    rw [inB_eq_inX_phi hZ n hmem, phi_eq _ b h2 _ _ (nf_rel' α z t)]
  · rw [dite_eq_right h1, dite_eq_right h2]
    obtain rfl := le_pred_or_eq n ha h1
    obtain rfl := le_pred_or_eq n hb h2
    change StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB _ (Z.map α.op z, t) =
      StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB _ (z, simplexMap α t)
    by_cases hid : α = 𝟙 _
    · subst hid
      rw [simplexMap_id, op_id, Z.map_id]
      rfl
    · have hm1 : (Z.map α.op z, t) ∈ attachSet Z n := mem_attachSet.2 (Or.inl
        (mem_degenUnion_of_not_injective α (not_injective_of_ne_id α hid) z))
      have hm2 : (z, simplexMap α t) ∈ attachSet Z n := mem_attachSet.2 (Or.inr
        (mem_bdry_of_not_surjective α (not_surjective_of_ne_id α hid) t))
      rw [inB_eq_inX_phi hZ n hm1, inB_eq_inX_phi hZ n hm2,
        phiFun_congr (p := ⟨_, hm1⟩) (p' := ⟨_, hm2⟩) (nf_rel' α z t)]

/-- The inverse map `Q_n → Pushout φ`. -/
def skelBwd : C(QT Z n, StableAdams.ArithmeticFractureSquare.NDR.Pushout (phi hZ n)) where
  toFun := Quot.lift (skelBwd0 hZ n) fun _ _ r => by
    cases r with
    | mk α z t => exact skelBwd0_rel hZ n α z t
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sigma fun k => ?_)
    by_cases h : (k.1.len : ℤ) ≤ (n : ℤ) - 1
    · have : (fun p => skelBwd0 hZ n ⟨k, p⟩) = fun p =>
          StableAdams.ArithmeticFractureSquare.NDR.Pushout.inX _ (mkT _ k.1 h p.1 p.2) := by
        funext p; simp only [skelBwd0, dite_eq_left h]
      rw [this]
      exact (StableAdams.ArithmeticFractureSquare.NDR.Pushout.inX _).continuous.comp (continuous_mkT _ _ _)
    · have : (fun p => skelBwd0 hZ n ⟨k, p⟩) = fun p =>
          StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB _ (castGen (le_pred_or_eq n k.2 h) p) := by
        funext p; simp only [skelBwd0, dite_eq_right h]
      rw [this]
      exact (StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB _).continuous.comp (continuous_castGen _)

theorem skelBwd_skelFwd (p : StableAdams.ArithmeticFractureSquare.NDR.Pushout (phi hZ n)) :
    skelBwd hZ n (skelFwd hZ n p) = p := by
  induction p using StableAdams.ArithmeticFractureSquare.NDR.Pushout.ind with
  | hB b =>
    change skelBwd0 hZ n ⟨⟨SimplexCategory.mk n, _⟩, b⟩ = _
    simp only [skelBwd0, SimplexCategory.len_mk, show ¬ ((n : ℤ) ≤ (n : ℤ) - 1) by omega,
      dite_false]
    rfl
  | hX x =>
    obtain ⟨k, hk, z, t, rfl⟩ := mkT_surjective _ x
    change skelBwd0 hZ n ⟨⟨k, _⟩, z, t⟩ = _
    simp only [skelBwd0, dite_eq_left hk]

theorem skelFwd_skelBwd (x : QT Z n) : skelFwd hZ n (skelBwd hZ n x) = x := by
  obtain ⟨k, hk, z, t, rfl⟩ := mkT_surjective _ x
  change skelFwd hZ n (skelBwd0 hZ n ⟨⟨k, hk⟩, z, t⟩) = _
  by_cases h : (k.len : ℤ) ≤ (n : ℤ) - 1
  · simp only [skelBwd0, dite_eq_left h]
    rfl
  · simp only [skelBwd0, dite_eq_right h]
    obtain rfl := le_pred_or_eq n hk h
    rfl

/-- **The skeletal pushout**: `Q_n(Z)` is the ordinary pushout of `Q_{n-1}(Z) ← P_n(Z) ⊂ Zₙ × Δⁿ`. -/
def skelHomeo : StableAdams.ArithmeticFractureSquare.NDR.Pushout (phi hZ n) ≃ₜ QT Z n where
  toFun := skelFwd hZ n
  invFun := skelBwd hZ n
  left_inv := skelBwd_skelFwd hZ n
  right_inv := skelFwd_skelBwd hZ n
  continuous_toFun := (skelFwd hZ n).continuous
  continuous_invFun := (skelBwd hZ n).continuous

theorem skelHomeo_inX (x : QT Z ((n : ℤ) - 1)) :
    skelHomeo hZ n (StableAdams.ArithmeticFractureSquare.NDR.Pushout.inX _ x) = truncMap Z (by omega) x := rfl

theorem skelHomeo_inB (b : Z.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n)) :
    skelHomeo hZ n (StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB _ b) =
      mkT (n : ℤ) (SimplexCategory.mk n) (by simp) b.1 b.2 := rfl

end StableAdams.SimplicialSpaceRealization
