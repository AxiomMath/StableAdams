module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The long exact homotopy sequence of a Kan fibration

For a Kan fibration `p : E ⟶ B` between Kan complexes and a vertex `e` of `E`, with fibre
`F = fibre p (p e)` pointed at `e`, we construct the connecting map
`connecting p e n : π B (n + 1) (p e) → π F n e` and prove exactness of
`π (n+1) E → π (n+1) B → π n F → π n E → π n B`, multiplicativity of `connecting`, the
degree-zero action defect and naturality.

The constructions follow J. Riou, `TopCatModelCategory/SSet/HomotopySequence.lean`
(topcat-model-category, commit `6c0c356`, Apache-2.0), with the `0`-th face as the connecting
face. Riou presents `π` as homotopy classes; here `KanCx.π` is the quotient by `RelStruct₀`, so
all well-definedness arguments are reproved directly by single relative horn fillings.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen SSet.PtSimplex

/-! ### Generic helpers -/

section Helpers

variable {X : SSet.{u}}

/-- A map from `Δ[n]` all of whose faces are constant at `x` gives a pointed simplex. -/
def mkPt {n : ℕ} (x : X _⦋0⦌) (f : Δ[n] ⟶ X) (hf : (∂Δ[n]).ι ≫ f = SSet.const x) :
    X.PtSimplex n x where
  map := f
  comm := by rw [hf, Subcomplex.ofSimplex_ι, comp_const]

@[simp] lemma mkPt_map {n : ℕ} (x : X _⦋0⦌) (f : Δ[n] ⟶ X)
    (hf : (∂Δ[n]).ι ≫ f = SSet.const x) : (mkPt x f hf).map = f := rfl

lemma boundary_ι_comp_eq_const_zero (x : X _⦋0⦌) (f : Δ[0] ⟶ X) :
    (∂Δ[0]).ι ≫ f = SSet.const x := boundary.hom_ext₀

lemma boundary_ι_comp_eq_const_succ {n : ℕ} (x : X _⦋0⦌) (f : Δ[n + 1] ⟶ X)
    (hf : ∀ j, stdSimplex.δ j ≫ f = SSet.const x) : (∂Δ[n + 1]).ι ≫ f = SSet.const x :=
  boundary.hom_ext fun j => by rw [boundary.ι_ι_assoc, hf, comp_const]

/-- The first cosimplicial identity for `stdSimplex`, with indices given by their values. -/
@[reassoc]
lemma δ_δ {n : ℕ} (i j : Fin (n + 2)) (i' j' : Fin (n + 3)) (hi : i'.val = i.val)
    (hj : j'.val = j.val + 1) (h : i.val ≤ j.val) :
    (stdSimplex.δ i ≫ stdSimplex.δ j' : (Δ[n] : SSet.{u}) ⟶ Δ[n + 2]) =
      stdSimplex.δ j ≫ stdSimplex.δ i' := by
  obtain rfl : i' = i.castSucc := Fin.ext hi
  obtain rfl : j' = j.succ := Fin.ext hj
  exact CosimplicialObject.δ_comp_δ stdSimplex (Fin.le_def.2 h)

end Helpers

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- **Relative horn filling** along a Kan fibration: a compatible family of faces in `E` over
the faces of a simplex of `B` extends to a simplex of `E` over it. -/
lemma exists_horn_lift [Fibration p] {m : ℕ} {k : Fin (m + 2)}
    (f : ∀ (j : Fin (m + 2)) (_ : j ≠ k), Δ[m] ⟶ E) (hf : horn.IsCompatible f)
    (b : Δ[m + 1] ⟶ B) (hb : ∀ j (hj : j ≠ k), stdSimplex.δ j ≫ b = f j hj ≫ p) :
    ∃ L : Δ[m + 1] ⟶ E, (∀ j (hj : j ≠ k), stdSimplex.δ j ≫ L = f j hj) ∧ L ≫ p = b := by
  have : HasLiftingProperty Λ[m + 1, k].ι p :=
    (modelCategoryQuillen.fibration_iff p).1 inferInstance _ (horn_ι_mem_J _ _)
  have sq : CommSq hf.desc Λ[m + 1, k].ι p b := ⟨horn.hom_ext' fun j hj => by
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc, hb j hj]⟩
  refine ⟨sq.lift, fun j hj => ?_, sq.fac_right⟩
  rw [← horn.ι_ι k j hj, Category.assoc, sq.fac_left, horn.IsCompatible.ι_desc]

/-- A family over a horn at `0` whose members have constant nonzero faces is compatible. -/
lemma isCompatible_horn_zero {m : ℕ} (x : E _⦋0⦌)
    (f : ∀ (j : Fin (m + 3)) (_ : j ≠ 0), Δ[m + 1] ⟶ E)
    (hf : ∀ j hj (a : Fin (m + 2)), a ≠ 0 → stdSimplex.δ a ≫ f j hj = SSet.const x) :
    horn.IsCompatible f := by
  rw [horn.isCompatible_iff]
  intro j k hj hk hjk
  rw [hf, hf]
  · intro h
    apply hj
    ext
    have := congrArg Fin.val h
    simp only [Fin.coe_castPred, Fin.val_zero] at this
    exact this
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_pred, Fin.val_zero] at this
    have : (0 : ℕ) < j.val := by
      rcases Nat.eq_zero_or_pos j.val with h0 | h0
      · exact absurd (Fin.ext h0) hj
      · exact h0
    have := Fin.lt_def.1 hjk
    omega

/-- The constant family over a horn is compatible. -/
lemma isCompatible_horn_zero_of_const (x : E _⦋0⦌) {m : ℕ} {k : Fin (m + 2)} :
    horn.IsCompatible (fun (j : Fin (m + 2)) (_ : j ≠ k) => (SSet.const x : Δ[m] ⟶ E)) := by
  obtain _ | m := m
  · trivial
  · rw [horn.isCompatible_iff]
    intro j k _ _ _
    rw [comp_const, comp_const]

/-! ### The fibre pointed at `e` -/

section Fibre

variable (e : E _⦋0⦌)

/-- The base point `e` of the fibre over `p e`. -/
def fibreBase : (fibre p (p.app _ e) : SSet.{u}) _⦋0⦌ :=
  ⟨e, (mem_fibre_iff _ e).2 (by
    rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]; rfl)⟩

@[simp] lemma fibre_ι_app_fibreBase : (fibre p (p.app _ e)).ι.app _ (fibreBase p e) = e := rfl

variable {p e}

@[simp] lemma const_fibreBase_comp_ι {A : SSet.{u}} :
    (SSet.const (fibreBase p e) : A ⟶ _) ≫ (fibre p (p.app _ e)).ι = SSet.const e := by
  rw [SSet.const_comp]
  rfl

lemma const_comp_p {A : SSet.{u}} : (SSet.const e : A ⟶ E) ≫ p = SSet.const (p.app _ e) :=
  SSet.const_comp _ _

end Fibre

/-! ### Relations in degree `0` index -/

section RelStruct₀

variable {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} {f g : X.PtSimplex n x}

lemma RelStruct₀.δ_zero (r : KanCx.RelStruct₀ f g) : stdSimplex.δ 0 ≫ r.map = f.map :=
  r.δ_castSucc_map

lemma RelStruct₀.δ_one (r : KanCx.RelStruct₀ f g) : stdSimplex.δ 1 ≫ r.map = g.map :=
  r.δ_succ_map

lemma RelStruct₀.δ_of_gt (r : KanCx.RelStruct₀ f g) (j : Fin (n + 2)) (hj : 1 < j.val) :
    stdSimplex.δ j ≫ r.map = SSet.const x :=
  r.δ_map_of_gt j (Fin.lt_def.2 (by simpa using hj))

end RelStruct₀

/-! ### `DeltaStruct` -/

variable {p} {e : E _⦋0⦌}

/-- A witness that `t` is the connecting image of `s`: a simplex of `E` over `s` whose `0`-th
face is `t` and whose other faces are constant at `e`. -/
structure DeltaStruct {n : ℕ} (s : B.PtSimplex (n + 1) (p.app _ e))
    (t : (fibre p (p.app _ e) : SSet.{u}).PtSimplex n (fibreBase p e)) where
  /-- The simplex of `E`. -/
  map : Δ[n + 1] ⟶ E
  map_p : map ≫ p = s.map
  δ_zero_map : stdSimplex.δ 0 ≫ map = t.map ≫ (fibre p (p.app _ e)).ι
  δ_map_eq_const (j : Fin (n + 2)) (hj : j ≠ 0) : stdSimplex.δ j ≫ map = SSet.const e

namespace DeltaStruct

variable {n : ℕ}

lemma ι_ext {A : SSet.{u}} {f g : A ⟶ (fibre p (p.app _ e) : SSet.{u})}
    (h : f ≫ (fibre p (p.app _ e)).ι = g ≫ (fibre p (p.app _ e)).ι) : f = g :=
  (cancel_mono _).1 h

variable [Fibration p]

variable (e) in
/-- Every pointed simplex of the base has a connecting witness. -/
lemma exists_deltaStruct (s : B.PtSimplex (n + 1) (p.app _ e)) :
    ∃ t, Nonempty (DeltaStruct s t) := by
  obtain ⟨L, hL, hLp⟩ := exists_horn_lift p (k := 0) (fun _ _ => SSet.const e)
    (isCompatible_horn_zero_of_const e) s.map (fun j _ => by rw [δ_map, const_comp_p])
  have hL0 : (stdSimplex.δ 0 ≫ L) ≫ p = SSet.const (p.app _ e) := by
    rw [Category.assoc, hLp, δ_map]
  refine ⟨mkPt (fibreBase p e) (liftFibre _ (stdSimplex.δ 0 ≫ L) hL0) ?_, ⟨{
    map := L
    map_p := hLp
    δ_zero_map := rfl
    δ_map_eq_const := hL }⟩⟩
  obtain _ | n := n
  · exact boundary_ι_comp_eq_const_zero _ _
  · refine boundary_ι_comp_eq_const_succ _ _ fun a => ι_ext ?_
    rw [Category.assoc, liftFibre_ι, const_fibreBase_comp_ι,
      ← δ_δ_assoc 0 a 0 a.succ rfl rfl (Nat.zero_le _), hL _ (Fin.succ_ne_zero _), comp_const]

lemma fin_ne_of_val {m : ℕ} {j c : Fin m} (h : j.val ≠ c.val) : j ≠ c := fun h' => h (h' ▸ rfl)

/-- Connecting witnesses of related simplices have related fibre components. -/
lemma nonempty_relStruct₀ [KanComplex B] {s s' : B.PtSimplex (n + 1) (p.app _ e)}
    {t t' : (fibre p (p.app _ e) : SSet.{u}).PtSimplex n (fibreBase p e)}
    (hst : DeltaStruct s t) (hst' : DeltaStruct s' t') (h : KanCx.RelStruct₀ s s') :
    Nonempty (KanCx.RelStruct₀ t t') := by
  let r := KanCx.Rel.ofZero h 1
  let f : ∀ (j : Fin (n + 3)) (_ : j ≠ 0), Δ[n + 1] ⟶ E := fun j _ =>
    if j.val = 1 then hst.map else if j.val = 2 then hst'.map else SSet.const e
  have hf : horn.IsCompatible f := isCompatible_horn_zero e f fun j hj a ha => by
    simp only [f]
    split_ifs
    · exact hst.δ_map_eq_const a ha
    · exact hst'.δ_map_eq_const a ha
    · exact comp_const _ _
  obtain ⟨L, hL, hLp⟩ := exists_horn_lift p f hf r.map fun j hj => by
    have hj0 : j.val ≠ 0 := fun h' => hj (Fin.ext h')
    simp only [f]
    split_ifs with h1 h2
    · obtain rfl : j = (1 : Fin (n + 2)).castSucc := Fin.ext (by simpa using h1)
      rw [r.δ_castSucc_map, hst.map_p]
    · obtain rfl : j = (1 : Fin (n + 2)).succ := Fin.ext (by simp only [Fin.val_succ, Fin.val_one]; omega)
      rw [r.δ_succ_map, hst'.map_p]
    · rw [r.δ_map_of_gt j (Fin.lt_def.2 (by simp only [Fin.val_succ, Fin.val_one]; omega)),
        const_comp_p]
  have h1 : stdSimplex.δ 1 ≫ L = hst.map := by
    rw [hL 1 (fin_ne_of_val (by simp))]
    simp [f]
  have h2 : stdSimplex.δ ⟨2, by omega⟩ ≫ L = hst'.map := by
    rw [hL _ (fin_ne_of_val (by simp))]
    simp [f]
  have h3 (j : Fin (n + 3)) (hj : 2 < j.val) : stdSimplex.δ j ≫ L = SSet.const e := by
    rw [hL j (fin_ne_of_val (by rw [Fin.val_zero]; omega))]
    simp [f, show j.val ≠ 1 by omega, show j.val ≠ 2 by omega]
  have hL0 : (stdSimplex.δ 0 ≫ L) ≫ p = SSet.const (p.app _ e) := by
    rw [Category.assoc, hLp, r.δ_map_of_lt 0 (Fin.lt_def.2 (by simp))]
  refine ⟨{
    map := liftFibre _ (stdSimplex.δ 0 ≫ L) hL0
    δ_castSucc_map := ι_ext ?_
    δ_succ_map := ι_ext ?_
    δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj => ι_ext ?_ }⟩
  · rw [Category.assoc, liftFibre_ι, ← δ_δ_assoc 0 _ 0 1 (by simp) (by simp) (by simp), h1,
      hst.δ_zero_map]
  · rw [Category.assoc, liftFibre_ι, ← δ_δ_assoc 0 _ 0 ⟨2, by omega⟩ (by simp) (by simp) (by simp), h2,
      hst'.δ_zero_map]
  · have hj' := Fin.lt_def.1 hj
    simp only [Fin.succ_zero_eq_one, Fin.val_one] at hj'
    rw [Category.assoc, liftFibre_ι, const_fibreBase_comp_ι,
      ← δ_δ_assoc 0 j 0 ⟨j.val + 1, by omega⟩ (by simp) rfl (by simp), h3 _ (by simp; omega),
      comp_const]

/-- A connecting witness can be moved along a relation in the fibre. -/
lemma nonempty_of_relStruct₀ {s : B.PtSimplex (n + 1) (p.app _ e)}
    {t t' : (fibre p (p.app _ e) : SSet.{u}).PtSimplex n (fibreBase p e)}
    (hst : DeltaStruct s t) (r : KanCx.RelStruct₀ t t') : Nonempty (DeltaStruct s t') := by
  let ι := (fibre p (p.app _ e)).ι
  let two : Fin (n + 3) := ⟨2, by omega⟩
  let f : ∀ (j : Fin (n + 3)) (_ : j ≠ two), Δ[n + 1] ⟶ E := fun j _ =>
    if j.val = 0 then r.map ≫ ι else if j.val = 1 then hst.map else SSet.const e
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hlt := Fin.lt_def.1 hjk
    have hk2 : k.val ≠ 2 := fun h => hk (Fin.ext h)
    have hj2 : j.val ≠ 2 := fun h => hj (Fin.ext h)
    simp only [f]
    split_ifs with h₁ h₂ h₃ h₄ h₃ h₄ h₃ h₄
    all_goals try omega
    · rw [show k.pred (Fin.ne_zero_of_lt hjk) = 0 from Fin.ext (by simp only [Fin.val_pred, Fin.val_zero]; omega),
        show j.castPred (Fin.ne_last_of_lt hjk) = 0 from
          Fin.ext (by simp only [Fin.coe_castPred, Fin.val_zero]; omega),
        ← Category.assoc, RelStruct₀.δ_zero, hst.δ_zero_map]
    · rw [← Category.assoc, RelStruct₀.δ_of_gt r _ (by simp only [Fin.val_pred]; omega), const_fibreBase_comp_ι,
        comp_const]
    · rw [hst.δ_map_eq_const _ (fin_ne_of_val (by simp only [Fin.val_pred, Fin.val_zero]; omega)),
        comp_const]
    · rw [comp_const, comp_const]
  obtain ⟨L, hL, hLp⟩ := exists_horn_lift p f hf (RelStruct.refl s 1).map fun j hj => by
    have hj2 : j.val ≠ 2 := fun h => hj (Fin.ext h)
    simp only [f]
    split_ifs with h1 h2
    · obtain rfl : j = 0 := Fin.ext h1
      rw [(RelStruct.refl s 1).δ_map_of_lt 0 (Fin.lt_def.2 (by simp)), Category.assoc,
        fibre_ι_comp, comp_const]
    · obtain rfl : j = (1 : Fin (n + 2)).castSucc := Fin.ext (by simpa using h2)
      rw [(RelStruct.refl s 1).δ_castSucc_map, hst.map_p]
    · rw [(RelStruct.refl s 1).δ_map_of_gt j
        (Fin.lt_def.2 (by simp only [Fin.val_succ, Fin.val_one]; omega)), const_comp_p]
  have h0 : stdSimplex.δ 0 ≫ L = r.map ≫ ι := by
    rw [hL 0 (fin_ne_of_val (by simp [two]))]
    simp [f]
  have h1 : stdSimplex.δ 1 ≫ L = hst.map := by
    rw [hL 1 (fin_ne_of_val (by simp [two]))]
    simp [f]
  have h3 (j : Fin (n + 3)) (hj : 2 < j.val) : stdSimplex.δ j ≫ L = SSet.const e := by
    rw [hL j (fin_ne_of_val (by simp [two]; omega))]
    simp only [f, show ¬ j.val = 0 by omega, show ¬ j.val = 1 by omega, ↓reduceIte]
  refine ⟨{
    map := stdSimplex.δ two ≫ L
    map_p := ?_
    δ_zero_map := ?_
    δ_map_eq_const := fun a ha => ?_ }⟩
  · rw [Category.assoc, hLp]
    exact (RelStruct.refl s 1).δ_succ_map
  · rw [δ_δ_assoc 0 1 0 two (by simp) (by simp [two]) (by simp), h0,
      ← Category.assoc, RelStruct₀.δ_one]
  · have ha' : a.val ≠ 0 := fun h => ha (Fin.ext h)
    by_cases ha1 : a.val = 1
    · obtain rfl : a = 1 := Fin.ext (by simp [ha1])
      rw [δ_δ_assoc 1 1 1 two (by simp) (by simp [two]) le_rfl, h1,
        hst.δ_map_eq_const 1 (fin_ne_of_val (by simp))]
    · rw [← δ_δ_assoc ⟨2, by omega⟩ a two ⟨a.val + 1, by omega⟩ rfl rfl (by simp; omega),
        h3 _ (by simp; omega), comp_const]

end DeltaStruct

open DeltaStruct

variable [Fibration p] {n : ℕ}

variable (e) in
/-- A chosen fibre component of the connecting image. -/
noncomputable def δFibre (s : B.PtSimplex (n + 1) (p.app _ e)) :
    (fibre p (p.app _ e) : SSet.{u}).PtSimplex n (fibreBase p e) :=
  (exists_deltaStruct e s).choose

/-- The chosen connecting witness. -/
noncomputable def deltaStruct (s : B.PtSimplex (n + 1) (p.app _ e)) :
    DeltaStruct s (δFibre e s) :=
  (exists_deltaStruct e s).choose_spec.some

variable [KanComplex B]

variable (p e n) in
/-- **The connecting map** `π (n + 1) B (p e) → π n (fibre) e` of a Kan fibration. -/
noncomputable def connecting :
    KanCx.π B (n + 1) (p.app _ e) → KanCx.π (fibre p (p.app _ e) : SSet.{u}) n (fibreBase p e) :=
  Quotient.lift (s := KanCx.relSetoid B (n + 1) (p.app _ e)) (fun s => KanCx.π.mk (δFibre e s))
    fun s s' ⟨h⟩ => KanCx.π.mk_eq_mk_iff.2
      (nonempty_relStruct₀ (deltaStruct s) (deltaStruct s') h)

lemma connecting_mk_eq_of_deltaStruct {s : B.PtSimplex (n + 1) (p.app _ e)}
    {t : (fibre p (p.app _ e) : SSet.{u}).PtSimplex n (fibreBase p e)} (h : DeltaStruct s t) :
    connecting p e n (KanCx.π.mk s) = KanCx.π.mk t :=
  KanCx.π.mk_eq_mk_iff.2 (nonempty_relStruct₀ (deltaStruct s) h (RelStruct.refl s 0))

lemma connecting_mk_eq_iff (s : B.PtSimplex (n + 1) (p.app _ e))
    (t : (fibre p (p.app _ e) : SSet.{u}).PtSimplex n (fibreBase p e)) :
    connecting p e n (KanCx.π.mk s) = KanCx.π.mk t ↔ Nonempty (DeltaStruct s t) := by
  refine ⟨fun h => ?_, fun ⟨h⟩ => connecting_mk_eq_of_deltaStruct h⟩
  rw [connecting_mk_eq_of_deltaStruct (deltaStruct s), KanCx.π.mk_eq_mk_iff] at h
  exact nonempty_of_relStruct₀ (deltaStruct s) h.some


/-! ### Exactness -/

/-- The family `(g, const, const, …)` on a horn not at `0` is compatible. -/
lemma isCompatible_zero_pt {m : ℕ} {k : Fin (m + 2)} (x : E _⦋0⦌) (g : E.PtSimplex m x) :
    horn.IsCompatible (fun (j : Fin (m + 2)) (_ : j ≠ k) =>
      if j.val = 0 then g.map else (SSet.const x : Δ[m] ⟶ E)) := by
  obtain _ | m := m
  · trivial
  · rw [horn.isCompatible_iff]
    intro j k _ _ hjk
    have := Fin.lt_def.1 hjk
    split_ifs <;> first | omega | rw [δ_map, comp_const] | rw [comp_const, comp_const]

/-- **(L1)** `connecting 1 = 1`. -/
theorem connecting_one : connecting p e n 1 = 1 := by
  rw [KanCx.π.one_def, KanCx.π.one_def]
  exact connecting_mk_eq_of_deltaStruct
    { map := SSet.const e
      map_p := by rw [const_comp_p, RelativeMorphism.const_map]
      δ_zero_map := by rw [comp_const, RelativeMorphism.const_map, const_fibreBase_comp_ι]
      δ_map_eq_const := fun _ _ => comp_const _ _ }

variable [KanComplex E]

/-- **(L3)** Exactness at the base. -/
theorem connecting_eq_one_iff (x : KanCx.π B (n + 1) (p.app _ e)) :
    connecting p e n x = 1 ↔ ∃ z : KanCx.π E (n + 1) e, KanCx.mapπ p rfl z = x := by
  obtain ⟨s, rfl⟩ := KanCx.π.mk_surjective x
  rw [KanCx.π.one_def, connecting_mk_eq_iff]
  constructor
  · rintro ⟨h⟩
    have hf : ∀ j, stdSimplex.δ j ≫ h.map = SSet.const e := fun j => by
      by_cases hj : j = 0
      · subst hj
        rw [h.δ_zero_map, RelativeMorphism.const_map, const_fibreBase_comp_ι]
      · exact h.δ_map_eq_const j hj
    refine ⟨KanCx.π.mk (mkPt e h.map (boundary_ι_comp_eq_const_succ _ _ hf)), ?_⟩
    rw [KanCx.mapπ_mk]
    congr 1
    ext : 1
    exact h.map_p
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := KanCx.π.mk_surjective z
    rw [KanCx.mapπ_mk] at hz
    obtain ⟨r⟩ := (connecting_mk_eq_iff _ _).1 (hz ▸ connecting_mk_eq_of_deltaStruct
      { map := z.map
        map_p := rfl
        δ_zero_map := by rw [δ_map, RelativeMorphism.const_map, const_fibreBase_comp_ι]
        δ_map_eq_const := fun j _ => δ_map _ _ } :
        connecting p e n (KanCx.π.mk s) = KanCx.π.mk RelativeMorphism.const)
    exact ⟨r⟩

/-- **(L2)** Exactness at the fibre. -/
theorem mapπ_ι_eq_one_iff (y : KanCx.π (fibre p (p.app _ e) : SSet.{u}) n (fibreBase p e)) :
    KanCx.mapπ (fibre p (p.app _ e)).ι rfl y = 1 ↔ ∃ x, connecting p e n x = y := by
  obtain ⟨t, rfl⟩ := KanCx.π.mk_surjective y
  rw [KanCx.mapπ_mk, KanCx.π.one_def, KanCx.π.mk_eq_mk_iff]
  constructor
  · rintro ⟨r⟩
    have hf : ∀ j, stdSimplex.δ j ≫ r.map ≫ p = SSet.const (p.app _ e) := fun j => by
      by_cases hj0 : j = 0
      · subst hj0
        rw [← Category.assoc, RelStruct₀.δ_zero, KanCx.push_map, Category.assoc, fibre_ι_comp,
          comp_const]
      · by_cases hj1 : j = 1
        · subst hj1
          rw [← Category.assoc, RelStruct₀.δ_one, RelativeMorphism.const_map, const_comp_p]
          rfl
        · rw [← Category.assoc, RelStruct₀.δ_of_gt r j (by
            have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext (by rw [h]; simp))
            omega), const_comp_p]
          rfl
    refine ⟨KanCx.π.mk (mkPt _ (r.map ≫ p) (boundary_ι_comp_eq_const_succ _ _ hf)),
      connecting_mk_eq_of_deltaStruct
        { map := r.map
          map_p := rfl
          δ_zero_map := RelStruct₀.δ_zero r
          δ_map_eq_const := fun j hj => ?_ }⟩
    by_cases hj1 : j = 1
    · subst hj1
      rw [RelStruct₀.δ_one, RelativeMorphism.const_map]
      rfl
    · exact RelStruct₀.δ_of_gt r j (by
        have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext (by rw [h]; simp))
        omega)
  · rintro ⟨x, hx⟩
    obtain ⟨s, rfl⟩ := KanCx.π.mk_surjective x
    have h := deltaStruct s
    rw [connecting_mk_eq_of_deltaStruct h, KanCx.π.mk_eq_mk_iff] at hx
    obtain ⟨r⟩ := hx
    obtain ⟨h'⟩ := nonempty_of_relStruct₀ h r
    exact ⟨{
      map := h'.map
      δ_castSucc_map := h'.δ_zero_map
      δ_succ_map := by rw [h'.δ_map_eq_const _ (by simp), RelativeMorphism.const_map]; rfl
      δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
      δ_map_of_gt := fun j hj => h'.δ_map_eq_const j (fun h => by
        subst h; exact absurd hj (Fin.not_lt_zero _)) }⟩

/-- **(L4)** Exactness at the total space. -/
theorem mapπ_p_eq_one_iff (z : KanCx.π E n e) :
    KanCx.mapπ p rfl z = 1 ↔
      ∃ y : KanCx.π (fibre p (p.app _ e) : SSet.{u}) n (fibreBase p e),
        KanCx.mapπ (fibre p (p.app _ e)).ι rfl y = z := by
  constructor
  · intro hz
    obtain ⟨z, rfl⟩ := KanCx.π.mk_surjective z
    rw [KanCx.mapπ_mk, KanCx.π.one_def, KanCx.π.mk_eq_mk_iff] at hz
    obtain ⟨r⟩ := hz
    obtain ⟨L, hL, hLp⟩ := exists_horn_lift p (k := 1) _ (isCompatible_zero_pt e z) r.map
      fun j hj => by
        split_ifs with h0
        · obtain rfl : j = 0 := Fin.ext h0
          rw [RelStruct₀.δ_zero]
          rfl
        · rw [RelStruct₀.δ_of_gt r j (by
            have h1 : j.val ≠ 1 := fun h => hj (Fin.ext (by rw [h]; simp))
            omega), const_comp_p]
    have hL0 : stdSimplex.δ 0 ≫ L = z.map := by
      rw [hL 0 (fin_ne_of_val (by simp))]
      simp
    have hL2 (j : Fin (n + 2)) (hj : 1 < j.val) : stdSimplex.δ j ≫ L = SSet.const e := by
      rw [hL j (fin_ne_of_val (by simp; omega))]
      simp only [show ¬ j.val = 0 by omega, ↓reduceIte]
    have hw : (stdSimplex.δ 1 ≫ L) ≫ p = SSet.const (p.app _ e) := by
      rw [Category.assoc, hLp, RelStruct₀.δ_one, RelativeMorphism.const_map]
    let w := liftFibre _ (stdSimplex.δ 1 ≫ L) hw
    have hwb : (∂Δ[n]).ι ≫ w = SSet.const (fibreBase p e) := by
      obtain _ | n := n
      · exact boundary_ι_comp_eq_const_zero _ _
      · refine boundary_ι_comp_eq_const_succ _ _ fun a => DeltaStruct.ι_ext ?_
        rw [Category.assoc, liftFibre_ι, const_fibreBase_comp_ι]
        by_cases ha : a.val = 0
        · obtain rfl : a = 0 := Fin.ext ha
          rw [δ_δ_assoc 0 0 0 1 rfl (by simp) le_rfl, hL0, δ_map]
        · rw [← δ_δ_assoc 1 a 1 a.succ (by simp) rfl (by rw [Fin.val_one]; omega),
            hL2 _ (by rw [Fin.val_succ]; omega), comp_const]
    refine ⟨KanCx.π.mk (mkPt _ w hwb), ?_⟩
    rw [KanCx.mapπ_mk]
    refine (KanCx.π.mk_eq_mk_iff.2 ⟨{
      map := L
      δ_castSucc_map := hL0
      δ_succ_map := rfl
      δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
      δ_map_of_gt := fun j hj => hL2 j (by simpa using Fin.lt_def.1 hj) }⟩).symm
  · rintro ⟨y, rfl⟩
    obtain ⟨t, rfl⟩ := KanCx.π.mk_surjective y
    rw [KanCx.mapπ_mk, KanCx.π.one_def]
    change KanCx.π.mk (KanCx.push p rfl (KanCx.push (fibre p (p.app _ e)).ι rfl t)) =
      KanCx.π.mk RelativeMorphism.const
    congr 1
    ext : 1
    rw [KanCx.push_map, KanCx.push_map, Category.assoc, fibre_ι_comp, comp_const,
      RelativeMorphism.const_map]
    rfl

/-! ### Multiplicativity -/

omit [KanComplex B] [KanComplex E] in
/-- Connecting witnesses of the three faces of a product give a product in the fibre. -/
lemma nonempty_mulStruct_of_deltaStruct {s₀₁ s₁₂ s₀₂ : B.PtSimplex (n + 2) (p.app _ e)}
    {t₀₁ t₁₂ t₀₂ : (fibre p (p.app _ e) : SSet.{u}).PtSimplex (n + 1) (fibreBase p e)}
    (hs : MulStruct s₀₁ s₁₂ s₀₂ (Fin.last _)) (h₀₁ : DeltaStruct s₀₁ t₀₁)
    (h₁₂ : DeltaStruct s₁₂ t₁₂) (h₀₂ : DeltaStruct s₀₂ t₀₂) :
    Nonempty (MulStruct t₀₁ t₁₂ t₀₂ (Fin.last _)) := by
  let f : ∀ (j : Fin (n + 4)) (_ : j ≠ 0), Δ[n + 2] ⟶ E := fun j _ =>
    if j.val = n + 1 then h₁₂.map else if j.val = n + 2 then h₀₂.map
    else if j.val = n + 3 then h₀₁.map else SSet.const e
  have hf : horn.IsCompatible f := isCompatible_horn_zero e f fun j hj a ha => by
    simp only [f]
    split_ifs
    · exact h₁₂.δ_map_eq_const a ha
    · exact h₀₂.δ_map_eq_const a ha
    · exact h₀₁.δ_map_eq_const a ha
    · exact comp_const _ _
  obtain ⟨L, hL, hLp⟩ := exists_horn_lift p f hf hs.map fun j hj => by
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [f]
    split_ifs with h1 h2 h3
    · obtain rfl : j = (Fin.last (n + 1)).castSucc.castSucc := Fin.ext (by simpa using h1)
      rw [hs.δ_castSucc_castSucc_map, h₁₂.map_p]
    · obtain rfl : j = (Fin.last (n + 1)).castSucc.succ := Fin.ext (by simpa using h2)
      rw [hs.δ_succ_castSucc_map, h₀₂.map_p]
    · obtain rfl : j = (Fin.last (n + 1)).succ.succ := Fin.ext (by simpa using h3)
      rw [hs.δ_succ_succ_map, h₀₁.map_p]
    · rw [hs.δ_map_of_lt j (Fin.lt_def.2 (by have := j.isLt; simp; omega)), const_comp_p]
  have hL0 : (stdSimplex.δ 0 ≫ L) ≫ p = SSet.const (p.app _ e) := by
    rw [Category.assoc, hLp, hs.δ_map_of_lt 0 (Fin.lt_def.2 (by simp))]
  have hface (c : ℕ) (hc : c < n + 3) (g : Δ[n + 2] ⟶ E)
      (hg : stdSimplex.δ ⟨c + 1, by omega⟩ ≫ L = g) (a : Fin (n + 3)) (ha : a.val = c) :
      stdSimplex.δ a ≫ stdSimplex.δ 0 ≫ L = stdSimplex.δ 0 ≫ g := by
    rw [← δ_δ_assoc 0 a 0 ⟨c + 1, by omega⟩ (by simp) (by simp [ha]) (by simp), hg]
  have hval (c : ℕ) (hc : c + 1 < n + 4) : (⟨c + 1, hc⟩ : Fin (n + 4)) ≠ 0 :=
    fin_ne_of_val (by simp)
  refine ⟨{
    map := liftFibre _ (stdSimplex.δ 0 ≫ L) hL0
    δ_castSucc_castSucc_map := ι_ext ?_
    δ_succ_castSucc_map := ι_ext ?_
    δ_succ_succ_map := ι_ext ?_
    δ_map_of_lt := fun j hj => ι_ext ?_
    δ_map_of_gt := fun j hj => absurd hj (not_lt.2 (Fin.le_last _)) }⟩
  · rw [Category.assoc, liftFibre_ι, hface n (by omega) h₁₂.map
      (by rw [hL _ (hval _ _)]; simp [f]) _ (by simp), h₁₂.δ_zero_map]
  · rw [Category.assoc, liftFibre_ι, hface (n + 1) (by omega) h₀₂.map
      (by rw [hL _ (hval _ _)]; simp [f]) _ (by simp), h₀₂.δ_zero_map]
  · rw [Category.assoc, liftFibre_ι, hface (n + 2) (by omega) h₀₁.map
      (by rw [hL _ (hval _ _)]; simp [f]) _ (by simp), h₀₁.δ_zero_map]
  · have hj' := Fin.lt_def.1 hj
    simp only [Fin.val_castSucc, Fin.val_last] at hj'
    rw [Category.assoc, liftFibre_ι, const_fibreBase_comp_ι, hface j.val (by omega)
      (SSet.const e) (by rw [hL _ (hval _ _)]; simp [f, show j.val ≠ n by omega,
        show j.val ≠ n + 1 by omega, show j.val ≠ n + 2 by omega]) _ rfl, comp_const]

omit [KanComplex E] in
/-- **(L5)** The connecting map is multiplicative in positive degrees. -/
theorem connecting_mul (x y : KanCx.π B (n + 2) (p.app _ e)) :
    connecting p e (n + 1) (x * y) = connecting p e (n + 1) x * connecting p e (n + 1) y := by
  obtain ⟨s₀₁, rfl⟩ := KanCx.π.mk_surjective x
  obtain ⟨s₁₂, rfl⟩ := KanCx.π.mk_surjective y
  have hs := KanCx.mulStruct s₀₁ s₁₂ (Fin.last _)
  rw [KanCx.mul_def, KanCx.mul_def, KanCx.mulAt_eq_of_mulStruct hs,
    connecting_mk_eq_of_deltaStruct (deltaStruct s₀₁),
    connecting_mk_eq_of_deltaStruct (deltaStruct s₁₂),
    connecting_mk_eq_of_deltaStruct (deltaStruct _)]
  exact (KanCx.mulAt_eq_of_mulStruct (nonempty_mulStruct_of_deltaStruct hs (deltaStruct s₀₁)
    (deltaStruct s₁₂) (deltaStruct _)).some).symm

/-! ### Degree zero -/

/-- **(L6)** In degree `0`, loops with the same connecting image differ by the image of a loop
of the total space: `x = p_* z * y` (with `a * b` the loop `a` followed by `b`). -/
theorem exists_eq_mapπ_mul_of_connecting_eq (x y : KanCx.π B 1 (p.app _ e))
    (h : connecting p e 0 x = connecting p e 0 y) :
    ∃ z : KanCx.π E 1 e, x = KanCx.mapπ p rfl z * y := by
  obtain ⟨s, rfl⟩ := KanCx.π.mk_surjective x
  obtain ⟨s', rfl⟩ := KanCx.π.mk_surjective y
  have h' := deltaStruct s'
  rw [connecting_mk_eq_of_deltaStruct (deltaStruct s), connecting_mk_eq_of_deltaStruct h',
    KanCx.π.mk_eq_mk_iff] at h
  obtain ⟨σ⟩ := nonempty_of_relStruct₀ (deltaStruct s) h.some
  -- a 2-simplex of the base with faces `s'` (0) and `s` (1)
  let g : ∀ (j : Fin 3) (_ : j ≠ 2), Δ[1] ⟶ B := fun j _ => if j.val = 0 then s'.map else s.map
  have hg : horn.IsCompatible g := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    simp only [g]
    split_ifs <;> rw [δ_map, δ_map]
  let T := hg.liftOfKanComplex
  have hT0 : stdSimplex.δ 0 ≫ T = s'.map := by
    rw [hg.δ_liftOfKanComplex 0 (by decide)]; simp [g]
  have hT1 : stdSimplex.δ 1 ≫ T = s.map := by
    rw [hg.δ_liftOfKanComplex 1 (by decide)]; simp [g]
  -- lift it to `E` with faces `h'` (0) and `σ` (1)
  let f : ∀ (j : Fin 3) (_ : j ≠ 2), Δ[1] ⟶ E := fun j _ => if j.val = 0 then h'.map else σ.map
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have := Fin.lt_def.1 hjk
    have hk2 : k.val ≠ 2 := fun h => hk (Fin.ext h)
    simp only [f]
    split_ifs <;> try omega
    rw [show k.pred (Fin.ne_zero_of_lt hjk) = 0 from Fin.ext (by simp; omega),
      show j.castPred (Fin.ne_last_of_lt hjk) = 0 from Fin.ext (by simp; omega),
      h'.δ_zero_map, σ.δ_zero_map]
  obtain ⟨L, hL, hLp⟩ := exists_horn_lift p f hf T fun j hj => by
    simp only [f]
    split_ifs with h0
    · obtain rfl : j = 0 := Fin.ext h0
      rw [hT0, h'.map_p]
    · obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [hT1, σ.map_p]
  have hL0 : stdSimplex.δ 0 ≫ L = h'.map := by rw [hL 0 (by decide)]; simp [f]
  have hL1 : stdSimplex.δ 1 ≫ L = σ.map := by rw [hL 1 (by decide)]; simp [f]
  have hz : (∂Δ[1]).ι ≫ (stdSimplex.δ 2 ≫ L) = SSet.const e := by
    refine boundary_ι_comp_eq_const_succ _ _ fun a => ?_
    by_cases ha : a = 0
    · subst ha
      rw [δ_δ_assoc 0 1 0 2 rfl rfl (by decide), hL0, h'.δ_map_eq_const 1 (by decide)]
    · obtain rfl : a = 1 := by fin_cases a <;> simp_all
      rw [δ_δ_assoc 1 1 1 2 rfl rfl le_rfl, hL1, σ.δ_map_eq_const 1 (by decide)]
  have hM : MulStruct (KanCx.push p rfl (mkPt e _ hz)) s' s (Fin.last 0) :=
    { map := T
      δ_castSucc_castSucc_map := hT0
      δ_succ_castSucc_map := hT1
      δ_succ_succ_map := by
        rw [KanCx.push_map, mkPt_map, Category.assoc, hLp]
        rfl
      δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
      δ_map_of_gt := fun j hj => absurd hj (not_lt.2 (Fin.le_last _)) }
  refine ⟨KanCx.π.mk (mkPt e _ hz), ?_⟩
  rw [KanCx.mapπ_mk, KanCx.mul_def, KanCx.mulAt_eq_of_mulStruct hM]

/-! ### Bijectivity when the total space is weakly contractible at `e` -/

omit [KanComplex E] in
/-- The connecting map in positive degrees as a group homomorphism. -/
noncomputable def connectingHom (n : ℕ) :
    KanCx.π B (n + 2) (p.app _ e) →* KanCx.π (fibre p (p.app _ e) : SSet.{u}) (n + 1)
      (fibreBase p e) where
  toFun := connecting p e (n + 1)
  map_one' := connecting_one
  map_mul' := connecting_mul

/-- **(L8)** If all homotopy groups of `E` at `e` are trivial, the connecting map is
bijective in every degree. -/
theorem connecting_bijective (h : ∀ n, Subsingleton (KanCx.π E n e)) (n : ℕ) :
    Function.Bijective (connecting p e n) := by
  refine ⟨?_, fun y => (mapπ_ι_eq_one_iff y).1 ((h n).elim _ _)⟩
  obtain _ | n := n
  · intro x y hxy
    obtain ⟨z, hz⟩ := exists_eq_mapπ_mul_of_connecting_eq x y hxy
    rw [hz, (h 1).elim z 1, KanCx.mapπ_one, one_mul]
  · refine (injective_iff_map_eq_one (connectingHom (e := e) n)).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (connecting_eq_one_iff x).1 hx
    rw [(h (n + 2)).elim z 1, KanCx.mapπ_one]

/-! ### Naturality -/

section Naturality

variable {E' B' : SSet.{u}} {p' : E' ⟶ B'} [Fibration p'] [KanComplex B']
  {fE : E ⟶ E'} {fB : B ⟶ B'}

omit [Fibration p] [KanComplex B] [KanComplex E] [Fibration p'] [KanComplex B'] in
variable (e) in
lemma base_eq (w : fE ≫ p' = p ≫ fB) : fB.app _ (p.app _ e) = p'.app _ (fE.app _ e) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app w _) e).symm

variable (p p' e) in
/-- The map of fibres induced by a commutative square. -/
def fibreMap (w : fE ≫ p' = p ≫ fB) :
    (fibre p (p.app _ e) : SSet.{u}) ⟶ (fibre p' (p'.app _ (fE.app _ e)) : SSet.{u}) :=
  liftFibre _ ((fibre p (p.app _ e)).ι ≫ fE) (by
    rw [Category.assoc, w, fibre_ι_comp_assoc, SSet.const_comp, base_eq e w])

omit [Fibration p] [KanComplex B] [KanComplex E] [Fibration p'] [KanComplex B'] in
@[reassoc (attr := simp)]
lemma fibreMap_ι (w : fE ≫ p' = p ≫ fB) :
    fibreMap p e p' w ≫ (fibre p' (p'.app _ (fE.app _ e))).ι = (fibre p (p.app _ e)).ι ≫ fE :=
  rfl

omit [Fibration p] [KanComplex B] [KanComplex E] [Fibration p'] [KanComplex B'] in
lemma fibreMap_app_fibreBase (w : fE ≫ p' = p ≫ fB) :
    (fibreMap p e p' w).app _ (fibreBase p e) = fibreBase p' (fE.app _ e) := rfl

omit [KanComplex E] in
/-- **(L7)** Naturality of the connecting map. -/
theorem mapπ_fibreMap_connecting (w : fE ≫ p' = p ≫ fB) (x : KanCx.π B (n + 1) (p.app _ e)) :
    KanCx.mapπ (fibreMap p e p' w) (fibreMap_app_fibreBase w) (connecting p e n x) =
      connecting p' (fE.app _ e) n (KanCx.mapπ fB (base_eq e w) x) := by
  obtain ⟨s, rfl⟩ := KanCx.π.mk_surjective x
  have h := deltaStruct s
  rw [connecting_mk_eq_of_deltaStruct h, KanCx.mapπ_mk, KanCx.mapπ_mk]
  exact (connecting_mk_eq_of_deltaStruct
    { map := h.map ≫ fE
      map_p := by rw [Category.assoc, w, ← Category.assoc, h.map_p]; rfl
      δ_zero_map := by
        rw [← Category.assoc, h.δ_zero_map, KanCx.push_map, Category.assoc, Category.assoc,
          fibreMap_ι]
      δ_map_eq_const := fun j hj => by
        rw [← Category.assoc, h.δ_map_eq_const j hj, SSet.const_comp] }).symm

end Naturality

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
