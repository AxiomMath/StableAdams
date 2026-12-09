module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.PrefixSlice
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightKan
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The prefix-slice horn criterion for coCartesian edges

A lifting problem for `c_e` against `∂Δ[q] ⊆ Δ[q]` is the same as a relative `Λ^0[q + 2]` problem
whose edge `01` is `e`: the faces deleting a suffix vertex come from the boundary map, the face
deleting vertex `1` and the base simplex from the map into the pullback. Since lifting against
boundary inclusions is lifting against all monomorphisms, `e` is `p`-coCartesian exactly when every
such horn problem (`n ≥ 2`, including `n = 2`) has a filler over the given base simplex.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace PrefixSlice

universe u

open SSet SSet.stdSimplex

variable {E S : SSet.{u}} (p : E ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ E)

lemma range_map_le_horn {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {i j : Fin (n + 1)} (hj : j ≠ i)
    (hf : j ∉ Set.range f.toOrderHom) : Subcomplex.range (stdSimplex.map f) ≤ horn.{u} n i := by
  rintro U _ ⟨x, rfl⟩
  rw [mem_horn_iff_notMem_range (d := U.unop.len)]
  exact ⟨j, hj, fun ⟨l, hl⟩ => hf ⟨(objEquiv x).toOrderHom l, hl⟩⟩

lemma pjHom_one_notMem {m q : ℕ} (z : ⦋m⦌ ⟶ ⦋q⦌) (j : Fin (q + 1)) (hj : j ∉ Set.range z.toOrderHom) :
    j.succ.succ ∉ Set.range (pjHom 1 z).toOrderHom := by
  rintro ⟨v, hv⟩
  have hv' := congrArg Fin.val hv
  change (pjFun 1 z.toOrderHom v).val = j.val + 1 + 1 at hv'
  by_cases h : v.val < 1 + 1
  · rw [pjFun_val_lt _ _ _ h] at hv'; omega
  · rw [pjFun_val_ge _ _ _ h] at hv'
    exact hj ⟨⟨v - (1 + 1), by have := v.2; simp only [len_mk] at this ⊢; omega⟩, Fin.ext (by omega)⟩

lemma hornEdge_ι (q : ℕ) :
    hornEdge.{u} (q + 1 + 1) (by omega) ≫ (horn (q + 1 + 1) 0).ι = stdSimplex.map (preI 1 q) := rfl

/-- The `q`-simplices of `E_{e/}` cut out by a relative horn: `z ↦ a ∘ (id ⋆ z)`. -/
def hornSlice {q : ℕ} (a : (horn.{u} (q + 1 + 1) 0 : SSet.{u}) ⟶ E)
    (he : hornEdge (q + 1 + 1) (by omega) ≫ a = e) : (boundary.{u} q : SSet.{u}) ⟶ slice e where
  app U := ↾fun z => ⟨Subcomplex.lift (stdSimplex.map (pjHom (q' := U.unop.len) 1 (objEquiv z.1))) (by
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range (d := U.unop.len) z.1).1 z.2
      exact range_map_le_horn _ (j := j.succ.succ) (Fin.succ_ne_zero _) (pjHom_one_notMem _ j hj)) ≫ a, by
    rw [← he, ← Category.assoc]
    congr 1
    rw [← cancel_mono (horn _ 0).ι, Category.assoc, Subcomplex.lift_ι, ← Functor.map_comp, preI_pjHom]
    rfl⟩
  naturality U V φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
    change Subcomplex.lift _ _ ≫ a = stdSimplex.map (pjHom 1 φ.unop) ≫ Subcomplex.lift _ _ ≫ a
    rw [← Category.assoc]
    congr 1
    rw [← cancel_mono (horn _ 0).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, ← Functor.map_comp,
      pjHom_comp]
    rfl

/-- Faces of slice simplices: `δ_{i + 2} σ` is the `i`-th face of `σ ∈ E_{e/}`. -/
lemma δ_val {n : ℕ} (M : (Δ[n + 1] : SSet.{u}) ⟶ slice e) (i : Fin (n + 2)) :
    stdSimplex.δ i.succ.succ ≫ (yonedaEquiv M).1 = (yonedaEquiv (stdSimplex.δ i ≫ M)).1 := by
  have := yonedaEquiv_naturality (SimplexCategory.δ i) M
  change _ = (yonedaEquiv (stdSimplex.map (SimplexCategory.δ i) ≫ M)).1
  rw [← this]
  change _ = stdSimplex.map (pjHom 1 (SimplexCategory.δ i)) ≫ _
  rw [pjHom_one_δ]
  rfl

lemma face_eq_of_fac {q : ℕ} (a : (horn.{u} (q + 1 + 1) 0 : SSet.{u}) ⟶ E)
    (he : hornEdge (q + 1 + 1) (by omega) ≫ a = e) (L : (Δ[q] : SSet.{u}) ⟶ slice e)
    (hL : (boundary q).ι ≫ L = hornSlice e a he) (i : Fin (q + 1)) :
    stdSimplex.δ i.succ.succ ≫ (yonedaEquiv L).1 = horn.ι 0 i.succ.succ (Fin.succ_ne_zero _) ≫ a := by
  cases q with
  | zero =>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    have h1 : stdSimplex.δ.{u} ((0 : Fin 1).succ.succ) = stdSimplex.map (preI 1 0) := by
      change stdSimplex.map (SimplexCategory.δ _) = stdSimplex.map _
      congr 1; ext j : 3; fin_cases j <;> rfl
    have h2 : horn.ι.{u} (0 : Fin 3) ((0 : Fin 1).succ.succ) (Fin.succ_ne_zero _) = hornEdge (0 + 1 + 1) (by omega) := by
      rw [← cancel_mono (horn _ 0).ι, horn.ι_ι, hornEdge_ι, h1]
    rw [h1, (yonedaEquiv L).2, h2, he]
  | succ q' =>
    have h := congrArg (fun F : (boundary.{u} (q' + 1) : SSet.{u}) ⟶ slice e =>
      (yonedaEquiv (boundary.ι i ≫ F) : (slice e).obj (op ⦋q'⦌)).1) hL
    simp only [boundary.ι_ι_assoc] at h
    rw [δ_val, h]
    change Subcomplex.lift _ _ ≫ a = _
    congr 1
    rw [← cancel_mono (horn _ 0).ι, Subcomplex.lift_ι, horn.ι_ι]
    exact (congrArg stdSimplex.map (pjHom_one_δ i))

/-- **coCartesian edges fill relative initial horns.** -/
theorem hornLift_of_isCoCartesian (h : IsCoCartesian p e) {q : ℕ}
    (a : (horn.{u} (q + 1 + 1) 0 : SSet.{u}) ⟶ E) (b : (Δ[q + 1 + 1] : SSet.{u}) ⟶ S)
    (hab : a ≫ p = (horn (q + 1 + 1) 0).ι ≫ b) (he : hornEdge (q + 1 + 1) (by omega) ≫ a = e) :
    ∃ l : (Δ[q + 1 + 1] : SSet.{u}) ⟶ E, (horn (q + 1 + 1) 0).ι ≫ l = a ∧ l ≫ p = b := by
  let Λ := horn.{u} (q + 1 + 1) 0
  let t := hornSlice e a he
  have hu : stdSimplex.map (preI 0 q) ≫ horn.ι 0 1 (by simp) ≫ a = src e := by
    rw [← he]
    change _ = stdSimplex.δ 1 ≫ hornEdge _ _ ≫ a
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono Λ.ι, Category.assoc, horn.ι_ι, Category.assoc, hornEdge_ι]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp, preI_zero_δ]
  let u0 : (slice (src e)).obj (op ⦋q⦌) := ⟨horn.ι 0 1 (by simp) ≫ a, hu⟩
  let v0 : (slice (e ≫ p)).obj (op ⦋q⦌) := ⟨b, by
    rw [← he, Category.assoc, hab, ← Category.assoc, hornEdge_ι]⟩
  let X : (cTarget p e).obj (op ⦋q⦌) := ⟨(u0, v0), by
    change (horn.ι 0 1 _ ≫ a) ≫ p = _
    rw [Category.assoc, hab, horn.ι_ι_assoc]⟩
  let w : (Δ[q] : SSet.{u}) ⟶ cTarget p e := yonedaEquiv.symm X
  have sq : CommSq t (boundary q).ι (cMap p e) w := ⟨by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change stdSimplex.δ 1 ≫ Subcomplex.lift _ _ ≫ a =
        stdSimplex.map (pjHom 0 (objEquiv z.1)) ≫ horn.ι 0 1 _ ≫ a
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono Λ.ι, Category.assoc, Subcomplex.lift_ι, Category.assoc, horn.ι_ι]
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← Functor.map_comp, ← Functor.map_comp, pjHom_zero_δ]
    · change (Subcomplex.lift _ _ ≫ a) ≫ p = stdSimplex.map (pjHom 1 (objEquiv z.1)) ≫ b
      rw [Category.assoc, hab, ← Category.assoc, Subcomplex.lift_ι]⟩
  have hl : HasLiftingProperty (boundary q).ι (cMap p e) := h _ (monomorphisms.infer_property _)
  let L := sq.lift
  have hX : yonedaEquiv (L ≫ cMap p e) = X := by rw [sq.fac_right]; exact Equiv.apply_symm_apply _ _
  have h1 : stdSimplex.δ 1 ≫ (yonedaEquiv L).1 = horn.ι 0 1 (by simp) ≫ a := congrArg (fun x => x.1.1.1) hX
  have h2 : (yonedaEquiv L).1 ≫ p = b := congrArg (fun x => x.1.2.1) hX
  refine ⟨(yonedaEquiv L).1, ?_, h2⟩
  refine horn.hom_ext' fun j hj => ?_
  rw [horn.ι_ι_assoc]
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
  cases j' using Fin.cases with
  | zero => exact h1
  | succ i => exact face_eq_of_fac e a he L sq.fac_left i

/-! ### From horn fillers to boundary lifts -/

lemma pjHom_zero_δ' {q' : ℕ} (i : Fin (q' + 2)) : pjHom 0 (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
  ext v : 3
  change pjFun 0 (Fin.succAbove i) v = Fin.succAbove i.succ v
  apply Fin.ext
  unfold pjFun
  by_cases h : v.val < 1
  · have : v.castSucc < i.succ := by rw [Fin.lt_def]; simp; omega
    simp [h, Fin.succAbove_of_castSucc_lt _ _ this]
  · simp only [h, dite_false]
    by_cases h' : v.val - 1 < i.val
    · have e1 : (⟨v - 1, by have := v.2; simp only [len_mk] at this; omega⟩ : Fin (q' + 1)).castSucc < i := by
        rw [Fin.lt_def]; simpa using h'
      have e2 : v.castSucc < i.succ := by rw [Fin.lt_def]; simp; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ e1, Fin.succAbove_of_castSucc_lt _ _ e2]
      simp; omega
    · have e1 : i ≤ (⟨v - 1, by have := v.2; simp only [len_mk] at this; omega⟩ : Fin (q' + 1)).castSucc := by
        rw [Fin.le_def]; simp; omega
      have e2 : i.succ ≤ v.castSucc := by rw [Fin.le_def]; simp; omega
      rw [Fin.succAbove_of_le_castSucc _ _ e1, Fin.succAbove_of_le_castSucc _ _ e2]
      simp; omega

/-- The `m`-th face of a boundary map into `E_{e/}`, as a simplex of `E`. -/
abbrev tface {q' : ℕ} (t : (boundary.{u} (q' + 1) : SSet.{u}) ⟶ slice e) (m : Fin (q' + 2)) :
    (Δ[q' + 1 + 1] : SSet.{u}) ⟶ E :=
  (yonedaEquiv (boundary.ι m ≫ t) : (slice e).obj (op ⦋q'⦌)).1

section Square

variable {q' : ℕ} (t : (boundary.{u} (q' + 1) : SSet.{u}) ⟶ slice e)
  (w : (Δ[q' + 1] : SSet.{u}) ⟶ cTarget p e) (sqw : t ≫ cMap p e = (boundary (q' + 1)).ι ≫ w)

include sqw in
lemma sq_face (m : Fin (q' + 2)) : yonedaEquiv (boundary.ι m ≫ t ≫ cMap p e) =
    (cTarget p e).map (SimplexCategory.δ m).op (yonedaEquiv w) := by
  rw [sqw, boundary.ι_ι_assoc]
  exact (yonedaEquiv_naturality (SimplexCategory.δ m) w).symm

include sqw in
lemma sq_fst (m : Fin (q' + 2)) :
    stdSimplex.δ 1 ≫ tface e t m = stdSimplex.δ m.succ ≫ (yonedaEquiv w).1.1.1 := by
  have h := congrArg (fun x => x.1.1.1) (sq_face p e t w sqw m)
  refine h.trans ?_
  change stdSimplex.map (pjHom 0 (SimplexCategory.δ m)) ≫ _ = _
  rw [pjHom_zero_δ']
  rfl

include sqw in
lemma sq_snd (m : Fin (q' + 2)) :
    tface e t m ≫ p = stdSimplex.δ m.succ.succ ≫ (yonedaEquiv w).1.2.1 := by
  have h := congrArg (fun x => x.1.2.1) (sq_face p e t w sqw m)
  refine h.trans ?_
  change stdSimplex.map (pjHom 1 (SimplexCategory.δ m)) ≫ _ = _
  rw [pjHom_one_δ]
  rfl

end Square

lemma preI_one_eq_δ (q' : ℕ) : stdSimplex.{u}.map (preI 1 (q' + 1)) =
    stdSimplex.{u}.map (preI 1 q') ≫ stdSimplex.δ (0 : Fin (q' + 2)).succ.succ := by
  change _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  ext v : 3
  fin_cases v <;> rfl

lemma δ_one_eq_preI_zero : stdSimplex.δ.{u} (1 : Fin 2) = stdSimplex.map (preI 0 0) := by
  change stdSimplex.map _ = stdSimplex.map _
  congr 1
  ext v : 3
  fin_cases v
  rfl

lemma δ_two_eq_preI_one : stdSimplex.δ.{u} (2 : Fin 3) = stdSimplex.map (preI 1 0) := by
  change stdSimplex.map _ = stdSimplex.map _
  congr 1
  ext v : 3
  fin_cases v <;> rfl

/-- Boundary lifts in positive dimension from relative horn fillers. -/
theorem boundaryLift_succ {q' : ℕ}
    (H : ∀ (a : (horn.{u} (q' + 1 + 1 + 1) 0 : SSet.{u}) ⟶ E) (b : (Δ[q' + 1 + 1 + 1] : SSet.{u}) ⟶ S),
      a ≫ p = (horn (q' + 1 + 1 + 1) 0).ι ≫ b → hornEdge (q' + 1 + 1 + 1) (by omega) ≫ a = e →
        ∃ l : (Δ[q' + 1 + 1 + 1] : SSet.{u}) ⟶ E, (horn (q' + 1 + 1 + 1) 0).ι ≫ l = a ∧ l ≫ p = b)
    (t : (boundary.{u} (q' + 1) : SSet.{u}) ⟶ slice e) (w : (Δ[q' + 1] : SSet.{u}) ⟶ cTarget p e)
    (sqw : t ≫ cMap p e = (boundary (q' + 1)).ι ≫ w) :
    ∃ L : (Δ[q' + 1] : SSet.{u}) ⟶ slice e, (boundary (q' + 1)).ι ≫ L = t ∧ L ≫ cMap p e = w := by
  let Λ := horn.{u} (q' + 1 + 1 + 1) 0
  let X := yonedaEquiv w
  let σu : (Δ[q' + 1 + 1] : SSet.{u}) ⟶ E := X.1.1.1
  let σv : (Δ[q' + 1 + 1 + 1] : SSet.{u}) ⟶ S := X.1.2.1
  let f : ∀ j : Fin (q' + 1 + 1 + 2), j ≠ 0 → ((Δ[q' + 1 + 1] : SSet.{u}) ⟶ E) := fun j hj =>
    Fin.cases (motive := fun _ => (Δ[q' + 1 + 1] : SSet.{u}) ⟶ E) σu (tface e t) (j.pred hj)
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
    obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
    have hjk' : j' < k' := Fin.succ_lt_succ_iff.1 hjk
    obtain ⟨k'', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjk')
    simp only [Fin.pred_succ]
    cases j' using Fin.cases with
    | zero =>
      have hc : ∀ h, ((0 : Fin (q' + 1 + 2)).succ).castPred h = 1 := fun _ => Fin.ext rfl
      rw [hc]
      exact (sq_fst p e t w sqw k'').symm
    | succ m =>
      have hmk : m < k'' := Fin.succ_lt_succ_iff.1 hjk'
      change stdSimplex.δ k''.succ ≫ tface e t m = stdSimplex.δ (m.succ.succ.castPred _) ≫ tface e t k''
      cases q' with
      | zero =>
        obtain rfl : m = 0 := Fin.ext (by
          have := hmk; rw [Fin.lt_def] at this; have := k''.2; simp only [Fin.val_zero]; omega)
        obtain rfl : k'' = 1 := Fin.ext (by
          have := hmk; rw [Fin.lt_def] at this; have := k''.2; simp only [Fin.val_zero, Fin.val_one] at *; omega)
        have h2 : stdSimplex.δ.{u} ((1 : Fin 2).succ) = stdSimplex.δ (2 : Fin 3) := rfl
        have h2' : stdSimplex.δ.{u} (((0 : Fin 2).succ.succ).castPred (by decide)) = stdSimplex.δ (2 : Fin 3) := rfl
        rw [h2, h2', δ_two_eq_preI_one, (yonedaEquiv (boundary.ι 0 ≫ t)).2, (yonedaEquiv (boundary.ι 1 ≫ t)).2]
      | succ q'' =>
        obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hmk)
        have hmr : m.castPred (Fin.ne_last_of_lt hmk) ≤ r := by
          rw [Fin.le_def]; have := hmk; rw [Fin.lt_def] at this; simp at this ⊢; omega
        have hc : m.succ.succ.castPred (by simpa using Fin.ne_last_of_lt hmk) =
            (m.castPred (Fin.ne_last_of_lt hmk)).succ.succ := Fin.ext (by simp)
        have hδ : stdSimplex.δ r ≫ boundary.ι m = stdSimplex.δ (m.castPred (Fin.ne_last_of_lt hmk)) ≫
            boundary.ι r.succ := by
          rw [← cancel_mono (boundary _).ι, Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι,
            stdSimplex.δ_comp_δ hmr, Fin.castSucc_castPred]
        rw [hc, δ_val, δ_val, ← Category.assoc, ← Category.assoc, hδ]
  let a := hf.desc
  have ha : ∀ j hj, horn.ι 0 j hj ≫ a = f j hj := hf.ι_desc
  have hab : a ≫ p = Λ.ι ≫ σv := by
    refine horn.hom_ext' fun j hj => ?_
    rw [← Category.assoc, ha, horn.ι_ι_assoc]
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
    cases j' using Fin.cases with
    | zero => exact X.2
    | succ m => exact sq_snd p e t w sqw m
  have hEdge : hornEdge (q' + 1 + 1 + 1) (by omega) =
      stdSimplex.map (preI 1 q') ≫ horn.ι 0 (0 : Fin (q' + 2)).succ.succ (Fin.succ_ne_zero _) := by
    rw [← cancel_mono Λ.ι, hornEdge_ι, Category.assoc, horn.ι_ι, preI_one_eq_δ]
  have he : hornEdge (q' + 1 + 1 + 1) (by omega) ≫ a = e := by
    rw [hEdge, Category.assoc, ha]
    exact (yonedaEquiv (boundary.ι 0 ≫ t)).2
  obtain ⟨l, hl₁, hl₂⟩ := H a σv hab he
  have hpre : stdSimplex.map (preI 1 (q' + 1)) ≫ l = e := by
    rw [← hornEdge_ι, Category.assoc, hl₁, he]
  let L : (Δ[q' + 1] : SSet.{u}) ⟶ slice e := yonedaEquiv.symm (⟨l, hpre⟩ : (slice e).obj (op ⦋q' + 1⦌))
  have hL : yonedaEquiv L = ⟨l, hpre⟩ := Equiv.apply_symm_apply _ _
  refine ⟨L, boundary.hom_ext fun m => ?_, SSet.yonedaEquiv.injective ?_⟩
  · rw [boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    apply Subtype.ext
    rw [← δ_val, hL]
    change stdSimplex.δ m.succ.succ ≫ l = tface e t m
    rw [← horn.ι_ι_assoc 0 m.succ.succ (Fin.succ_ne_zero _), hl₁, ha]
    rfl
  · refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change stdSimplex.δ 1 ≫ (yonedaEquiv L).1 = σu
      rw [hL]
      change stdSimplex.δ 1 ≫ l = σu
      rw [← horn.ι_ι_assoc 0 1 (by simp), hl₁, ha]
      rfl
    · change (yonedaEquiv L).1 ≫ p = σv
      rw [hL]
      exact hl₂

/-- Boundary lifts in dimension zero from relative `Λ^0[2]` fillers. -/
theorem boundaryLift_zero
    (H : ∀ (a : (horn.{u} (0 + 1 + 1) 0 : SSet.{u}) ⟶ E) (b : (Δ[0 + 1 + 1] : SSet.{u}) ⟶ S),
      a ≫ p = (horn (0 + 1 + 1) 0).ι ≫ b → hornEdge (0 + 1 + 1) (by omega) ≫ a = e →
        ∃ l : (Δ[0 + 1 + 1] : SSet.{u}) ⟶ E, (horn (0 + 1 + 1) 0).ι ≫ l = a ∧ l ≫ p = b)
    (t : (boundary.{u} 0 : SSet.{u}) ⟶ slice e) (w : (Δ[0] : SSet.{u}) ⟶ cTarget p e) :
    ∃ L : (Δ[0] : SSet.{u}) ⟶ slice e, (boundary 0).ι ≫ L = t ∧ L ≫ cMap p e = w := by
  let Λ := horn.{u} (0 + 1 + 1) 0
  let X := yonedaEquiv w
  let σu : (Δ[1] : SSet.{u}) ⟶ E := X.1.1.1
  let σv : (Δ[2] : SSet.{u}) ⟶ S := X.1.2.1
  let f : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ E) := fun j hj =>
    Fin.cases (motive := fun _ => (Δ[1] : SSet.{u}) ⟶ E) σu (fun _ => e) (j.pred hj)
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    change stdSimplex.δ 1 ≫ σu = stdSimplex.δ 1 ≫ e
    exact (congrArg (· ≫ σu) δ_one_eq_preI_zero).trans X.1.1.2
  let a := hf.desc
  have ha : ∀ j hj, horn.ι 0 j hj ≫ a = f j hj := hf.ι_desc
  have hab : a ≫ p = Λ.ι ≫ σv := by
    refine horn.hom_ext' fun j hj => ?_
    rw [← Category.assoc, ha, horn.ι_ι_assoc]
    fin_cases j
    · exact absurd rfl hj
    · exact X.2
    · change e ≫ p = stdSimplex.δ 2 ≫ σv
      rw [δ_two_eq_preI_one]
      exact X.1.2.2.symm
  have hEdge : hornEdge (0 + 1 + 1) (by omega) = horn.ι 0 2 (by decide) := by
    rw [← cancel_mono Λ.ι, hornEdge_ι, horn.ι_ι, δ_two_eq_preI_one]
  have he : hornEdge (0 + 1 + 1) (by omega) ≫ a = e := by rw [hEdge, ha]; rfl
  obtain ⟨l, hl₁, hl₂⟩ := H a σv hab he
  have hpre : stdSimplex.map (preI 1 0) ≫ l = e := by
    rw [← hornEdge_ι, Category.assoc, hl₁, he]
  let L : (Δ[0] : SSet.{u}) ⟶ slice e := yonedaEquiv.symm (⟨l, hpre⟩ : (slice e).obj (op ⦋0⦌))
  have hL : yonedaEquiv L = ⟨l, hpre⟩ := Equiv.apply_symm_apply _ _
  refine ⟨L, boundary.hom_ext₀, SSet.yonedaEquiv.injective ?_⟩
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change stdSimplex.δ 1 ≫ (yonedaEquiv L).1 = σu
    rw [hL]
    change stdSimplex.δ 1 ≫ l = σu
    rw [← horn.ι_ι_assoc 0 1 (by decide), hl₁, ha]
    rfl
  · change (yonedaEquiv L).1 ≫ p = σv
    rw [hL]
    exact hl₂

theorem isCoCartesian_of_hornLift
    (H : ∀ (q : ℕ) (a : (horn.{u} (q + 1 + 1) 0 : SSet.{u}) ⟶ E) (b : (Δ[q + 1 + 1] : SSet.{u}) ⟶ S),
      a ≫ p = (horn (q + 1 + 1) 0).ι ≫ b → hornEdge (q + 1 + 1) (by omega) ≫ a = e →
        ∃ l : (Δ[q + 1 + 1] : SSet.{u}) ⟶ E, (horn (q + 1 + 1) 0).ι ≫ l = a ∧ l ≫ p = b) :
    IsCoCartesian p e := by
  unfold IsCoCartesian
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨q⟩
  constructor
  intro t w sq
  have key : ∃ L : (Δ[q] : SSet.{u}) ⟶ slice e, (boundary q).ι ≫ L = t ∧ L ≫ cMap p e = w := by
    cases q with
    | zero => exact boundaryLift_zero p e (H 0) t w
    | succ q' => exact boundaryLift_succ p e (H (q' + 1)) t w sq.w
  obtain ⟨L, h₁, h₂⟩ := key
  exact ⟨⟨{ l := L, fac_left := h₁, fac_right := h₂ }⟩⟩

/-- **The prefix-slice horn criterion**: `e` is `p`-coCartesian (`c_e` lifts against all
monomorphisms) exactly when every relative `Λ^0[n] → E` over `Δ[n] → S`, `n ≥ 2`, whose edge `01` is
`e`, has a filler extending the whole horn over exactly the given base simplex. -/
theorem isCoCartesian_iff :
    IsCoCartesian p e ↔ ∀ (N : ℕ) (hN : 2 ≤ N) (a : (horn.{u} N 0 : SSet.{u}) ⟶ E) (b : (Δ[N] : SSet.{u}) ⟶ S),
      a ≫ p = (horn N 0).ι ≫ b → hornEdge N hN ≫ a = e →
        ∃ l : (Δ[N] : SSet.{u}) ⟶ E, (horn N 0).ι ≫ l = a ∧ l ≫ p = b := by
  constructor
  · intro h N hN a b hab he
    obtain ⟨q, rfl⟩ : ∃ q, N = q + 1 + 1 := ⟨N - 2, by omega⟩
    exact hornLift_of_isCoCartesian p e h a b hab he
  · intro H
    exact isCoCartesian_of_hornLift p e fun q a b hab he => H (q + 1 + 1) (by omega) a b hab he

/-- **Edges with an inverse and both inverse triangles are coCartesian**: for an inner fibration
`p : E → S` over a quasicategory, an edge `e` with `g` and triangles `α = (e, g, 1)`, `β = (g, e, 1)` in
`E` is `p`-coCartesian in the prefix-slice convention. -/
theorem isCoCartesian_of_inverse [InnerFibration p] [Quasicategory S] (g : (Δ[1] : SSet.{u}) ⟶ E)
    (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = e) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = e)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e) :
    IsCoCartesian p e := by
  refine (isCoCartesian_iff p e).2 fun N hN a b hab he => ?_
  subst he
  exact hornZero_lift_gen p hN a b hab g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁

/-- **Relative initial horns with an invertible first edge, by the coCartesian route**: the edge `01`
is `p`-coCartesian by `isCoCartesian_of_inverse`, and the prefix-slice horn criterion fills the
horn over the given base simplex (`proof-source-inverse-triangles-relative-outer-horns`, initial
clause). -/
theorem hornZero_lift_of_inverse [InnerFibration p] [Quasicategory S]
    {N : ℕ} (hN : 2 ≤ N) (a : (horn.{u} N 0 : SSet.{u}) ⟶ E) (b : (Δ[N] : SSet.{u}) ⟶ S)
    (hab : a ≫ p = (horn N 0).ι ≫ b) (g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = hornEdge N hN ≫ a) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ hornEdge N hN ≫ a)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = hornEdge N hN ≫ a)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ hornEdge N hN ≫ a) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ E, (horn N 0).ι ≫ l = a ∧ l ≫ p = b :=
  (isCoCartesian_iff p _).1 (isCoCartesian_of_inverse p _ g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁) N hN a b hab rfl

end PrefixSlice

end StableAdams.SectionedFibrationClassification
