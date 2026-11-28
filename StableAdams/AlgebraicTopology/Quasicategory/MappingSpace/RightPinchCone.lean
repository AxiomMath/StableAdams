module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.VertexSlice
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Quasicategory.Slice.RelativeRightFibration
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cone model of `D_{/y}` and its contraction

`C_y` has `q`-simplices the `(q + 1)`-simplices of `D` with last vertex `y`, operators extended by the
last vertex; it is isomorphic to the endpoint slice `D_{/y}` (the join `Δ[q] ⋆ Δ[0]` is all of
`Δ[q + 1]`), so its initial-face projection to `D` is a right fibration for a quasicategory `D`, and
its fiber over `x` is `Map^R_D(x, y)`. The contraction `H(σ, t) = σ ∘ ρ_t`,
`ρ_t(i) = i` if `t(i) = 0`, else the last vertex, satisfies `H(-, 0) = 1`, `H(-, 1) = v` (the
degenerate cone at `y`) and `H(v, t) = v`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace RPinch

universe u

open SSet MappingSpace OrdJoin

variable {D : SSet.{u}} (y : D _⦋0⦌)

/-- **The cone model `C_y`**: `(q + 1)`-simplices with last vertex `y`. -/
def CY : SSet.{u} where
  obj U := {σ : D _⦋U.unop.len + 1⦌ // D.map (fin _).op σ = y}
  map θ := ↾fun σ => ⟨D.map (ext θ.unop).op σ.1, by
    rw [← Functor.map_comp_apply, ← op_comp, fin_ext, σ.2]⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
    change D.map (ext (𝟙 _)).op σ.1 = σ.1
    rw [ext_id, op_id, Functor.map_id_apply])
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
    change D.map (ext (θ'.unop ≫ θ.unop)).op σ.1 = D.map (ext θ'.unop).op (D.map (ext θ.unop).op σ.1)
    rw [ext_comp, op_comp, Functor.map_comp_apply])

lemma CY_map_val {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (σ : (CY y).obj U) :
    ((CY y).map θ σ).1 = D.map (ext θ.unop).op σ.1 := rfl

/-- The initial-face projection `C_y → D`. -/
def py : CY y ⟶ D where
  app U := ↾fun σ => D.map (ini _).op σ.1
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun σ => by
    change D.map (ini _).op (D.map (ext θ.unop).op σ.1) = D.map θ (D.map (ini _).op σ.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ini_ext]
    rfl

/-! ### Comparison with the endpoint slice -/

lemma preHom_eq (q : ℕ) : preHom (r := q) 0 = ini q := by
  ext i : 3
  change (⟨i, _⟩ : Fin (q + 1 + 0 + 1)) = (Fin.last _).succAbove i
  rw [Fin.succAbove_last]
  rfl

lemma sufHom_eq (q : ℕ) : sufHom (m := 0) q = fin q := by
  ext j : 3
  rw [Subsingleton.elim (α := Fin 1) j 0]
  rfl

lemma joinHom_eq {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) : joinHom 0 θ = ext θ := by
  ext v : 3
  by_cases h : v = Fin.last _
  · subst h
    change joinFun 0 θ.toOrderHom (Fin.last _) = (ext θ).toOrderHom (Fin.last _)
    rw [ext_apply_last]
    simp [joinFun, suf]
    rfl
  · obtain ⟨v', rfl⟩ := Fin.eq_castSucc_of_ne_last h
    change joinFun 0 θ.toOrderHom v'.castSucc = (ext θ).toOrderHom v'.castSucc
    rw [ext_apply_castSucc]
    simp [joinFun, pre, v'.2]
    rfl

lemma mem_join_top {q : ℕ} {U : SimplexCategoryᵒᵖ} (z : (Δ[q + 1 + 0] : SSet.{u}).obj U) :
    z ∈ (join (⊤ : (Δ[q] : SSet.{u}).Subcomplex) (⊤ : (Δ[0] : SSet.{u}).Subcomplex)).obj U :=
  ⟨le_top, le_top⟩

/-- `Δ[q + 1] → J_q(⊤)`, the inverse of the inclusion. -/
def jTop (q : ℕ) : (Δ[q + 1] : SSet.{u}) ⟶ J q (⊤ : (Δ[0] : SSet.{u}).Subcomplex) :=
  Subcomplex.lift (𝟙 (Δ[q + 1 + 0] : SSet.{u})) (by rintro U _ ⟨z, rfl⟩; exact mem_join_top z)

lemma jTop_ι (q : ℕ) : jTop.{u} q ≫ (join ⊤ ⊤).ι = 𝟙 _ := rfl

lemma ι_jTop (q : ℕ) : (join (⊤ : (Δ[q] : SSet.{u}).Subcomplex) (⊤ : (Δ[0] : SSet.{u}).Subcomplex)).ι ≫ jTop q = 𝟙 _ := by
  rw [← cancel_mono (join ⊤ ⊤).ι, Category.assoc, jTop_ι, Category.comp_id, Category.id_comp]

lemma fin_jTop (q : ℕ) : SSet.stdSimplex.map (fin q) ≫ jTop.{u} q =
    inv (⊤ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ sufIncl ⊤ (⊤ : (Δ[0] : SSet.{u}).Subcomplex) := by
  rw [IsIso.eq_inv_comp, ← cancel_mono (join ⊤ ⊤).ι, Category.assoc, Category.assoc, jTop_ι, Category.comp_id,
    sufIncl_ι, sufHom_eq]

lemma ini_jTop (q : ℕ) : SSet.stdSimplex.map (ini q) ≫ jTop.{u} q = preIncl (q := q) (⊤ : (Δ[0] : SSet.{u}).Subcomplex) := by
  rw [← cancel_mono (join ⊤ ⊤).ι, Category.assoc, jTop_ι, Category.comp_id, preIncl_ι, preHom_eq]

lemma ext_jTop {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) :
    jTop.{u} p ≫ jMap (⊤ : (Δ[0] : SSet.{u}).Subcomplex) θ = SSet.stdSimplex.map (ext θ) ≫ jTop q := by
  rw [← cancel_mono (join ⊤ ⊤).ι, Category.assoc, jMap_ι, ← Category.assoc, jTop_ι, Category.id_comp,
    Category.assoc, jTop_ι, Category.comp_id, joinHom_eq]

lemma vtx_eq' : vtx y = (⊤ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm y := rfl

/-- `D_{/y} → C_y`. -/
def toCY : endSlice y ⟶ CY y where
  app U := ↾fun f => ⟨SSet.yonedaEquiv (jTop _ ≫ f.1), by
    rw [SSet.yonedaEquiv_naturality, ← Category.assoc, fin_jTop, Category.assoc, f.2, vtx_eq', IsIso.inv_hom_id_assoc,
      Equiv.apply_symm_apply]⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change SSet.yonedaEquiv (jTop _ ≫ jMap _ θ.unop ≫ f.1) = D.map (ext θ.unop).op (SSet.yonedaEquiv (jTop _ ≫ f.1))
    rw [SSet.yonedaEquiv_naturality, ← Category.assoc, ext_jTop, Category.assoc])

/-- `C_y → D_{/y}`. -/
def ofCY : CY y ⟶ endSlice y where
  app U := ↾fun σ => ⟨(join (r := U.unop.len) (m := 0) ⊤ ⊤).ι ≫ SSet.yonedaEquiv.symm σ.1, by
    rw [← Category.assoc, sufIncl_ι, Category.assoc, sufHom_eq, SSet.yonedaEquiv_symm_naturality_left, σ.2]
    rfl⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
    change (join ⊤ ⊤).ι ≫ SSet.yonedaEquiv.symm (D.map (ext θ.unop).op σ.1) =
      jMap _ θ.unop ≫ (join (r := U.unop.len) (m := 0) ⊤ ⊤).ι ≫ SSet.yonedaEquiv.symm σ.1
    rw [← SSet.yonedaEquiv_symm_naturality_left, ← Category.assoc, ← Category.assoc, jMap_ι, joinHom_eq])

/-- **`D_{/y} ≅ C_y`.** -/
noncomputable def sliceIso : endSlice y ≅ CY y where
  hom := toCY y
  inv := ofCY y
  hom_inv_id := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_)
    change (join (r := U.unop.len) (m := 0) ⊤ ⊤).ι ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (jTop _ ≫ f.1)) = f.1
    rw [Equiv.symm_apply_apply, ← Category.assoc, ι_jTop, Category.id_comp]
  inv_hom_id := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_)
    change SSet.yonedaEquiv (jTop _ ≫ (join (r := U.unop.len) (m := 0) ⊤ ⊤).ι ≫ SSet.yonedaEquiv.symm σ.1) = σ.1
    rw [← Category.assoc, jTop_ι, Category.id_comp, Equiv.apply_symm_apply]

lemma sliceIso_py : (sliceIso y).hom ≫ py y = endProj y := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
  change D.map (ini _).op (SSet.yonedaEquiv (jTop _ ≫ f.1)) = SSet.yonedaEquiv (preIncl _ ≫ f.1)
  rw [SSet.yonedaEquiv_naturality, ← Category.assoc, ini_jTop]

/-- **`C_y → D` is a right fibration** for a quasicategory `D`. -/
theorem py_rightFibration [Quasicategory D] : rightFibrations (py y) := by
  have h := (endProj_rightFibration y).1
  have e : py y = (sliceIso y).inv ≫ endProj y := by rw [← sliceIso_py, Iso.inv_hom_id_assoc]
  rw [e]
  exact rightFibrations_closure.1.comp_mem _ _ (rightFibrations_of_isIso _) h

variable (x : D _⦋0⦌)

/-- `Map^R(x, y)` in the join convention is the cone convention `RMap`. -/
def rightToR : rightMap x y ⟶ RMap x y where
  app U := ↾fun f => ⟨SSet.yonedaEquiv (jTop _ ≫ f.1.1), by
    refine ⟨?_, ?_⟩
    · rw [SSet.yonedaEquiv_naturality, ← Category.assoc, ini_jTop, f.2]
      rfl
    · exact ((toCY y).app U f.1).2⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change SSet.yonedaEquiv (jTop _ ≫ jMap _ θ.unop ≫ f.1.1) = D.map (ext θ.unop).op (SSet.yonedaEquiv (jTop _ ≫ f.1.1))
    rw [SSet.yonedaEquiv_naturality, ← Category.assoc, ext_jTop, Category.assoc])

def rToRight : RMap x y ⟶ rightMap x y where
  app U := ↾fun σ => ⟨(ofCY y).app U ⟨σ.1, σ.2.2⟩, by
    change preIncl _ ≫ (join (r := U.unop.len) (m := 0) ⊤ ⊤).ι ≫ SSet.yonedaEquiv.symm σ.1 = _
    rw [← Category.assoc, preIncl_ι, preHom_eq, SSet.yonedaEquiv_symm_naturality_left, σ.2.1]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun σ => by
    apply Subtype.ext
    exact NatTrans.naturality_apply (ofCY y) θ ⟨σ.1, σ.2.2⟩

/-- **`Map^R(x, y)` in both conventions.** -/
noncomputable def rIso : rightMap x y ≅ RMap x y where
  hom := rightToR y x
  inv := rToRight y x
  hom_inv_id := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
    apply Subtype.ext
    exact congrArg (fun F => F.app U f.1) (sliceIso y).hom_inv_id
  inv_hom_id := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
      change SSet.yonedaEquiv (jTop _ ≫ (join (r := U.unop.len) (m := 0) ⊤ ⊤).ι ≫ SSet.yonedaEquiv.symm σ.1) = σ.1
      rw [← Category.assoc, jTop_ι, Category.id_comp, Equiv.apply_symm_apply]))

/-! ### The terminal contraction -/

/-- `ρ_t : [q + 1] → [q + 1]`, `i ↦ i` if `t(i) = 0`, else the last vertex. -/
def rhoFun {q : ℕ} (t : Fin (q + 1) →o Fin 2) (v : Fin (q + 2)) : Fin (q + 2) :=
  if h : v = Fin.last _ then Fin.last _ else if t (v.castPred h) = 1 then Fin.last _ else v

lemma rhoFun_mono {q : ℕ} (t : Fin (q + 1) →o Fin 2) : Monotone (rhoFun t) := by
  intro v w hvw
  unfold rhoFun
  by_cases hw : w = Fin.last _
  · rw [dite_eq_left hw]; exact Fin.le_last _
  · have hv : v ≠ Fin.last _ := fun h => hw (le_antisymm (Fin.le_last _) (h ▸ hvw))
    rw [dite_eq_right hv, dite_eq_right hw]
    have ht := t.monotone (Fin.castPred_le_castPred_iff.2 hvw : v.castPred hv ≤ w.castPred hw)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      rw [h1] at ht
      rcases Fin.exists_fin_two.1 ⟨t (w.castPred hw), rfl⟩ with e | e
      · rw [e] at ht; exact absurd ht (by decide)
      · exact h2 e
    · exact Fin.le_last _
    · exact hvw

/-- `ρ_t` as an ordinal map. -/
def rhoHom {q : ℕ} (t : Fin (q + 1) →o Fin 2) : ⦋q + 1⦌ ⟶ ⦋q + 1⦌ :=
  SimplexCategory.Hom.mk ⟨rhoFun t, rhoFun_mono t⟩

lemma rhoHom_last {q : ℕ} (t : Fin (q + 1) →o Fin 2) : (rhoHom t).toOrderHom (Fin.last _) = Fin.last _ := by
  simp [rhoHom, rhoFun]

lemma rhoHom_castSucc {q : ℕ} (t : Fin (q + 1) →o Fin 2) (i : Fin (q + 1)) :
    (rhoHom t).toOrderHom i.castSucc = if t i = 1 then Fin.last _ else i.castSucc := by
  change rhoFun t i.castSucc = _
  unfold rhoFun
  rw [dite_eq_right (Fin.castSucc_ne_last i), Fin.castPred_castSucc]

lemma fin_rho {q : ℕ} (t : Fin (q + 1) →o Fin 2) : fin q ≫ rhoHom t = fin q := by
  ext j : 3
  rw [Subsingleton.elim (α := Fin 1) j 0]
  exact rhoHom_last t

lemma rho_ext {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (t : Fin (q + 1) →o Fin 2) :
    rhoHom (t.comp θ.toOrderHom) ≫ ext θ = ext θ ≫ rhoHom t := by
  ext v : 3
  by_cases h : v = Fin.last _
  · subst h
    change (ext θ).toOrderHom ((rhoHom _).toOrderHom _) = (rhoHom t).toOrderHom ((ext θ).toOrderHom _)
    rw [rhoHom_last, ext_apply_last, rhoHom_last]
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last h
    change (ext θ).toOrderHom ((rhoHom _).toOrderHom _) = (rhoHom t).toOrderHom ((ext θ).toOrderHom _)
    rw [rhoHom_castSucc, ext_apply_castSucc, rhoHom_castSucc]
    change (ext θ).toOrderHom (if t (θ.toOrderHom j) = 1 then Fin.last _ else j.castSucc) = _
    split_ifs
    · exact ext_apply_last θ
    · exact ext_apply_castSucc θ j

lemma rho_zero (q : ℕ) : rhoHom (OrderHom.const (Fin (q + 1)) (0 : Fin 2)) = 𝟙 _ := by
  ext v : 3
  by_cases h : v = Fin.last _
  · subst h; exact rhoHom_last _
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last h
    rw [rhoHom_castSucc]
    simp

lemma rho_one (q : ℕ) :
    rhoHom (OrderHom.const (Fin (q + 1)) (1 : Fin 2)) = SimplexCategory.const _ ⦋0⦌ 0 ≫ fin q := by
  ext v : 3
  by_cases h : v = Fin.last _
  · subst h; exact rhoHom_last _
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last h
    rw [rhoHom_castSucc]
    simp

/-- The degenerate cone at `y`, a vertex of `C_y`. -/
def vcone : (CY y) _⦋0⦌ := ⟨cst 1 y, by
  change D.map (fin 0).op (D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) = y
  rw [← Functor.map_comp_apply, ← op_comp]
  rw [show fin 0 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from by
    ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply]⟩

lemma vcone_map {U : SimplexCategoryᵒᵖ} : ((CY y).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (vcone y)).1 =
    cst (U.unop.len + 1) y := map_cst _ y

/-- **The contraction `H : C_y × Δ[1] → C_y`**, `H(σ, t) = σ ∘ ρ_t`. -/
def Hc : CY y ⊗ Δ[1] ⟶ CY y where
  app U := ↾fun z => ⟨D.map (rhoHom (stdSimplex.objEquiv z.2).toOrderHom).op z.1.1, by
    rw [← Functor.map_comp_apply, ← op_comp, fin_rho, z.1.2]⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (by
    change D.map (rhoHom ((stdSimplex.objEquiv z.2).toOrderHom.comp θ.unop.toOrderHom)).op
        (D.map (ext θ.unop).op z.1.1) =
      D.map (ext θ.unop).op (D.map (rhoHom (stdSimplex.objEquiv z.2).toOrderHom).op z.1.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, rho_ext])

lemma Hc_zero : ι₀ ≫ Hc y = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_)
  change D.map (rhoHom (OrderHom.const _ (0 : Fin 2))).op σ.1 = σ.1
  rw [rho_zero, op_id, Functor.map_id_apply]

lemma Hc_one : ι₁ ≫ Hc y = SSet.const (vcone y) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_)
  change D.map (rhoHom (OrderHom.const _ (1 : Fin 2))).op σ.1 = ((CY y).map _ (vcone y)).1
  rw [vcone_map, rho_one, op_comp, Functor.map_comp_apply, σ.2]
  rfl

lemma Hc_v {U : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj U) :
    (Hc y).app U ((CY y).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (vcone y), t) =
      (CY y).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (vcone y) := Subtype.ext (by
  change D.map (rhoHom _).op ((CY y).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (vcone y)).1 = _
  rw [vcone_map, cst, ← Functor.map_comp_apply, ← op_comp]
  congr 2)

end RPinch

end StableAdams.SectionedFibrationClassification
