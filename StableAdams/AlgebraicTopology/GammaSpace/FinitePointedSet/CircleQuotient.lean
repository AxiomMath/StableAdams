module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The combinatorial circle is `Δ[1]/∂Δ[1]`

The underlying simplicial set of `ptCircle` is the coequalizer of the two vertices
`Δ[0] ⇉ Δ[1]`: the quotient map `q : Δ[1] → C` sends a monotone map `α : [k] → [1]` to its number
of zeros, collapsing the two constant maps to the basepoint. Both vertices are sent to the
basepoint, and the cofork is a colimit.
-/

open CategoryTheory Opposite Limits Finset Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Circle

/-- The monotone map `[k] → [1]` with `j` zeros (`j = 0` gives the constant map `1`). -/
def uncut {k : ℕ} (j : Fin (k + 1)) : Fin (k + 1) →o Fin 2 :=
  ⟨fun t => if t.val < j.val then 0 else 1, fun a b hab => by
    have hab' : a.val ≤ b.val := hab
    show (if a.val < j.val then (0 : Fin 2) else 1) ≤ (if b.val < j.val then 0 else 1)
    by_cases ha : a.val < j.val <;> by_cases hb : b.val < j.val <;>
      simp only [ha, hb, ite_true, ite_false] <;> first | exact le_rfl | decide | omega⟩

lemma uncut_lt_one_iff {k : ℕ} (j : Fin (k + 1)) (t : Fin (k + 1)) :
    uncut j t < 1 ↔ t.val < j.val := by
  show (if t.val < j.val then (0 : Fin 2) else 1) < 1 ↔ _
  by_cases h : t.val < j.val <;> simp [h]

lemma act_uncut {k : ℕ} (j : Fin (k + 1)) : act (uncut j) 1 = j := by
  have hc : cnt (uncut j) 1 = j.val := by
    unfold cnt
    rw [show (univ.filter fun t => uncut j t < 1) = Iio j by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_Iio]; rw [uncut_lt_one_iff, Fin.lt_def]]
    exact Fin.card_Iio j
  unfold act
  rw [dite_eq_left (by rw [hc]; exact j.isLt)]
  exact Fin.ext hc

lemma act_eq_zero_of_forall {l : ℕ} {β : Fin (l + 1) → Fin 2} (h : ∀ t, β t = 0) :
    act β 1 = 0 := by
  have hc : cnt β 1 = l + 1 := by
    unfold cnt
    rw [filter_true_of_mem fun t _ => by rw [h t]; decide]
    simp
  unfold act
  rw [dite_eq_right (by omega)]

lemma uncut_act {l : ℕ} (β : Fin (l + 1) →o Fin 2) (h : ∃ t, β t ≠ 0) :
    uncut (act β 1) = β := by
  have hlt : cnt β 1 < l + 1 := by
    obtain ⟨t, ht⟩ := h
    by_contra hc
    have := (lt_iff_lt_cnt β.monotone 1 t).2 (by have := cnt_le β 1; omega)
    exact ht (by omega)
  have hact : act β 1 = ⟨cnt β 1, hlt⟩ := dite_eq_left hlt
  apply OrderHom.ext; funext t
  have key := lt_iff_lt_cnt β.monotone 1 t
  show (if t.val < (act β 1).val then (0 : Fin 2) else 1) = β t
  rw [hact]
  by_cases h' : t.val < cnt β 1
  · rw [ite_eq_left h']
    have h2 := key.2 h'
    rw [Fin.lt_def] at h2
    exact (Fin.ext (by simp at h2 ⊢; omega)).symm
  · rw [ite_eq_right h']
    have hn : ¬ β t < 1 := fun hh => h' (key.1 hh)
    revert hn
    generalize β t = x
    fin_cases x <;> simp

lemma act_comp_uncut {k l : ℕ} (θ : Fin (l + 1) →o Fin (k + 1)) (j : Fin (k + 1)) :
    act ((uncut j).comp θ) 1 = act θ j := by
  show act (⇑(uncut j) ∘ ⇑θ) 1 = _
  rw [← act_comp (uncut j).monotone, act_uncut]

end Circle

namespace CircleQuotient

/-- The two vertices `Δ[0] → Δ[1]`. -/
def vertex (i : Fin 2) : Δ[0] ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.map (SimplexCategory.δ i)

/-- A simplex of `Δ[1]` as a monotone map. -/
abbrev toMono {K : SimplexCategoryᵒᵖ} (α : (Δ[1] : SSet.{u}).obj K) :
    Fin (K.unop.len + 1) →o Fin 2 :=
  (SSet.stdSimplex.objEquiv α).toOrderHom

/-- The simplex of `Δ[1]` given by a monotone map. -/
abbrev ofMono {K : SimplexCategoryᵒᵖ} (β : Fin (K.unop.len + 1) →o Fin 2) :
    (Δ[1] : SSet.{u}).obj K :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk β)

lemma ofMono_toMono {K : SimplexCategoryᵒᵖ} (α : (Δ[1] : SSet.{u}).obj K) :
    ofMono (toMono α) = α :=
  SSet.stdSimplex.objEquiv.symm_apply_apply α

lemma toMono_map {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (α : (Δ[1] : SSet.{u}).obj K) :
    toMono ((Δ[1] : SSet.{u}).map θ α) = (toMono α).comp θ.unop.toOrderHom := rfl

/-- The quotient map `q : Δ[1] → C`, sending `α` to its number of zeros. -/
def quot : (Δ[1] : SSet.{u}) ⟶ PtSSet.toSSet.obj ptCircle where
  app K := TypeCat.ofHom fun α => ⟨Circle.act (toMono α) 1⟩
  naturality K L θ := by
    ext α
    change (⟨Circle.act ((toMono α).comp θ.unop.toOrderHom) 1⟩ : ULift _) =
      ⟨Circle.act θ.unop.toOrderHom (Circle.act (toMono α) 1)⟩
    rw [Circle.act_comp (toMono α).monotone]
    rfl

lemma vertex_app_toMono (i : Fin 2) (K : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{u}).obj K)
    (t : Fin (K.unop.len + 1)) :
    toMono ((vertex i).app K x) t = (SimplexCategory.δ i).toOrderHom 0 := by
  change (SimplexCategory.δ i).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom t) = _
  congr 1
  exact Subsingleton.elim _ _

lemma quot_eq_of_const {K : SimplexCategoryᵒᵖ} (α : (Δ[1] : SSet.{u}).obj K)
    (h : ∀ t s, toMono α t = toMono α s) : quot.app K α = (ptCircle.obj K).point := by
  change (⟨Circle.act (toMono α) 1⟩ : ULift _) = ⟨0⟩
  congr 1
  by_cases h0 : toMono α 0 = 0
  · exact Circle.act_eq_zero_of_forall fun t => (h t 0).trans h0
  · have h1 : ∀ t, toMono α t = 1 := fun t => by
      rw [h t 0]; omega
    have : Circle.cnt (toMono α) 1 = 0 := by
      unfold Circle.cnt
      rw [filter_false_of_mem fun t _ => by rw [h1 t]; decide]
      rfl
    unfold Circle.act
    rw [dite_eq_left (by omega)]
    exact Fin.ext this

lemma condition : vertex 0 ≫ quot.{u} = vertex 1 ≫ quot := by
  ext K x
  change quot.app K ((vertex 0).app K x) = quot.app K ((vertex 1).app K x)
  rw [quot_eq_of_const _ fun t s => by rw [vertex_app_toMono, vertex_app_toMono],
    quot_eq_of_const _ fun t s => by rw [vertex_app_toMono, vertex_app_toMono]]

/-- The cofork `Δ[0] ⇉ Δ[1] → C`. -/
def cofork : Cofork (vertex.{u} 0) (vertex 1) := Cofork.ofπ quot condition

variable (s : Cofork (vertex.{u} 0) (vertex 1))

lemma pi_const (K : SimplexCategoryᵒᵖ) (β : Fin (K.unop.len + 1) →o Fin 2)
    (h : ∀ t, β t = 0) :
    s.π.app K (ofMono β) = s.π.app K (ofMono (Circle.uncut 0)) := by
  let x : (Δ[0] : SSet.{u}).obj K := SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun _ => 0, fun _ _ _ => le_rfl⟩)
  have hc := congrArg (fun f => f.app K x) s.condition
  simp only [NatTrans.comp_app] at hc
  change s.π.app K ((vertex 0).app K x) = s.π.app K ((vertex 1).app K x) at hc
  have e1 : (vertex 1).app K x = ofMono β := by
    rw [← ofMono_toMono ((vertex 1).app K x)]
    congr 1
    ext t
    rw [vertex_app_toMono, h t]
    rfl
  have e0 : (vertex 0).app K x = ofMono (Circle.uncut 0) := by
    rw [← ofMono_toMono ((vertex 0).app K x)]
    congr 1
  rw [← e1, ← e0, hc]

/-- The descended map `C → T` for a cofork `π : Δ[1] → T`. -/
def desc : PtSSet.toSSet.obj ptCircle ⟶ s.pt where
  app K := TypeCat.ofHom fun (j : ULift (Fin (K.unop.len + 1))) =>
    s.π.app K (ofMono (Circle.uncut j.down))
  naturality K L θ := by
    refine ConcreteCategory.hom_ext _ _ fun (j : ULift (Fin (K.unop.len + 1))) => ?_
    obtain ⟨j⟩ := j
    change s.π.app L (ofMono (Circle.uncut (Circle.act θ.unop.toOrderHom j))) =
      s.pt.map θ (s.π.app K (ofMono (Circle.uncut j)))
    rw [← NatTrans.naturality_apply]
    by_cases h : ∃ t, (Circle.uncut j).comp θ.unop.toOrderHom t ≠ 0
    · have := Circle.uncut_act ((Circle.uncut j).comp θ.unop.toOrderHom) h
      rw [Circle.act_comp_uncut] at this
      rw [this]
      rfl
    · push Not at h
      have h0 : Circle.act θ.unop.toOrderHom j = 0 := by
        rw [← Circle.act_comp_uncut]
        exact Circle.act_eq_zero_of_forall h
      rw [h0]
      exact (pi_const s L _ h).symm

/-- `C` is the coequalizer of the two vertices of `Δ[1]`. -/
def isColimit : IsColimit (cofork.{u}) :=
  Cofork.IsColimit.mk' _ fun s => ⟨desc s, by
    ext K α
    change s.π.app K (ofMono (Circle.uncut (Circle.act (toMono α) 1))) = s.π.app K α
    by_cases h : ∃ t, toMono α t ≠ 0
    · rw [Circle.uncut_act _ h, ofMono_toMono]
    · push Not at h
      rw [Circle.act_eq_zero_of_forall h, ← pi_const s K _ h, ofMono_toMono], by
    intro m hm
    ext K j
    obtain ⟨j⟩ := j
    have h1 := congrArg (fun f => f.app K (ofMono (Circle.uncut (j : Fin (K.unop.len + 1))))) hm
    simp only [NatTrans.comp_app] at h1
    refine Eq.trans ?_ h1
    change _ = m.app K ⟨Circle.act (Circle.uncut (j : Fin (K.unop.len + 1))) 1⟩
    rw [Circle.act_uncut]
    rfl⟩

/-- Both vertices are sent to the basepoint of `C`. -/
lemma vertex_comp_quot (i : Fin 2) (K : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{u}).obj K) :
    quot.app K ((vertex i).app K x) = (ptCircle.obj K).point :=
  quot_eq_of_const _ fun t s => by rw [vertex_app_toMono, vertex_app_toMono]

end CircleQuotient

end StableAdams.GammaSpaceHomotopyTheory
