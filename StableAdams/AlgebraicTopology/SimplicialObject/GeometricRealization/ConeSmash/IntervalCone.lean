module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.Basic
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The split simplicial interval cone and its realization (singleton case)

For a continuous map `f : U → A` (arbitrary topological spaces, non-discrete topologies, no
surjectivity assumption):

* `Lab s`: the nonconstant labels `a : [s] ↠ [1]` (a finite discrete set);
* `cone f : SimplexCategoryᵒᵖ ⥤ TopCat`, the **split pointed simplicial interval cone**,
  `C(f)_s = * ⊔ A ⊔ (Lab s × U)`, with operators by precomposition of the label, sending
  constant-zero labels to the basepoint and constant-one labels to `A` by `f`;
* `MCone f`, the **based mapping cone** `(* ⊔ A ⊔ (U × I)) / ((u,0) ∼ *, (u,1) ∼ f u)` (ordinary
  quotient);
* **`coneHomeo f : Q (cone f) ≃ₜ MCone f`** (ordinary topologies), forward map
  `(a, u, t) ↦ (u, ∑_{a(r)=1} t_r)`, inverse `(u, τ) ↦ (id, u, (1-τ, τ))`; and its kification
  `coneHomeoK`.
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-- `[1]`. -/
abbrev one : SimplexCategory := SimplexCategory.mk 1

/-- Nonconstant interval labels `a : [s] ↠ [1]`. -/
def Lab (s : SimplexCategory) : Type := {a : s ⟶ one // Function.Surjective a}

instance (s : SimplexCategory) : TopologicalSpace (Lab s) := ⊥
instance (s : SimplexCategory) : DiscreteTopology (Lab s) := ⟨rfl⟩

/-- A non-surjective map into `[1]` is constant. -/
theorem const_of_not_surjective {s : SimplexCategory} (b : s ⟶ one)
    (h : ¬ Function.Surjective b) (i : Fin (s.len + 1)) : b i = b 0 := by
  by_contra hne
  apply h
  intro y
  have h2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z => by fin_cases z <;> simp
  have hb : ∀ j, b j = 0 ∨ b j = 1 := fun j => h2 (b j)
  rcases h2 y with rfl | rfl <;>
  · rcases hb i with hi | hi <;> rcases hb 0 with h0 | h0
    all_goals first
      | exact ⟨i, hi⟩ | exact ⟨0, h0⟩ | exact absurd (hi.trans h0.symm) hne

section ConeDef

variable {U A : Type u} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))

/-- Points of `C(f)_s = * ⊔ A ⊔ (Lab s × U)`. -/
abbrev ConePt (s : SimplexCategory) : Type u := Unit ⊕ A ⊕ (Lab s × U)

/-- The operator of `θ : [s'] → [s]`. -/
def coneMapFun {s s' : SimplexCategory} (θ : s' ⟶ s) :
    ConePt (U := U) (A := A) s → ConePt (U := U) (A := A) s'
  | .inl _ => .inl ()
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr (a, x)) =>
      if h : Function.Surjective (θ ≫ a.1) then .inr (.inr (⟨θ ≫ a.1, h⟩, x))
      else if (θ ≫ a.1) 0 = 1 then .inr (.inl (f x)) else .inl ()

theorem continuous_coneMapFun {s s' : SimplexCategory} (θ : s' ⟶ s) :
    Continuous (coneMapFun f θ) := by
  refine continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨?_, ?_⟩⟩
  · exact continuous_inr.comp continuous_inl
  · refine continuous_prod_of_discrete_left.2 fun a => ?_
    change Continuous fun x => coneMapFun f θ (.inr (.inr (a, x)))
    simp only [coneMapFun]
    split_ifs
    · exact continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    · exact continuous_inr.comp (continuous_inl.comp f.continuous)
    · exact continuous_const

theorem coneMapFun_id (s : SimplexCategory) : coneMapFun f (𝟙 s) = id := by
  funext p
  rcases p with _ | a | ⟨a, x⟩
  · rfl
  · rfl
  · simp only [coneMapFun, Category.id_comp, dite_eq_left a.2]
    rfl

theorem coneMapFun_comp {s s' s'' : SimplexCategory} (θ : s' ⟶ s) (θ' : s'' ⟶ s') :
    coneMapFun f (θ' ≫ θ) = coneMapFun f θ' ∘ coneMapFun f θ := by
  funext p
  rcases p with _ | a | ⟨a, x⟩
  · rfl
  · rfl
  · simp only [Function.comp_apply, coneMapFun]
    by_cases h : Function.Surjective (θ ≫ a.1)
    · rw [dite_eq_left h]
      simp only [coneMapFun, Category.assoc]
    · rw [dite_eq_right h]
      have hc := const_of_not_surjective (θ ≫ a.1) h
      have hns : ¬ Function.Surjective (θ' ≫ θ ≫ a.1) := fun hs => h fun y => by
        obtain ⟨i, hi⟩ := hs y
        exact ⟨θ' i, hi⟩
      rw [Category.assoc, dite_eq_right hns]
      have h0 : (θ' ≫ θ ≫ a.1) 0 = (θ ≫ a.1) 0 := hc _
      rw [h0]
      split_ifs <;> rfl

/-- **The split pointed simplicial interval cone `C(f)`.** -/
def cone : SimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj s := TopCat.of (ConePt (U := U) (A := A) s.unop)
  map θ := TopCat.ofHom ⟨coneMapFun f θ.unop, continuous_coneMapFun f θ.unop⟩
  map_id s := by
    ext p
    exact congrFun (coneMapFun_id f s.unop) p
  map_comp θ θ' := by
    ext p
    exact congrFun (coneMapFun_comp f θ.unop θ'.unop) p

theorem cone_map_apply {s s' : SimplexCategory} (θ : s' ⟶ s) (p : ConePt (U := U) (A := A) s) :
    (cone f).map θ.op p = coneMapFun f θ p := rfl

end ConeDef

/-! ### The mapping cone -/

section MCone

variable {U A : Type u} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))

/-- The endpoint relations `(u,0) ∼ *`, `(u,1) ∼ f u`. -/
inductive MRel : Unit ⊕ A ⊕ (U × I) → Unit ⊕ A ⊕ (U × I) → Prop
  | zero (x : U) : MRel (.inr (.inr (x, 0))) (.inl ())
  | one (x : U) : MRel (.inr (.inr (x, 1))) (.inr (.inl (f x)))

/-- **The based mapping cone `M(f)`** (ordinary quotient). -/
def MCone : Type u := Quot (MRel f)

instance : TopologicalSpace (MCone f) := inferInstanceAs (TopologicalSpace (Quot (MRel f)))

variable {f}

/-- The quotient map. -/
def mcMk : C(Unit ⊕ A ⊕ (U × I), MCone f) := ⟨Quot.mk _, continuous_quot_mk⟩

/-- The cone tip. -/
def mcBase : MCone f := mcMk (.inl ())

/-- Points of `A`. -/
def mcA (a : A) : MCone f := mcMk (.inr (.inl a))

/-- Points `(u, τ)`. -/
def mcU (x : U) (τ : I) : MCone f := mcMk (.inr (.inr (x, τ)))

theorem mcU_zero (x : U) : (mcU x 0 : MCone f) = mcBase := Quot.sound (MRel.zero x)

theorem mcU_one (x : U) : (mcU x 1 : MCone f) = mcA (f x) := Quot.sound (MRel.one x)

theorem isQuotientMap_mcMk : IsQuotientMap (mcMk (f := f)) := isQuotientMap_quot_mk

end MCone

/-! ### Simplex coordinates -/

theorem Δ_ext {n : SimplexCategory} {s t : Δ.{u} n} (h : ∀ i, coord s i = coord t i) : s = t := by
  apply (SimplexCategory.toTopSet n).injective
  apply Subtype.ext
  funext i
  exact h i

theorem coord_nonneg {n : SimplexCategory} (t : Δ.{u} n) (i : Fin (n.len + 1)) : 0 ≤ coord t i :=
  (SimplexCategory.toTopSet n t).2.1 i

theorem sum_coord {n : SimplexCategory} (t : Δ.{u} n) : ∑ i, coord t i = 1 :=
  (SimplexCategory.toTopSet n t).2.2

/-- The sum of the coordinates over a set of vertices, as a point of `I`. -/
def massI {n : SimplexCategory} (t : Δ.{u} n) (S : Finset (Fin (n.len + 1))) : I :=
  ⟨∑ i ∈ S, coord t i, Finset.sum_nonneg fun i _ => coord_nonneg t i, by
    calc ∑ i ∈ S, coord t i ≤ ∑ i, coord t i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => coord_nonneg t i
      _ = 1 := sum_coord t⟩

theorem continuous_massI {n : SimplexCategory} (S : Finset (Fin (n.len + 1))) :
    Continuous fun t : Δ.{u} n => massI t S :=
  Continuous.subtype_mk (continuous_finsetSum _ fun i _ => continuous_coord i) _

/-- The point `(1 - τ, τ)` of `Δ¹`. -/
def seg (τ : I) : Δ.{u} one :=
  (SimplexCategory.toTopSet one).symm ⟨![1 - (τ : ℝ), τ], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simp [τ.2.2]
      · simp [τ.2.1]
    · simp [Fin.sum_univ_two]⟩

@[simp] theorem coord_seg_zero (τ : I) : coord (seg.{u} τ) 0 = 1 - τ := rfl

@[simp] theorem coord_seg_one (τ : I) : coord (seg.{u} τ) 1 = τ := rfl

theorem coord_seg (τ : I) : coord (seg.{u} τ) 0 = 1 - τ ∧ coord (seg.{u} τ) 1 = τ := ⟨rfl, rfl⟩

theorem continuous_seg : Continuous (seg.{u}) := by
  refine (SimplexCategory.toTopSet one).symm.continuous.comp (Continuous.subtype_mk ?_ _)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_subtype_val

/-- The unique point of `Δ⁰`. -/
def pt0 : Δ.{u} (SimplexCategory.mk 0) := Classical.arbitrary _

/-! ### The singleton comparison -/

section Singleton

variable {U A : Type u} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))

/-- The interval coordinate of a labelled simplex point: `∑_{a(r)=1} t_r`. -/
def tau {s : SimplexCategory} (a : s ⟶ one) (t : Δ.{u} s) : I :=
  massI t (Finset.univ.filter fun i => a i = 1)

theorem tau_simplexMap {m n : SimplexCategory} (θ : m ⟶ n) (a : n ⟶ one) (t : Δ.{u} m) :
    tau a (simplexMap θ t) = tau (θ ≫ a) t := by
  apply Subtype.ext
  simp only [tau, massI, coord_simplexMap]
  change (∑ x ∈ Finset.univ.filter (fun x => a x = 1), ∑ i with θ i = x, coord t i) =
    ∑ i ∈ Finset.univ.filter (fun i => a (θ i) = 1), coord t i
  rw [← Finset.sum_fiberwise_of_maps_to (g := θ) (t := Finset.univ.filter (fun x => a x = 1))
    (fun i hi => by simpa using hi)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : a x = 1 := by simpa using hx
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨by rw [h]; exact hx', h⟩
  · exact fun h => h.2

theorem tau_const_one {s : SimplexCategory} (b : s ⟶ one) (h : ∀ i, b i = 1) (t : Δ.{u} s) :
    tau b t = 1 := by
  apply Subtype.ext
  simp only [tau, massI]
  rw [Finset.filter_true_of_mem fun i _ => h i]
  exact sum_coord t

theorem tau_const_zero {s : SimplexCategory} (b : s ⟶ one) (h : ∀ i, b i = 0) (t : Δ.{u} s) :
    tau b t = 0 := by
  apply Subtype.ext
  simp only [tau, massI]
  rw [Finset.filter_false_of_mem fun i _ => by rw [h i]; decide]
  simp

/-- The forward map on a generator. -/
def fwdFun (s : SimplexCategory) : ConePt (U := U) (A := A) s × Δ.{u} s → MCone f
  | (.inl _, _) => mcBase
  | (.inr (.inl a), _) => mcA a
  | (.inr (.inr (a, x)), t) => mcU x (tau a.1 t)

theorem continuous_fwdFun (s : SimplexCategory) : Continuous (fwdFun f s) := by
  let e := (Homeomorph.sumProdDistrib (X := Unit) (Y := A ⊕ (Lab s × U)) (Z := Δ.{u} s)).trans
    (Homeomorph.sumCongr (Homeomorph.refl _) Homeomorph.sumProdDistrib)
  let g : Unit × Δ.{u} s ⊕ (A × Δ.{u} s ⊕ (Lab s × U) × Δ.{u} s) → MCone f :=
    Sum.elim (fun _ => mcBase) (Sum.elim (fun p => mcA p.1) fun p => mcU p.1.2 (tau p.1.1.1 p.2))
  have hfg : fwdFun f s = g ∘ e := by
    funext ⟨p, t⟩
    rcases p with _ | a | ⟨a, x⟩ <;> rfl
  rw [hfg]
  refine Continuous.comp ?_ e.continuous
  refine continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨?_, ?_⟩⟩
  · exact (continuous_quot_mk.comp (continuous_inr.comp continuous_inl)).comp continuous_fst
  · let e' := Homeomorph.prodAssoc (Lab s) U (Δ.{u} s)
    have : (fun p : (Lab s × U) × Δ.{u} s => (mcU p.1.2 (tau p.1.1.1 p.2) : MCone f)) =
        (fun q : Lab s × (U × Δ.{u} s) => (mcU q.2.1 (tau q.1.1 q.2.2) : MCone f)) ∘ e' := rfl
    show Continuous (fun p : (Lab s × U) × Δ.{u} s => (mcU p.1.2 (tau p.1.1.1 p.2) : MCone f))
    rw [this]
    refine Continuous.comp ?_ e'.continuous
    refine continuous_prod_of_discrete_left.2 fun a => ?_
    exact continuous_quot_mk.comp (continuous_inr.comp (continuous_inr.comp
      (continuous_fst.prodMk (show Continuous fun x : U × Δ.{u} s => tau a.1 x.2 from
        (continuous_massI _).comp continuous_snd))))

theorem fin2_cases (z : Fin 2) : z = 0 ∨ z = 1 := by fin_cases z <;> simp

theorem fwdFun_compat {m n : SimplexCategory} (α : m ⟶ n) (z : ConePt (U := U) (A := A) n)
    (t : Δ.{u} m) : fwdFun f m (coneMapFun f α z, t) = fwdFun f n (z, simplexMap α t) := by
  rcases z with _ | a | ⟨a, x⟩
  · rfl
  · rfl
  · change fwdFun f m (coneMapFun f α (.inr (.inr (a, x))), t) = mcU x (tau a.1 (simplexMap α t))
    rw [tau_simplexMap]
    simp only [coneMapFun]
    by_cases h : Function.Surjective (α ≫ a.1)
    · rw [dite_eq_left h]; rfl
    · rw [dite_eq_right h]
      have hc := const_of_not_surjective (α ≫ a.1) h
      by_cases h1 : (α ≫ a.1) 0 = 1
      · rw [ite_eq_left h1, tau_const_one _ (fun i => (hc i).trans h1), mcU_one]; rfl
      · rw [ite_eq_right h1]
        have h0 : (α ≫ a.1) 0 = 0 := (fin2_cases _).resolve_right h1
        rw [tau_const_zero _ (fun i => (hc i).trans h0), mcU_zero]; rfl

/-- The forward comparison `Q(C f) → M(f)`. -/
def coneFwd : C(Q (cone f), MCone f) :=
  lift (Z := cone f) (fun n => ⟨fwdFun f n, continuous_fwdFun f n⟩) fun α z t =>
    fwdFun_compat f α z t

/-- The identity label `[1] → [1]`. -/
def idLab : Lab one := ⟨𝟙 one, fun y => ⟨y, rfl⟩⟩

/-- The backward map on representatives. -/
def bwdFun : Unit ⊕ A ⊕ (U × I) → Q (cone f)
  | .inl _ => mk (Z := cone f) (SimplexCategory.mk 0) (.inl ()) pt0
  | .inr (.inl a) => mk (Z := cone f) (SimplexCategory.mk 0) (.inr (.inl a)) pt0
  | .inr (.inr (x, τ)) => mk (Z := cone f) one (.inr (.inr (idLab, x))) (seg τ)

theorem continuous_bwdFun : Continuous (bwdFun f) := by
  refine continuous_sum_dom.2 ⟨continuous_of_discreteTopology, continuous_sum_dom.2 ⟨?_, ?_⟩⟩
  · exact (continuous_mk (Z := cone f) (SimplexCategory.mk 0)).comp
      ((continuous_inr.comp continuous_inl).prodMk continuous_const)
  exact (continuous_mk (Z := cone f) one).comp
    ((continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk continuous_fst))).prodMk
      (continuous_seg.comp continuous_snd))

theorem coord_pt0 : coord pt0.{u} 0 = 1 := by
  have := sum_coord pt0.{u}
  simpa using this

theorem simplexMap_vertex (i : Fin 2) :
    simplexMap (SimplexCategory.const (SimplexCategory.mk 0) one i) pt0.{u} =
      seg (if i = 0 then 0 else 1) := by
  apply Δ_ext
  intro j
  rw [coord_simplexMap, Finset.sum_filter, Fin.sum_univ_one, coord_pt0]
  change (if i = j then (1 : ℝ) else 0) = _
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp

theorem bwdFun_compat : ∀ p q : Unit ⊕ A ⊕ (U × I), MRel f p q → bwdFun f p = bwdFun f q := by
  intro p q h
  cases h with
  | zero x =>
    change mk (Z := cone f) one (.inr (.inr (idLab, x))) (seg 0) =
      mk (Z := cone f) (SimplexCategory.mk 0) (.inl ()) pt0
    have := mk_rel (Z := cone f) (SimplexCategory.const (SimplexCategory.mk 0) one 0)
      (.inr (.inr (idLab, x))) pt0
    rw [simplexMap_vertex, ite_eq_left rfl] at this
    rw [← this]
    congr 1
  | one x =>
    change mk (Z := cone f) one (.inr (.inr (idLab, x))) (seg 1) =
      mk (Z := cone f) (SimplexCategory.mk 0) (.inr (.inl (f x))) pt0
    have := mk_rel (Z := cone f) (SimplexCategory.const (SimplexCategory.mk 0) one 1)
      (.inr (.inr (idLab, x))) pt0
    rw [simplexMap_vertex, ite_eq_right (by decide)] at this
    rw [← this]
    congr 1

/-- The backward comparison `M(f) → Q(C f)`. -/
def coneBwd : C(MCone f, Q (cone f)) where
  toFun := Quot.lift (bwdFun f) (bwdFun_compat f)
  continuous_toFun := continuous_quot_lift _ (continuous_bwdFun f)

theorem tau_idLab_seg (τ : I) : tau (𝟙 one) (seg.{u} τ) = τ := by
  apply Subtype.ext
  simp only [tau, massI]
  rw [show (Finset.univ.filter fun i : Fin 2 => (𝟙 one : one ⟶ one) i = 1) = {1} by
    ext i; rcases fin2_cases i with rfl | rfl <;> simp <;> decide]
  simp

theorem simplexMap_lab {n : SimplexCategory} (a : n ⟶ one) (t : Δ.{u} n) :
    simplexMap a t = seg.{u} (tau a t) := by
  apply Δ_ext
  intro j
  rw [coord_simplexMap]
  rcases fin2_cases j with rfl | rfl
  · rw [(coord_seg _).1]
    simp only [tau, massI]
    have h := sum_coord t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a i = 1)] at h
    have : (Finset.univ.filter fun i => ¬ a i = 1) = Finset.univ.filter fun i => a i = 0 := by
      ext i; rcases fin2_cases (a i) with h' | h' <;> simp [h']
    rw [this] at h
    linarith
  · rw [(coord_seg _).2]; rfl

theorem coneBwd_coneFwd (x : Q (cone f)) : coneBwd f (coneFwd f x) = x := by
  obtain ⟨n, z, t, rfl⟩ := mk_surjective x
  rcases z with _ | a | ⟨a, x⟩
  · change mk (Z := cone f) (SimplexCategory.mk 0) (Sum.inl ()) pt0 = mk (Z := cone f) n (Sum.inl ()) t
    have := mk_rel (Z := cone f) (SimplexCategory.const n (SimplexCategory.mk 0) 0) (Sum.inl ()) t
    rw [show simplexMap (SimplexCategory.const n (SimplexCategory.mk 0) 0) t = pt0 from
      Subsingleton.elim _ _] at this
    exact this.symm
  · change mk (Z := cone f) (SimplexCategory.mk 0) (Sum.inr (Sum.inl a)) pt0 =
      mk (Z := cone f) n (Sum.inr (Sum.inl a)) t
    have := mk_rel (Z := cone f) (SimplexCategory.const n (SimplexCategory.mk 0) 0)
      (Sum.inr (Sum.inl a)) t
    rw [show simplexMap (SimplexCategory.const n (SimplexCategory.mk 0) 0) t = pt0 from
      Subsingleton.elim _ _] at this
    exact this.symm
  · change mk (Z := cone f) one (Sum.inr (Sum.inr (idLab, x))) (seg (tau a.1 t)) =
      mk (Z := cone f) n (Sum.inr (Sum.inr (a, x))) t
    have := mk_rel (Z := cone f) a.1 (Sum.inr (Sum.inr (idLab, x))) t
    rw [simplexMap_lab] at this
    rw [← this]
    congr 1
    change coneMapFun f a.1 (Sum.inr (Sum.inr (idLab, x))) = _
    simp only [coneMapFun]
    rw [dite_eq_left (by simpa [idLab] using a.2)]
    congr 3
    exact Subtype.ext (Category.comp_id _)

theorem coneFwd_coneBwd (p : MCone f) : coneFwd f (coneBwd f p) = p := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep p
  rcases p with _ | a | ⟨x, τ⟩
  · rfl
  · rfl
  · change (mcU x (tau (𝟙 one) (seg τ)) : MCone f) = mcU x τ
    rw [tau_idLab_seg]

/-- **The singleton comparison `Q(C f) ≃ₜ M(f)`** (ordinary topologies). -/
def coneHomeo : Q (cone f) ≃ₜ MCone f where
  toFun := coneFwd f
  invFun := coneBwd f
  left_inv := coneBwd_coneFwd f
  right_inv := coneFwd_coneBwd f
  continuous_toFun := (coneFwd f).continuous
  continuous_invFun := (coneBwd f).continuous

/-- **The `k`-realization of the singleton cone**: `Q_k(C f) ≃ₜ k M(f)`. -/
def coneHomeoK : Qk (cone f) ≃ₜ kify.{u} (MCone f) := kifyHomeomorph (coneHomeo f)

theorem coneHomeo_mk_lab {n : SimplexCategory} (a : Lab n) (x : U) (t : Δ.{u} n) :
    coneHomeo f (mk (Z := cone f) n (.inr (.inr (a, x))) t) = mcU x (tau a.1 t) := rfl


end Singleton

end StableAdams.SimplicialSpaceRealization
