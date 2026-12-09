module

public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.MultiCrossEffect
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.CrossTermSplitting
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.CrossTerm
public import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
public import StableAdams.AlgebraicTopology.Completion.StableRange.CrossTermAcyclic
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The joint kernel of coordinate restrictions on `R[U (∏ᵢ Nᵢ)]`

Let `E = ∏ᵢ Nᵢ` be a finite product of simplicial modules and `D : J → Finset ι` a family of sets
of coordinates. The **joint kernel** `Qc N D ⊆ R[U E]` is the simplicial submodule of chains `w`
with

`aug w = 0`, `Σ wₓ x = 0`, and `(keep only D j)_* w = 0` for every `j`.

(In the dual Dold–Kan coordinates of the affine resolution, the next matching fibre is a retract
of such a joint kernel: `ξN_ρN`.)

* `eQ S : Qc ⟶ Qc`: the restriction of the cross-effect idempotent `eS S`, and
  `sum_eQ : Σ_S eQ S = 𝟙` (`GrowthGen.sum_eS`);
* `eQ S = 0` when `S ⊆ D j` for some `j`, or `S = ∅`;
* for `S = {i}` with `i ∉ D j` for all `j`, `eQ S` factors through `kerS (Nᵢ)`;
* for `|S| ≥ 2` with `S ⊄ D j` for all `j`, `eQ S` factors through the cross effect `εC _ S`
  on `R[U E]`;
* **`Qc_vanishing`**: hence `H_k(Qc) = 0` as soon as the surviving singletons have
  `H_k(kerS Nᵢ) = 0` and the surviving `|S| ≥ 2` have `εC` zero on `H_k`;
* **`Qc_vanishing_of_bounds`**: with the multi-factor estimate `homologyMap_εC_eq_zero`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology MonoidalCategory Finsupp
  CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology SSet
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two
 StableAdams.ArithmeticFractureSquare.BKCompleteness.Growth

variable {R : Type u} [CommRing R] {ι : Type} [DecidableEq ι]
  (N : ι → SimplicialObject (ModuleCat.{u} R))

/-! ### The endomorphisms of `R[U E]` -/

/-- `R[U(zeroOn V)]` on `R[U E]`. -/
abbrev χF (V : Finset ι) : F R (UE N) ⟶ F R (UE N) := Fmap R (Umap (zeroOn N V))

lemma χF_app {n : SimplexCategoryᵒᵖ} (V : Finset ι) (w : (UE N).obj n →₀ R) :
    ((χF N V).app n).hom w = mapDomain ((Umap (zeroOn N V)).app n) w := rfl

lemma χF_empty : χF (R := R) N ∅ = 𝟙 _ := by
  rw [χF, zeroOn_empty, Umap, Functor.whiskerRight_id', Fmap, Functor.whiskerRight_id']

lemma χF_union (V W : Finset ι) : χF (R := R) N (V ∪ W) = χF N V ≫ χF N W := by
  rw [χF, χF, χF, zeroOn_union, Umap, Functor.whiskerRight_comp, Fmap,
    Functor.whiskerRight_comp]

/-- `w ↦ Σ wₓ x`, as a map of simplicial modules `R[U E] ⟶ E`. -/
def evS : F R (UE N) ⟶ piS N where
  app n := ModuleCat.ofHom
    { toFun := fun w => evalSum (w : (piS N).obj n →₀ R)
      map_add' := fun v w => evalSum_add v w
      map_smul' := fun c w => evalSum_smul c w }
  naturality m n θ := by
    ext w : 2
    exact evalSum_mapDomain ((piS N).map θ).hom w

lemma evS_app {n : SimplexCategoryᵒᵖ} (w : (UE N).obj n →₀ R) :
    ((evS N).app n).hom w = evalSum (w : (piS N).obj n →₀ R) := rfl

lemma χF_evS (V : Finset ι) : χF N V ≫ evS N = evS N ≫ zeroOn N V := by
  ext n w : 3
  exact evalSum_mapDomain ((zeroOn N V).app n).hom w

/-- The augmentation in degree `n`. -/
def augM (n : SimplexCategoryᵒᵖ) : (F R (UE N)).obj n ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom
    { toFun := fun w => aug R (w : (UE N).obj n →₀ R)
      map_add' := fun v w => aug_add R v w
      map_smul' := fun c w => by simp [aug_smul] }

lemma augM_apply {n : SimplexCategoryᵒᵖ} (w : (UE N).obj n →₀ R) :
    (augM N n).hom w = aug R w := rfl

lemma χF_augM (n : SimplexCategoryᵒᵖ) (V : Finset ι) :
    (χF N V).app n ≫ augM N n = augM N n ≫ 𝟙 _ := by
  ext w
  exact aug_mapDomain R _ w

lemma εS_const_eq_zero {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (X : 𝒞) {S : Finset ι}
    (hS : S.Nonempty) : εS (fun _ : Finset ι => 𝟙 X) S = 0 := by
  rw [εS, ← Finset.sum_smul, Finset.sum_powerset_neg_one_pow_card_of_nonempty hS, zero_smul]

lemma εS_app (S : Finset ι) (n : SimplexCategoryᵒᵖ) :
    (εS (χF (R := R) N) S).app n = εS (fun V => (χF N V).app n) S := by
  simp only [εS, NatTrans.app_sum, NatTrans.app_zsmul]

lemma aug_εS {S : Finset ι} (hS : S.Nonempty) {n : SimplexCategoryᵒᵖ}
    (w : (UE N).obj n →₀ R) : aug R (((εS (χF (R := R) N) S).app n).hom w) = 0 := by
  have e := εS_naturality (fun V => (χF N V).app n) (fun _ => 𝟙 (ModuleCat.of R R))
    (augM N n) (χF_augM N n) S
  rw [εS_const_eq_zero _ hS, comp_zero] at e
  have := congrArg (fun φ => φ.hom w) e
  rw [← εS_app] at this
  exact this

/-- In the linear context two distinct coordinate projections are orthogonal. -/
lemma one_sub_zeroOn_mul {a c : ι} (hac : a ≠ c) :
    (𝟙 (piS N) - zeroOn N {c}) ≫ (𝟙 (piS N) - zeroOn N {a}) = 0 := by
  ext n x : 3
  funext i
  change (x i - (if i ∈ ({c} : Finset ι) then 0 else x i)) -
      (if i ∈ ({a} : Finset ι) then 0 else (x i - (if i ∈ ({c} : Finset ι) then 0 else x i))) = 0
  by_cases hi : i = a
  · subst hi; simp [hac]
  · by_cases hc : i = c
    · subst hc; simp [hi]
    · simp [hi, hc]

lemma εS_zeroOn_eq_zero {S : Finset ι} (hS : 2 ≤ S.card) : εS (zeroOn N) S = 0 := by
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  set T := (S.erase a).erase c
  have hcT : c ∉ T := Finset.notMem_erase c _
  have haT : a ∉ insert c T := by
    simp only [T, Finset.mem_insert, Finset.mem_erase]
    rintro (h | h)
    · exact hac h
    · exact h.2.1 rfl
  have hS' : S = insert a (insert c T) := by
    simp only [T]
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨fun h => hac h.symm, hc⟩), Finset.insert_erase ha]
  have hu := zeroOn_union N
  rw [hS', εS_insert hu haT, εS_insert hu hcT]
  have e : (εS (zeroOn N) T - εS (zeroOn N) T ≫ zeroOn N {c}) -
      (εS (zeroOn N) T - εS (zeroOn N) T ≫ zeroOn N {c}) ≫ zeroOn N {a} =
      εS (zeroOn N) T ≫ ((𝟙 _ - zeroOn N {c}) ≫ (𝟙 _ - zeroOn N {a})) := by
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
      Category.assoc]
  rw [e, one_sub_zeroOn_mul N hac, comp_zero]

/-! ### The joint kernel -/

section Joint

variable [Fintype ι] {J : Type} (D : J → Finset ι)

/-- The degreewise conditions of the joint kernel. -/
def QcS (n : SimplexCategoryᵒᵖ) : Submodule R ((F R (UE N)).obj n) where
  carrier := {w | (augM N n).hom w = 0 ∧ ((evS N).app n).hom w = 0 ∧
    ∀ j, ((χF N (D j)ᶜ).app n).hom w = 0}
  add_mem' {v w} hv hw := ⟨by rw [map_add, hv.1, hw.1, add_zero],
    by rw [map_add, hv.2.1, hw.2.1, add_zero], fun j => by rw [map_add, hv.2.2 j, hw.2.2 j,
      add_zero]⟩
  zero_mem' := ⟨map_zero _, map_zero _, fun _ => map_zero _⟩
  smul_mem' c w hw := ⟨by rw [map_smul, hw.1, smul_zero], by rw [map_smul, hw.2.1, smul_zero],
    fun j => by rw [map_smul, hw.2.2 j, smul_zero]⟩

lemma augM_nat {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (w : (F R (UE N)).obj m) :
    (augM N n).hom (((F R (UE N)).map θ).hom w) = (augM N m).hom w :=
  aug_mapDomain R _ _

lemma QcS_stable {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (w : (F R (UE N)).obj m)
    (hw : w ∈ QcS N D m) : ((F R (UE N)).map θ).hom w ∈ QcS N D n := by
  refine ⟨by rw [augM_nat]; exact hw.1, ?_, fun j => ?_⟩
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, (evS N).naturality, ModuleCat.hom_comp,
      LinearMap.comp_apply, hw.2.1, map_zero]
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, (χF N (D j)ᶜ).naturality, ModuleCat.hom_comp,
      LinearMap.comp_apply, hw.2.2 j, map_zero]

/-- **The joint kernel** `Qc N D ⊆ R[U E]`. -/
def Qc : SimplicialObject (ModuleCat.{u} R) := subObj (F R (UE N)) (QcS N D) (QcS_stable N D)

/-- Its inclusion. -/
abbrev Qcι : Qc N D ⟶ F R (UE N) := subι _ _ (QcS_stable N D)

instance : Mono (Qcι N D) := by
  have : ∀ n, Mono ((Qcι N D).app n) := fun n =>
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  exact NatTrans.mono_of_mono_app _

/-! #### Preservation -/

/-- An endomorphism of `R[U E]` preserving the joint kernel. -/
def Pres (φ : F R (UE N) ⟶ F R (UE N)) : Prop :=
  ∀ n (w : (F R (UE N)).obj n), w ∈ QcS N D n → (φ.app n).hom w ∈ QcS N D n

variable {N D}

lemma Pres.add {φ ψ : F R (UE N) ⟶ F R (UE N)} (hφ : Pres N D φ) (hψ : Pres N D ψ) :
    Pres N D (φ + ψ) := fun n w hw => by
  rw [NatTrans.app_add, ModuleCat.hom_add, LinearMap.add_apply]
  exact (QcS N D n).add_mem (hφ n w hw) (hψ n w hw)

lemma Pres.zsmul {φ : F R (UE N) ⟶ F R (UE N)} (hφ : Pres N D φ) (c : ℤ) :
    Pres N D (c • φ) := fun n w hw => by
  rw [NatTrans.app_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  exact (QcS N D n).toAddSubgroup.zsmul_mem (hφ n w hw) c

lemma Pres.comp {φ ψ : F R (UE N) ⟶ F R (UE N)} (hφ : Pres N D φ) (hψ : Pres N D ψ) :
    Pres N D (φ ≫ ψ) := fun n w hw => by
  rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact hψ n _ (hφ n w hw)

lemma Pres.sum {α : Type*} (s : Finset α) {φ : α → (F R (UE N) ⟶ F R (UE N))}
    (h : ∀ a ∈ s, Pres N D (φ a)) : Pres N D (∑ a ∈ s, φ a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n w _
    rw [Finset.sum_empty, NatTrans.app_zero]
    exact (QcS N D n).zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma pres_χF (V : Finset ι) : Pres N D (χF N V) := fun n w hw => by
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, χF_augM, Category.comp_id]
    exact hw.1
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← NatTrans.comp_app, χF_evS,
      NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, hw.2.1, map_zero]
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← NatTrans.comp_app,
      χ_comm (χF_union N) V, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
      hw.2.2 j, map_zero]

lemma pres_εS (S : Finset ι) : Pres N D (εS (χF N) S) :=
  Pres.sum _ fun V _ => (pres_χF V).zsmul _

lemma pres_eS (S : Finset ι) : Pres N D (eS (χF N) S) := (pres_εS S).comp (pres_χF _)

variable (N D)

/-- The cross-effect idempotent, restricted to the joint kernel. -/
def eQ (S : Finset ι) : Qc N D ⟶ Qc N D :=
  subLift (F R (UE N)) (QcS N D) (QcS_stable N D) (Qcι N D ≫ eS (χF N) S)
    fun n x => pres_eS S n x.1 x.2

lemma eQ_ι (S : Finset ι) : eQ N D S ≫ Qcι N D = Qcι N D ≫ eS (χF N) S := rfl

/-- **The decomposition of the identity of the joint kernel.** -/
theorem sum_eQ : ∑ S ∈ (Finset.univ : Finset ι).powerset, eQ N D S = 𝟙 _ := by
  rw [← cancel_mono (Qcι N D), Preadditive.sum_comp]
  simp only [eQ_ι, ← Preadditive.comp_sum]
  rw [sum_eS (χF_empty N) (χF_union N), Category.comp_id, Category.id_comp]

lemma Qcι_χF_compl (j : J) : Qcι N D ≫ χF N (D j)ᶜ = 0 := by
  ext n x : 3
  exact x.2.2.2 j

lemma mapDomain_zero_fun {X : Type u} {M : Type u} [Zero M] (w : X →₀ R) :
    mapDomain (fun _ : X => (0 : M)) w = single 0 (aug R w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp [aug]
  | add v w hv hw => rw [mapDomain_add, hv, hw, aug_add, single_add]
  | single x c => rw [mapDomain_single, aug_single]

lemma χF_univ_app {n : SimplexCategoryᵒᵖ} (w : (F R (UE N)).obj n) :
    ((χF N Finset.univ).app n).hom w = single 0 ((augM N n).hom w) := by
  have hf : ⇑((Umap (zeroOn N Finset.univ)).app n) = fun _ => (0 : (piS N).obj n) := by
    funext y; funext i
    exact ite_eq_left_iff.2 fun h => absurd (Finset.mem_univ i) h
  change mapDomain ((Umap (zeroOn N Finset.univ)).app n) (w : (UE N).obj n →₀ R) = _
  rw [hf]
  exact mapDomain_zero_fun _

lemma Qcι_χF_univ : Qcι N D ≫ χF N Finset.univ = 0 := by
  ext n x : 3
  rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, χF_univ_app]
  change single 0 ((augM N n).hom x.1) = 0
  rw [x.2.1, single_zero]

lemma eQ_eq_zero_of_subset {S : Finset ι} {j : J} (h : S ⊆ D j) : eQ N D S = 0 := by
  rw [← cancel_mono (Qcι N D), eQ_ι, zero_comp, ← eS_of_subset (χF_union N) h,
    ← Category.assoc, Qcι_χF_compl, zero_comp]

lemma eQ_empty : eQ N D ∅ = 0 := by
  rw [← cancel_mono (Qcι N D), eQ_ι, zero_comp, eS, εS_empty (χF_empty N), Category.id_comp,
    Finset.compl_empty, Qcι_χF_univ]

/-! #### Singletons: the piece `kerS (Nᵢ)` -/

/-- Joint-kernel elements have augmentation zero. -/
def QV : Qc N D ⟶ V R (UE N) where
  app n := ModuleCat.ofHom
    { toFun := fun x => ⟨x.1, (mem_Vsub R _).2 x.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- The inclusion `V X ⟶ R[X]`. -/
def VF (X : SSet.{u}) : V R X ⟶ F R X where
  app n := ModuleCat.ofHom (Vsub R (X.obj n)).subtype
  naturality _ _ _ := rfl

/-- `Qc ⟶ kerS (Nᵢ)`, pushforward along the `i`-th projection. -/
def rI (i : ι) : Qc N D ⟶ kerS (N i) :=
  subLift (V R (U (N i))) (fun n => LinearMap.ker ((eps (N i)).app n).hom) (kerS_stable _)
    (QV N D ≫ Vmap R (Umap (projS N i))) fun n x => by
      rw [LinearMap.mem_ker]
      have e := congrArg (fun φ => (φ.app n).hom (((QV N D).app n).hom x))
        (eps_naturality (piS N) (projS N i))
      simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at e
      rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, e]
      have h0 : ((eps (piS N)).app n).hom (((QV N D).app n).hom x) = 0 := x.2.2.1
      rw [h0, map_zero]

lemma zeroOn_compl_inclS {i : ι} {T : Finset ι} (hi : i ∉ T) {n : SimplexCategoryᵒᵖ} :
    (⇑((Umap (zeroOn N Tᶜ)).app n) ∘ ⇑((Umap (inclS N i)).app n)) = fun _ => 0 := by
  funext y; funext i'
  change (if i' ∈ Tᶜ then 0 else Pi.single (M := fun j => (N j).obj n) i y i') = 0
  by_cases h : i' = i
  · subst h; rw [ite_eq_left (Finset.mem_compl.2 hi)]
  · split_ifs
    · rfl
    · exact Function.update_of_ne h _ _

/-- `kerS (Nᵢ) ⟶ Qc`, pushforward along the `i`-th inclusion (`i` in no `D j`). -/
def jI (i : ι) (hi : ∀ j, i ∉ D j) : kerS (N i) ⟶ Qc N D :=
  subLift (F R (UE N)) (QcS N D) (QcS_stable N D)
    (StableRange.kerι (N i) ≫ VF (U (N i)) ≫ Fmap R (Umap (inclS N i))) fun n x => by
      have hv : aug R (x.1.1 : (N i).obj n →₀ R) = 0 := (mem_Vsub R _).1 x.1.2
      have he : evalSum (x.1.1 : (N i).obj n →₀ R) = 0 := x.2
      refine ⟨(aug_mapDomain R _ _).trans hv, ?_, fun j => ?_⟩
      · change evalSum (mapDomain ((inclS N i).app n).hom (x.1.1 : (N i).obj n →₀ R)) = 0
        rw [evalSum_mapDomain, he, map_zero]
      · change mapDomain ((Umap (zeroOn N (D j)ᶜ)).app n)
          (mapDomain ((Umap (inclS N i)).app n) (x.1.1 : (N i).obj n →₀ R)) = 0
        rw [← mapDomain_comp, zeroOn_compl_inclS N (hi j), mapDomain_zero_fun, hv, single_zero]

lemma eS_singleton (i : ι) : eS (χF (R := R) N) {i} = χF N {i}ᶜ - χF N Finset.univ := by
  have h := εS_insert (χF_union N) (Finset.notMem_empty i)
  rw [εS_empty (χF_empty N), Category.id_comp] at h
  rw [eS, show ({i} : Finset ι) = insert i ∅ from rfl, h, Preadditive.sub_comp,
    Category.id_comp, ← χF_union]
  congr 2
  ext x; simp

lemma zeroOn_compl_singleton (i : ι) : zeroOn N ({i} : Finset ι)ᶜ = projS N i ≫ inclS N i := by
  apply NatTrans.ext; funext n
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  funext i'
  change (if i' ∈ ({i} : Finset ι)ᶜ then 0 else x i') = Pi.single (M := fun j => (N j).obj n) i
    (x i) i'
  by_cases h : i' = i
  · subst h; simp
  · rw [ite_eq_left (by simp [h])]
    exact (Function.update_of_ne h (x i) (0 : ∀ j, (N j).obj n)).symm

lemma eQ_singleton (i : ι) (hi : ∀ j, i ∉ D j) : eQ N D {i} = rI N D i ≫ jI N D i hi := by
  rw [← cancel_mono (Qcι N D), eQ_ι, eS_singleton, Preadditive.comp_sub, Qcι_χF_univ, sub_zero,
    χF, zeroOn_compl_singleton, Umap, Functor.whiskerRight_comp, Fmap, Functor.whiskerRight_comp]
  rfl

/-! #### Two or more active coordinates -/

variable {N D} in
lemma eS_lands {S : Finset ι} (hS2 : 2 ≤ S.card) (hS : ∀ j, ¬ S ⊆ D j) (n : SimplexCategoryᵒᵖ)
    (w : (F R (UE N)).obj n) : ((eS (χF N) S).app n).hom w ∈ QcS N D n := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [eS, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← ModuleCat.hom_comp, χF_augM, Category.comp_id]
    exact aug_εS N hne w
  · have e : eS (χF (R := R) N) S ≫ evS N = evS N ≫ eS (zeroOn N) S := by
      rw [eS, eS, Category.assoc, χF_evS, ← Category.assoc,
        εS_naturality _ _ _ (fun V => χF_evS N V) S, Category.assoc]
    have e0 : eS (zeroOn N) S = 0 := by rw [eS, εS_zeroOn_eq_zero N hS2, zero_comp]
    have := congrArg (fun φ => (φ.app n).hom w) e
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, e0,
      NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply] at this
    exact this
  · obtain ⟨a, haS, haD⟩ := Finset.not_subset.1 (hS j)
    have := congrArg (fun φ => (φ.app n).hom w)
      (eS_comp_χ_compl_eq_zero (χF_union N) haS haD)
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.app_zero,
      ModuleCat.hom_zero, LinearMap.zero_apply] at this
    exact this

/-- `eS S`, corestricted to the joint kernel. -/
def eL {S : Finset ι} (hS2 : 2 ≤ S.card) (hS : ∀ j, ¬ S ⊆ D j) : F R (UE N) ⟶ Qc N D :=
  subLift (F R (UE N)) (QcS N D) (QcS_stable N D) (eS (χF N) S) fun n w => eS_lands hS2 hS n w

lemma eQ_eq_of_two {S : Finset ι} (hS2 : 2 ≤ S.card) (hS : ∀ j, ¬ S ⊆ D j) :
    eQ N D S = Qcι N D ≫ eS (χF N) S ≫ eL N D hS2 hS := by
  rw [← cancel_mono (Qcι N D)]
  simp only [Category.assoc]
  change Qcι N D ≫ eS (χF N) S = Qcι N D ≫ eS (χF N) S ≫ eS (χF N) S
  rw [eS_idem (χF_empty N) (χF_union N)]

/-! #### Alternating homology of the cross effect -/

lemma alt_χF (V : Finset ι) :
    (alternatingFaceMapComplex (ModuleCat.{u} R)).map (χF N V) =
      (chainIso R (UE N)).hom ≫ chainComplexMap (Umap (zeroOn N V)) (ModuleCat.of R R) ≫
        (chainIso R (UE N)).inv :=
  Kmap_eq _

lemma point_conj (V : Finset ι) :
    chainComplexMap (lift (𝟙 (UE N)) (toUnit (UE N))) (ModuleCat.of R R) ≫
      χC N (𝟙_ SSet.{u}) V ≫ chainComplexMap (fst (UE N) (𝟙_ SSet.{u})) (ModuleCat.of R R) =
        chainComplexMap (Umap (zeroOn N V)) (ModuleCat.of R R) := by
  rw [χC, ← chainComplexMap_comp', ← chainComplexMap_comp', φY, tensorHom_fst, ← Category.assoc,
    lift_fst, Category.id_comp]

lemma homologyMap_alt_eS {S : Finset ι} (k : ℕ)
    (h : HomologicalComplex.homologyMap (εC (R := R) N (𝟙_ SSet.{u}) S) k = 0) :
    HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (eS (χF N) S)) k = 0 := by
  have e : (alternatingFaceMapComplex (ModuleCat.{u} R)).map (εS (χF N) S) =
      (chainIso R (UE N)).hom ≫ (chainComplexMap (lift (𝟙 (UE N)) (toUnit (UE N)))
        (ModuleCat.of R R) ≫ εC N (𝟙_ SSet.{u}) S ≫
          chainComplexMap (fst (UE N) (𝟙_ SSet.{u})) (ModuleCat.of R R)) ≫
        (chainIso R (UE N)).inv := by
    rw [εS_conj, εS_conj]
    simp only [εS, Functor.map_sum, Functor.map_zsmul, alt_χF, point_conj]
  rw [eS, Functor.map_comp, HomologicalComplex.homologyMap_comp, e]
  simp only [HomologicalComplex.homologyMap_comp, h, zero_comp, comp_zero]

/-! #### The vanishing theorem -/

lemma homologyMap_sum' {K L : ChainComplex (ModuleCat.{u} R) ℕ} {α : Type*} (s : Finset α)
    (f : α → (K ⟶ L)) (k : ℕ) :
    HomologicalComplex.homologyMap (∑ a ∈ s, f a) k =
      ∑ a ∈ s, HomologicalComplex.homologyMap (f a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HomologicalComplex.homologyMap_add, ih]

/-- **The joint-kernel vanishing criterion.** `H_k(Qc N D) = 0` provided every coordinate `i` in
no `D j` has `H_k(kerS Nᵢ) = 0`, and every `S` with `|S| ≥ 2` contained in no `D j` has cross
effect `εC _ S` zero on `H_k`. -/
theorem Qc_vanishing (k : ℕ)
    (h1 : ∀ i, (∀ j, i ∉ D j) → Subsingleton ((moore (kerS (N i))).homology k))
    (h2 : ∀ S : Finset ι, 2 ≤ S.card → (∀ j, ¬ S ⊆ D j) →
      HomologicalComplex.homologyMap (εC (R := R) N (𝟙_ SSet.{u}) S) k = 0) :
    Subsingleton ((moore (Qc N D)).homology k) := by
  apply subsingleton_moore_homology_of_alt
  apply subsingleton_of_id_eq_zero
  have e := congrArg (fun φ => HomologicalComplex.homologyMap
    ((alternatingFaceMapComplex (ModuleCat.{u} R)).map φ) k) (sum_eQ N D)
  simp only [Functor.map_sum, homologyMap_sum', CategoryTheory.Functor.map_id,
    HomologicalComplex.homologyMap_id] at e
  rw [← e]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hsub : ∃ j, S ⊆ D j
  · obtain ⟨j, hj⟩ := hsub
    rw [eQ_eq_zero_of_subset N D hj, Functor.map_zero, HomologicalComplex.homologyMap_zero]
  push Not at hsub
  rcases (show S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card by omega) with h0 | h1' | h2'
  · rw [Finset.card_eq_zero.1 h0, eQ_empty, Functor.map_zero, HomologicalComplex.homologyMap_zero]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1'
    have hi : ∀ j, i ∉ D j := fun j h => hsub j (Finset.singleton_subset_iff.2 h)
    rw [eQ_singleton N D i hi, Functor.map_comp, HomologicalComplex.homologyMap_comp]
    have := subsingleton_alt_of_moore _ k (h1 i hi)
    exact comp_eq_zero_of_subsingleton _ _
  · rw [eQ_eq_of_two N D h2' hsub, Functor.map_comp, Functor.map_comp,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      homologyMap_alt_eS N k (h2 S h2' hsub), zero_comp, comp_zero]

/-- **With bounds.** If every `Nᵢ` has `H_k = 0` for `k ≤ bᵢ`, the surviving singletons have
`H_k(kerS Nᵢ) = 0` and every surviving `S` with `|S| ≥ 2` has `k < Σ_{i ∈ S}(bᵢ + 1)`, then
`H_k(Qc N D) = 0`. -/
theorem Qc_vanishing_of_bounds (b : ι → ℕ)
    (hN : ∀ i, ∀ k ≤ b i, Subsingleton ((moore (N i)).homology k)) (k : ℕ)
    (h1 : ∀ i, (∀ j, i ∉ D j) → Subsingleton ((moore (kerS (N i))).homology k))
    (h2 : ∀ S : Finset ι, 2 ≤ S.card → (∀ j, ¬ S ⊆ D j) → k < ∑ i ∈ S, (b i + 1)) :
    Subsingleton ((moore (Qc N D)).homology k) :=
  Qc_vanishing N D k h1 fun S hS hD =>
    homologyMap_εC_eq_zero N b S (fun i _ => hN i) _ k (h2 S hS hD)

end Joint

end StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen
