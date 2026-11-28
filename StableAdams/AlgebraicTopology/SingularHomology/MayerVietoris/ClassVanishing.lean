module

public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
public import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.HomologyVanishing
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.SmallSimplexRestriction
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.CohomologyVanishing
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CechDescent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Class-level Mayer–Vietoris with a surjective restriction

* `homology_inj_of_surj`: over a field, a simplicial map surjective on `ConstCoh^n` is injective on
  `H_n` (`dualityEquiv_natural`, Mathlib `dualMap_surjective_iff`);
* `bd_rel_of_surjective`: hence for subcomplexes `C ≤ A` with `H^n(A) → H^n(C)` onto, an `n`-cycle supported on
  `C` that bounds on `A` bounds on `C`;
* **`constCoh_sup_class_eq_zero'`**, **`constCoh_pair_class_eq_zero'`**: a class `c ∈ H^{n+1}(U ∪ V)` vanishing on
  `U` and on `V` is zero when `H^n(U) → H^n(U ∩ V)` is surjective (rather than `H^n(U ∩ V) = 0`).
-/

noncomputable section

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u

variable {k : Type u} [Field k]

/-- **Surjectivity on field cohomology gives injectivity on homology.** -/
theorem homology_inj_of_surj {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (h : Function.Surjective (StableAdams.EtaleHomotopyType.ConstCoh.Hmap k f n)) :
    Function.Injective (Hmap (SSet.chainComplexMap f (ModuleCat.of k k)) n) := by
  rw [← LinearMap.dualMap_surjective_iff]
  intro φ
  obtain ⟨c', hc'⟩ := h ((dualityEquiv _ n).symm φ)
  refine ⟨dualityEquiv _ n c', ?_⟩
  have := LinearMap.congr_fun (dualityEquiv_natural (SSet.chainComplexMap f (ModuleCat.of k k)) n) c'
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at this
  rw [← this]
  change dualityEquiv _ n (StableAdams.EtaleHomotopyType.ConstCoh.Hmap k f n c') = φ
  rw [hc', LinearEquiv.apply_symm_apply]

variable {K : SSet.{u}}

/-- **Relative bounding**: a cycle on `C` bounding on `A ⊇ C` bounds on `C`, when `H^n(A) → H^n(C)` is onto. -/
theorem bd_rel_of_surjective (C A : K.Subcomplex) (hCA : C ≤ A) (n : ℕ)
    (h : Function.Surjective (StableAdams.EtaleHomotopyType.ConstCoh.Hmap k (SSet.Subcomplex.homOfLE hCA) n))
    {e : (Ch k K).X n} (he : e ∈ SubCh (R := k) C n) {y : (Ch k K).X (n + 1)} (hy : y ∈ SubCh (R := k) A (n + 1))
    (hye : ((Ch k K).d (n + 1) n).hom y = e) :
    ∃ w ∈ SubCh (R := k) C (n + 1), ((Ch k K).d (n + 1) n).hom w = e := by
  obtain ⟨e', rfl⟩ := exists_of_mem_SubCh C n he
  obtain ⟨y', rfl⟩ := exists_of_mem_SubCh A (n + 1) hy
  have hcommC := map_comm (R := k) C
  have hcommA := map_comm (R := k) A
  set g := SSet.chainComplexMap (SSet.Subcomplex.homOfLE hCA) (ModuleCat.of k k)
  have he' : dOut _ n e' = 0 := by
    apply map_injective C (n - 1)
    rw [map_zero]
    change ((SSet.chainComplexMap C.ι (ModuleCat.of k k)).f (n - 1)).hom (((Ch k (C : SSet.{u})).d n (n - 1)).hom e') = 0
    rw [← hcommC, ← hye]
    have := congrArg (fun φ => ModuleCat.Hom.hom φ (((SSet.chainComplexMap A.ι (ModuleCat.of k k)).f (n + 1)).hom y'))
      ((Ch k K).d_comp_d (n + 1) n (n - 1))
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at this
    exact this
  have key : (g.f n).hom e' = dIn _ n y' := by
    apply map_injective A n
    rw [← chainMap_comp_apply]
    change ((SSet.chainComplexMap C.ι (ModuleCat.of k k)).f n).hom e' = _
    rw [← hye, hcommA]
  have hz : Hmap g n (Submodule.Quotient.mk ⟨e', he'⟩) = 0 := by
    rw [Hmap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨y', key.symm⟩
  have hz0 := homology_inj_of_surj _ n h (hz.trans (map_zero _).symm)
  rw [Submodule.Quotient.mk_eq_zero] at hz0
  obtain ⟨w', hw'⟩ := hz0
  refine ⟨_, map_mem_SubCh C (n + 1) w', ?_⟩
  rw [hcommC]
  exact congrArg _ hw'

/-- **Cycles of a union decompose** when cycles of the intersection bounding on `A` bound there. -/
theorem sup_cycle_decomp' (A B : K.Subcomplex) (n : ℕ)
    (hS : ∀ e ∈ SubCh (R := k) (A ⊓ B) n, ∀ y ∈ SubCh (R := k) A (n + 1), ((Ch k K).d (n + 1) n).hom y = e →
      ∃ w ∈ SubCh (R := k) (A ⊓ B) (n + 1), ((Ch k K).d (n + 1) n).hom w = e)
    (x : (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})).X (n + 1))
    (hx : ((Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})).d (n + 1) n).hom x = 0) :
    ∃ a : (Ch k (A : SSet.{u})).X (n + 1), ((Ch k (A : SSet.{u})).d (n + 1) n).hom a = 0 ∧
    ∃ b : (Ch k (B : SSet.{u})).X (n + 1), ((Ch k (B : SSet.{u})).d (n + 1) n).hom b = 0 ∧
      x = ((SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) (ModuleCat.of k k)).f
          (n + 1)).hom a +
        ((SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (ModuleCat.of k k)).f
          (n + 1)).hom b := by
  classical
  have hcommS := map_comm (R := k) (A ⊔ B)
  set z := ((SSet.chainComplexMap (A ⊔ B).ι (ModuleCat.of k k)).f (n + 1)).hom x
  have hzS : z ∈ SubCh (A ⊔ B) (n + 1) := map_mem_SubCh (A ⊔ B) (n + 1) x
  have hz : ((Ch k K).d (n + 1) n).hom z = 0 := by
    show ((Ch k K).d (n + 1) (n + 1 - 1)).hom z = 0
    rw [hcommS]; exact (congrArg _ hx).trans (map_zero _)
  set zA : (Ch k K).X (n + 1) := ofFin k K (n + 1) ((toFin k K (n + 1) z).filter (· ∈ A.obj _))
  set zB : (Ch k K).X (n + 1) := ofFin k K (n + 1) ((toFin k K (n + 1) z).filter (· ∉ A.obj _))
  have hzAB : zA + zB = z := by
    apply toFin_injective k K (n + 1)
    rw [map_add, toFin_ofFin, toFin_ofFin, Finsupp.filter_add_filter_not]
  have hzA : zA ∈ SubCh A (n + 1) := by
    intro y hy
    rw [toFin_ofFin, Finsupp.support_filter, Finset.mem_filter] at hy
    exact hy.2
  have hzB : zB ∈ SubCh B (n + 1) := by
    intro y hy
    rw [toFin_ofFin, Finsupp.support_filter, Finset.mem_filter] at hy
    exact ((mem_sup_obj A B).1 (hzS y hy.1)).resolve_left hy.2
  set d1 := ((Ch k K).d (n + 1) n).hom
  have hdz : d1 zA + d1 zB = 0 := by rw [← map_add, hzAB]; exact hz
  have heA : d1 zA ∈ SubCh A n := d_mem_SubCh A _ _ hzA
  have heB : d1 zA ∈ SubCh B n := by
    have : d1 zA = -d1 zB := eq_neg_of_add_eq_zero_left hdz
    rw [this]; exact SubCh_neg B n (d_mem_SubCh B _ _ hzB)
  have heI : d1 zA ∈ SubCh (A ⊓ B) n := fun y hy => ⟨heA y hy, heB y hy⟩
  obtain ⟨w, hwI, hw⟩ := hS _ heI zA hzA rfl
  have hwA : w ∈ SubCh A (n + 1) := SubCh_mono inf_le_left _ hwI
  have hwB : w ∈ SubCh B (n + 1) := SubCh_mono inf_le_right _ hwI
  obtain ⟨a, ha⟩ := exists_of_mem_SubCh A (n + 1) (SubCh_add A _ hzA (SubCh_neg A _ hwA))
  obtain ⟨b, hb⟩ := exists_of_mem_SubCh B (n + 1) (SubCh_add B _ hzB hwB)
  have hcommA := map_comm (R := k) A
  have hcommB := map_comm (R := k) B
  refine ⟨a, ?_, b, ?_, ?_⟩
  · apply map_injective A n
    rw [map_zero, ← hcommA, ha, map_add, map_neg, hw, add_neg_cancel]
  · apply map_injective B n
    rw [map_zero, ← hcommB, hb, map_add, hw, ← neg_eq_of_add_eq_zero_right hdz, neg_add_cancel]
  · apply map_injective (A ⊔ B) (n + 1)
    rw [map_add, ← chainMap_comp_apply, ← chainMap_comp_apply]
    change z = ((SSet.chainComplexMap A.ι (ModuleCat.of k k)).f (n + 1)).hom a +
      ((SSet.chainComplexMap B.ι (ModuleCat.of k k)).f (n + 1)).hom b
    rw [ha, hb, ← hzAB]
    abel

/-- **A class vanishing on both pieces vanishes** when cycles of the intersection bounding in `A` bound there. -/
theorem constCoh_sup_class_eq_zero' (A B : K.Subcomplex) (n : ℕ)
    (hS : ∀ e ∈ SubCh (R := k) (A ⊓ B) n, ∀ y ∈ SubCh (R := k) A (n + 1), ((Ch k K).d (n + 1) n).hom y = e →
      ∃ w ∈ SubCh (R := k) (A ⊓ B) (n + 1), ((Ch k K).d (n + 1) n).hom w = e)
    (c : StableAdams.EtaleHomotopyType.ConstCoh.H k ((A ⊔ B : K.Subcomplex) : SSet.{u}) (n + 1))
    (hA : StableAdams.EtaleHomotopyType.ConstCoh.Hmap k (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) (n + 1) c = 0)
    (hB : StableAdams.EtaleHomotopyType.ConstCoh.Hmap k (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (n + 1) c = 0) :
    c = 0 := by
  apply (dualityEquiv _ (n + 1)).injective
  rw [LinearEquiv.map_zero]
  refine LinearMap.ext fun w => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨a, ha, b, hb, hab⟩ := sup_cycle_decomp' A B n hS x hx
  have hnatA := dualityEquiv_natural (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
    (ModuleCat.of k k)) (n + 1)
  have hnatB := dualityEquiv_natural (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B))
    (ModuleCat.of k k)) (n + 1)
  have key : (Submodule.Quotient.mk ⟨x, hx⟩ : StableAdams.ArithmeticFractureSquare.FieldDuality.H _ (n + 1)) =
      Hmap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) (ModuleCat.of k k)) (n + 1)
          (Submodule.Quotient.mk ⟨a, ha⟩) +
        Hmap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (ModuleCat.of k k))
          (n + 1) (Submodule.Quotient.mk ⟨b, hb⟩) := by
    rw [Hmap, Hmap, Submodule.mapQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext hab
  rw [LinearMap.zero_apply, key, map_add]
  have e1 := LinearMap.congr_fun (LinearMap.congr_fun hnatA c) (Submodule.Quotient.mk ⟨a, ha⟩)
  have e2 := LinearMap.congr_fun (LinearMap.congr_fun hnatB c) (Submodule.Quotient.mk ⟨b, hb⟩)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.dualMap_apply] at e1 e2
  rw [← e1, ← e2]
  change dualityEquiv _ (n + 1) (StableAdams.EtaleHomotopyType.ConstCoh.Hmap k _ (n + 1) c) _ +
    dualityEquiv _ (n + 1) (StableAdams.EtaleHomotopyType.ConstCoh.Hmap k _ (n + 1) c) _ = 0
  rw [hA, hB, LinearEquiv.map_zero, LinearEquiv.map_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]

section top

open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SmallSimplices

variable {T : TopCat.{0}}

variable {k : Type} [Field k]

/-- The inclusion `U ∩ V ⊆ U`. -/
def interInclL (U V : Set T) : TopCat.of (U ∩ V : Set T) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩

lemma singSubIso_inter_comm (U V : Set T)
    (hle : smallSub ({U ∩ V} : Set (Set T)) ≤ smallSub ({U} : Set (Set T))) :
    (singSubIso (U ∩ V)).hom ≫ SSet.Subcomplex.homOfLE hle =
      TopCat.toSSet.map (interInclL U V) ≫ (singSubIso U).hom := by
  rw [← cancel_mono (smallSub ({U} : Set (Set T))).ι, Category.assoc, SSet.Subcomplex.homOfLE_ι,
    singSubIso_comp_ι, Category.assoc, singSubIso_comp_ι, ← Functor.map_comp]
  rfl

/-- **Class-level Mayer–Vietoris with a surjective restriction**, for a two-set open cover. -/
theorem constCoh_pair_class_eq_zero' (U V : Set T) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (m : ℕ) (h3 : Function.Surjective (ConstCoh.Hmap k (TopCat.toSSet.map (interInclL U V)) m))
    (c : ConstCoh.H k (TopCat.toSSet.obj T) (m + 1))
    (hcU : ConstCoh.Hmap k (TopCat.toSSet.map (inclU U)) (m + 1) c = 0)
    (hcV : ConstCoh.Hmap k (TopCat.toSSet.map (inclU V)) (m + 1) c = 0) : c = 0 := by
  have hw := isWeak_smallSub T ({U, V} : Set (Set T)) (by
    rintro W (rfl | rfl); exacts [hU, hV]) (by
    rw [Set.sUnion_insert, Set.sUnion_singleton, hUV])
  rw [smallSub_pair] at hw
  set A := smallSub ({U} : Set (Set T))
  set B := smallSub ({V} : Set (Set T))
  have hle : smallSub ({U ∩ V} : Set (Set T)) ≤ A := by
    rw [← smallSub_inf]; exact inf_le_left
  have hsurj : Function.Surjective (ConstCoh.Hmap k (SSet.Subcomplex.homOfLE hle) m) := by
    intro x
    obtain ⟨z, hz⟩ := h3 (ConstCoh.Hmap k (singSubIso (U ∩ V)).hom m x)
    obtain ⟨y, rfl⟩ := (ConstCoh.Hmap_bijective_of_isIso k (singSubIso U).hom m).2 z
    refine ⟨y, (ConstCoh.Hmap_bijective_of_isIso k (singSubIso (U ∩ V)).hom m).1 ?_⟩
    rw [← ConstCoh.Hmap_comp_apply, singSubIso_inter_comm U V hle, ConstCoh.Hmap_comp_apply, hz]
  apply (ConstCoh.Hmap_bijective_of_isWeakEquivalence k _ hw (m + 1)).1
  rw [map_zero]
  refine constCoh_sup_class_eq_zero' A B m ?_ _ ?_ ?_
  · intro e he y hy hye
    rw [smallSub_inf] at he ⊢
    exact bd_rel_of_surjective _ A hle m hsurj he hy hye
  · rw [← ConstCoh.Hmap_comp_apply]
    exact Hmap_smallSub_eq_zero U c hcU
  · rw [← ConstCoh.Hmap_comp_apply]
    exact Hmap_smallSub_eq_zero V c hcV

end top

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
