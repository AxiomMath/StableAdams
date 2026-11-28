module

public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.HomologyVanishing
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.SmallSimplexRestriction
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.CohomologyVanishing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mayer–Vietoris pairs of simplicial chains

Let `k` be a field, `K` a simplicial set and `A`, `B` subcomplexes of `K`.

* `subChM`, `liftL`: chains supported on a subcomplex, as a submodule, and the linear lift to the
  subcomplex;
* `exists_sup_split`: a chain supported on `A ∪ B` is a sum of chains supported on `A` and on `B`;
* `MVpairs A B n`: the pairs `(a, b)` of `(n+1)`-chains supported on `A` and on `B` with
  `∂a + ∂b = 0`, with the linear maps `Tmap : (a, b) ↦ [∂a] ∈ H_n(A ∩ B)` and, for a class
  `c ∈ H^{n+1}(A ∪ B)`, `Phimap : (a, b) ↦ c([a + b])`;
* `phimap_eq_zero`: if `c` vanishes on `A` and on `B` and `[∂a] = 0` in `H_n(A ∩ B)`, then
  `c([a + b]) = 0`.
-/

noncomputable section

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u

variable {k : Type u} [Field k] {K : SSet.{u}}

/-- The chain map of a simplicial map. -/
abbrev chm {X Y : SSet.{u}} (f : X ⟶ Y) (m : ℕ) : (Ch k X).X m →ₗ[k] (Ch k Y).X m :=
  ((SSet.chainComplexMap f (ModuleCat.of k k)).f m).hom

lemma chm_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (m : ℕ) (x : (Ch k X).X m) :
    chm (k := k) (f ≫ g) m x = chm g m (chm f m x) := chainMap_comp_apply f g m x

lemma SubCh_zero (S : K.Subcomplex) (m : ℕ) : (0 : (Ch k K).X m) ∈ SubCh (R := k) S m := by
  intro x hx; rw [map_zero, Finsupp.support_zero] at hx; exact absurd hx (Finset.notMem_empty x)

lemma SubCh_smul (S : K.Subcomplex) (m : ℕ) (r : k) {c : (Ch k K).X m} (hc : c ∈ SubCh (R := k) S m) :
    r • c ∈ SubCh (R := k) S m := by
  intro x hx; rw [map_smul] at hx; exact hc x (Finsupp.support_smul hx)

/-- Chains supported on `S`, as a submodule. -/
def subChM (S : K.Subcomplex) (m : ℕ) : Submodule k ((Ch k K).X m) where
  carrier := SubCh (R := k) S m
  add_mem' := SubCh_add S m
  zero_mem' := SubCh_zero S m
  smul_mem' := fun r _ hc => SubCh_smul S m r hc

lemma subChM_eq_range (S : K.Subcomplex) (m : ℕ) :
    subChM (k := k) S m = LinearMap.range (chm (k := k) S.ι m) := by
  ext c
  constructor
  · intro hc; obtain ⟨a, ha⟩ := exists_of_mem_SubCh S m hc; exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩; exact map_mem_SubCh S m a

/-- The linear lift of chains supported on `S` to chains of `S`. -/
def liftL (S : K.Subcomplex) (m : ℕ) : subChM (k := k) S m →ₗ[k] (Ch k (S : SSet.{u})).X m :=
  (LinearEquiv.ofInjective (chm (k := k) S.ι m) (map_injective S m)).symm.toLinearMap ∘ₗ
    (LinearEquiv.ofEq _ _ (subChM_eq_range S m)).toLinearMap

lemma ι_liftL (S : K.Subcomplex) (m : ℕ) (c : subChM (k := k) S m) : chm S.ι m (liftL S m c) = c.1 := by
  have := (LinearEquiv.ofInjective (chm (k := k) S.ι m) (map_injective S m)).apply_symm_apply
    ((LinearEquiv.ofEq _ _ (subChM_eq_range S m)) c)
  exact congrArg Subtype.val this

lemma liftL_eq {S : K.Subcomplex} {m : ℕ} {c : subChM (k := k) S m} {x : (Ch k (S : SSet.{u})).X m}
    (h : chm S.ι m x = c.1) : liftL S m c = x :=
  map_injective S m ((ι_liftL S m c).trans h.symm)

/-- Chains supported on `A ∪ B` split. -/
lemma exists_sup_split (A B : K.Subcomplex) (m : ℕ) {z : (Ch k K).X m} (hz : z ∈ SubCh (R := k) (A ⊔ B) m) :
    ∃ a ∈ SubCh (R := k) A m, ∃ b ∈ SubCh (R := k) B m, a + b = z := by
  classical
  refine ⟨ofFin k K m ((toFin k K m z).filter (· ∈ A.obj _)), ?_,
    ofFin k K m ((toFin k K m z).filter (· ∉ A.obj _)), ?_, ?_⟩
  · intro y hy
    rw [toFin_ofFin, Finsupp.support_filter, Finset.mem_filter] at hy
    exact hy.2
  · intro y hy
    rw [toFin_ofFin, Finsupp.support_filter, Finset.mem_filter] at hy
    exact ((mem_sup_obj A B).1 (hz y hy.1)).resolve_left hy.2
  · apply toFin_injective k K m
    rw [map_add, toFin_ofFin, toFin_ofFin, Finsupp.filter_add_filter_not]

/-- `dualityEquiv` turns cohomology maps into dual homology maps. -/
lemma dual_Hmap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) (c : StableAdams.EtaleHomotopyType.ConstCoh.H k Y n)
    (h : H (Ch k X) n) :
    dualityEquiv _ n (StableAdams.EtaleHomotopyType.ConstCoh.Hmap k f n c) h =
      dualityEquiv _ n c (Hmap (SSet.chainComplexMap f (ModuleCat.of k k)) n h) := by
  have := LinearMap.congr_fun (LinearMap.congr_fun (dualityEquiv_natural (SSet.chainComplexMap f (ModuleCat.of k k)) n) c) h
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.dualMap_apply] at this
  exact this

lemma liftL_cycle (S : K.Subcomplex) (m : ℕ) (c : subChM (k := k) S m)
    (hc : ((Ch k K).d m (m - 1)).hom c.1 = 0) : liftL S m c ∈ Z (Ch k (S : SSet.{u})) m := by
  rw [LinearMap.mem_ker]
  apply map_injective S (m - 1)
  rw [map_zero]
  change chm S.ι (m - 1) (((Ch k (S : SSet.{u})).d m (m - 1)).hom (liftL S m c)) = 0
  rw [← map_comm, ι_liftL]
  exact hc

lemma dd_eq_zero (n : ℕ) (a : (Ch k K).X (n + 1)) :
    ((Ch k K).d n (n - 1)).hom (((Ch k K).d (n + 1) n).hom a) = 0 := by
  have := congrArg (fun φ => ModuleCat.Hom.hom φ a) ((Ch k K).d_comp_d (n + 1) n (n - 1))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at this
  exact this

lemma d_mem_inf (A B : K.Subcomplex) (n : ℕ) {a b : (Ch k K).X (n + 1)} (ha : a ∈ SubCh (R := k) A (n + 1))
    (hb : b ∈ SubCh (R := k) B (n + 1))
    (hd : ((Ch k K).d (n + 1) n).hom a + ((Ch k K).d (n + 1) n).hom b = 0) :
    ((Ch k K).d (n + 1) n).hom a ∈ SubCh (R := k) (A ⊓ B) n := by
  have h2 : ((Ch k K).d (n + 1) n).hom a ∈ SubCh (R := k) B n := by
    rw [eq_neg_of_add_eq_zero_left hd]; exact SubCh_neg B n (d_mem_SubCh B _ _ hb)
  exact fun y hy => ⟨d_mem_SubCh A _ _ ha y hy, h2 y hy⟩

/-- Pairs `(a, b)` supported on `A`, `B` with `∂a + ∂b = 0`. -/
def MVpairs (A B : K.Subcomplex) (n : ℕ) : Submodule k ((Ch k K).X (n + 1) × (Ch k K).X (n + 1)) where
  carrier := {p | p.1 ∈ SubCh (R := k) A (n + 1) ∧ p.2 ∈ SubCh (R := k) B (n + 1) ∧
    ((Ch k K).d (n + 1) n).hom p.1 + ((Ch k K).d (n + 1) n).hom p.2 = 0}
  add_mem' := by
    intro p q hp hq
    refine ⟨SubCh_add A _ hp.1 hq.1, SubCh_add B _ hp.2.1 hq.2.1, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    rw [add_add_add_comm, hp.2.2, hq.2.2, add_zero]
  zero_mem' := ⟨SubCh_zero A _, SubCh_zero B _, by simp⟩
  smul_mem' := by
    intro r p hp
    refine ⟨SubCh_smul A _ r hp.1, SubCh_smul B _ r hp.2.1, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
    rw [← smul_add, hp.2.2, smul_zero]

variable (A B : K.Subcomplex) (n : ℕ)

/-- `(a, b) ↦ [∂a] ∈ H_n(A ∩ B)`. -/
def Tmap : MVpairs (k := k) A B n →ₗ[k] H (Ch k ((A ⊓ B : K.Subcomplex) : SSet.{u})) n :=
  (Submodule.comap (Z _ n).subtype (StableAdams.ArithmeticFractureSquare.FieldDuality.B _ n)).mkQ ∘ₗ
    LinearMap.codRestrict (Z _ n)
      (liftL (A ⊓ B) n ∘ₗ LinearMap.codRestrict (subChM (A ⊓ B) n)
        (((Ch k K).d (n + 1) n).hom.comp ((LinearMap.fst k _ _).comp (MVpairs A B n).subtype))
        (fun p => d_mem_inf A B n p.2.1 p.2.2.1 p.2.2.2))
      (fun p => liftL_cycle _ n _ (dd_eq_zero n p.1.1))

/-- `(a, b) ↦ a + b`. -/
def sumL : MVpairs (k := k) A B n →ₗ[k] (Ch k K).X (n + 1) :=
  (LinearMap.fst k ((Ch k K).X (n + 1)) ((Ch k K).X (n + 1)) +
    LinearMap.snd k ((Ch k K).X (n + 1)) ((Ch k K).X (n + 1))) ∘ₗ (MVpairs A B n).subtype

lemma sumL_apply (p : MVpairs (k := k) A B n) : sumL A B n p = p.1.1 + p.1.2 := rfl

lemma sum_mem_sup (p : MVpairs (k := k) A B n) : sumL A B n p ∈ subChM (k := k) (A ⊔ B) (n + 1) :=
  SubCh_add (A ⊔ B) _ (SubCh_mono le_sup_left _ p.2.1) (SubCh_mono le_sup_right _ p.2.2.1)

lemma sum_cycle (p : MVpairs (k := k) A B n) :
    ((Ch k K).d (n + 1) (n + 1 - 1)).hom (sumL A B n p) = 0 := by
  rw [sumL_apply, map_add]; exact p.2.2.2

/-- The lift of `a + b` to `A ∪ B`. -/
def sumLift : MVpairs (k := k) A B n →ₗ[k] (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})).X (n + 1) :=
  liftL (A ⊔ B) (n + 1) ∘ₗ LinearMap.codRestrict (subChM (A ⊔ B) (n + 1)) (sumL A B n) (sum_mem_sup A B n)

lemma sumLift_cycle (p : MVpairs (k := k) A B n) : sumLift A B n p ∈ Z (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})) (n + 1) :=
  liftL_cycle _ (n + 1) _ (sum_cycle A B n p)

/-- `(a, b) ↦ c([a + b])`. -/
def Phimap (c : StableAdams.EtaleHomotopyType.ConstCoh.H k ((A ⊔ B : K.Subcomplex) : SSet.{u}) (n + 1)) :
    MVpairs (k := k) A B n →ₗ[k] k :=
  (dualityEquiv _ (n + 1) c) ∘ₗ
    (Submodule.comap (Z _ (n + 1)).subtype (StableAdams.ArithmeticFractureSquare.FieldDuality.B _ (n + 1))).mkQ ∘ₗ
    LinearMap.codRestrict (Z _ (n + 1)) (sumLift A B n) (sumLift_cycle A B n)

/-- **If `[∂a] = 0` in `H_n(A ∩ B)`, then `c([a + b]) = 0`**, for `c` vanishing on `A` and on `B`. -/
lemma phimap_eq_zero (c : StableAdams.EtaleHomotopyType.ConstCoh.H k ((A ⊔ B : K.Subcomplex) : SSet.{u}) (n + 1))
    (hcA : StableAdams.EtaleHomotopyType.ConstCoh.Hmap k (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) (n + 1) c = 0)
    (hcB : StableAdams.EtaleHomotopyType.ConstCoh.Hmap k (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (n + 1) c = 0)
    (p : MVpairs (k := k) A B n) (hp : Tmap A B n p = 0) : Phimap A B n c p = 0 := by
  obtain ⟨⟨a, b⟩, ha, hb, hd⟩ := p
  rw [Tmap, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
  obtain ⟨w', hw'⟩ := hp
  have hw2 : ((Ch k ((A ⊓ B : K.Subcomplex) : SSet.{u})).d (n + 1) n).hom w' =
      liftL (A ⊓ B) n ⟨((Ch k K).d (n + 1) n).hom a, d_mem_inf A B n ha hb hd⟩ := hw'
  let w := chm (A ⊓ B).ι (n + 1) w'
  have hwS : w ∈ SubCh (R := k) (A ⊓ B) (n + 1) := map_mem_SubCh _ _ _
  have hdw : ((Ch k K).d (n + 1) n).hom w = ((Ch k K).d (n + 1) n).hom a := by
    change ((Ch k K).d (n + 1) n).hom (chm (A ⊓ B).ι (n + 1) w') = _
    rw [map_comm]
    change chm (A ⊓ B).ι n (((Ch k ((A ⊓ B : K.Subcomplex) : SSet.{u})).d (n + 1) n).hom w') = _
    rw [hw2, ι_liftL]
  have hcA' : a - w ∈ subChM (k := k) A (n + 1) := by
    change a - w ∈ SubCh (R := k) A (n + 1)
    rw [sub_eq_add_neg]
    exact SubCh_add A _ ha (SubCh_neg A _ (SubCh_mono inf_le_left _ hwS))
  have hcB' : b + w ∈ subChM (k := k) B (n + 1) := by
    change b + w ∈ SubCh (R := k) B (n + 1)
    exact SubCh_add B _ hb (SubCh_mono inf_le_right _ hwS)
  have hzA : ((Ch k K).d (n + 1) (n + 1 - 1)).hom (⟨a - w, hcA'⟩ : subChM (k := k) A (n + 1)).1 = 0 := by
    change ((Ch k K).d (n + 1) n).hom (a - w) = 0
    rw [map_sub, hdw, sub_self]
  have hzB : ((Ch k K).d (n + 1) (n + 1 - 1)).hom (⟨b + w, hcB'⟩ : subChM (k := k) B (n + 1)).1 = 0 := by
    change ((Ch k K).d (n + 1) n).hom (b + w) = 0
    rw [map_add, hdw, add_comm]; exact hd
  set aa := liftL A (n + 1) ⟨a - w, hcA'⟩
  set bb := liftL B (n + 1) ⟨b + w, hcB'⟩
  have key : sumLift A B n ⟨(a, b), ha, hb, hd⟩ =
      chm (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) (n + 1) aa +
        chm (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (n + 1) bb := by
    apply liftL_eq
    rw [map_add, ← chm_comp, ← chm_comp]
    change chm A.ι (n + 1) aa + chm B.ι (n + 1) bb = a + b
    rw [ι_liftL, ι_liftL]
    exact sub_add_add_cancel a b w
  change dualityEquiv _ (n + 1) c (Submodule.Quotient.mk ⟨sumLift A B n ⟨(a, b), ha, hb, hd⟩, _⟩) = 0
  have hcls : (Submodule.Quotient.mk ⟨sumLift A B n ⟨(a, b), ha, hb, hd⟩, sumLift_cycle A B n _⟩ :
      H (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})) (n + 1)) =
      Hmap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) (ModuleCat.of k k)) (n + 1)
          (Submodule.Quotient.mk ⟨aa, liftL_cycle A (n + 1) _ hzA⟩) +
        Hmap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (ModuleCat.of k k))
          (n + 1) (Submodule.Quotient.mk ⟨bb, liftL_cycle B (n + 1) _ hzB⟩) := by
    rw [Hmap, Hmap, Submodule.mapQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext key
  rw [hcls, map_add, ← dual_Hmap, ← dual_Hmap, hcA, hcB]
  simp only [LinearEquiv.map_zero, LinearMap.zero_apply, add_zero]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
