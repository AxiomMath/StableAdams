module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RestrictionWeakEquivalence
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.NoetherianSpace
import StableAdams.Topology.Homotopy.Cofibration.NDRProductUnion
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.ExtensionAdjunction

@[expose] public section

/-!
# Point-set structure of the degree-map generators

Supporting API for the finite relative CW
structure and the simple connectivity of the source of the generators.

* compactness and Hausdorffness of the `k`-products, smashes `A ∧ T₊`, the reduced cylinder
  `B_{s,n}`, and the source and target of `j_{s,n,k}`;
* the identifications made in a smash (`smk_eq_iff`) and in the reduced cylinder
  (`top_injective`, `top_eq_i_iff`, `cpt_notMem_range_inX`, ...);
* the range of `j_{s,n,k}` and the injectivity of `j_{s,n,k}` (`jMap_injective`).
-/

open Topology Set unitInterval StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP
  StableAdams.ArithmeticFractureSquare.NDR

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### Collapsing a set -/

theorem collapse_eqvGen_imp {α : Type*} {W : Set α} {p q : α}
    (h : Relation.EqvGen (fun p q : α => p ∈ W ∧ q ∈ W) p q) : p = q ∨ (p ∈ W ∧ q ∈ W) := by
  induction h with
  | rel a b h => exact Or.inr h
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    · rcases ih₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr ⟨h₁.1, h₂.2⟩

theorem collapse_mk_eq_iff {α : Type*} {W : Set α} {p q : α} :
    (Quot.mk (fun p q : α => p ∈ W ∧ q ∈ W) p = Quot.mk _ q) ↔ p = q ∨ (p ∈ W ∧ q ∈ W) := by
  refine ⟨fun h => collapse_eqvGen_imp (Quot.eqvGen_exact h), ?_⟩
  rintro (rfl | h)
  · rfl
  · exact Quot.sound h

/-! ### `k`-products and smashes of compact Hausdorff spaces -/

section Smash

variable {A : Type} [TopologicalSpace A] (a₀ : A) {T : Type} [TopologicalSpace T]

/-- For compact Hausdorff factors, the `k`-product is the product. -/
def kProdHomeo [CompactSpace A] [T2Space A] [CompactSpace T] [T2Space T] : kProd.{u} A T ≃ₜ A × T :=
  have := isGeneratedBy_tests_of_compact.{u} (A × T)
  IsGeneratedBy.homeomorph

instance compactSpace_kProd [CompactSpace A] [T2Space A] [CompactSpace T] [T2Space T] :
    CompactSpace (kProd.{u} A T) :=
  (kProdHomeo.{u} (A := A) (T := T)).symm.compactSpace

instance t2Space_kProd [CompactSpace A] [T2Space A] [CompactSpace T] [T2Space T] :
    T2Space (kProd.{u} A T) :=
  (kProdHomeo.{u} (A := A) (T := T)).symm.t2Space

theorem isClosed_wedge [T2Space A] [T2Space T] : IsClosed (wedge.{u} (T := T) a₀) := by
  have hc : Continuous (WithGeneratedByTopology.equiv : kProd.{u} A (Plus T) → A × Plus T) :=
    WithGeneratedByTopology.continuous_equiv
  exact ((isClosed_singleton.preimage continuous_fst).preimage hc).union
    ((isClosed_singleton.preimage continuous_snd).preimage hc)

instance compactSpace_smash [CompactSpace A] [T2Space A] [CompactSpace T] [T2Space T] :
    CompactSpace (Smash.{u} (T := T) a₀) := Quot.compactSpace

instance t2Space_smash [CompactSpace A] [T2Space A] [CompactSpace T] [T2Space T] :
    T2Space (Smash.{u} (T := T) a₀) :=
  t2Space_collapse (B := kProd.{u} A (Plus T)) (A := wedge.{u} (T := T) a₀)
    (isClosed_wedge.{u} a₀).isCompact

/-- The point `[a, t]` of `A ∧ T₊`. -/
def smk (a : A) (t : T) : Smash.{u} (T := T) a₀ :=
  Quot.mk _ (WithGeneratedByTopology.equiv.symm (a, Sum.inl t))

theorem continuous_smk [CompactSpace A] [T2Space A] [CompactSpace T] [T2Space T] :
    Continuous fun p : A × T => smk.{u} a₀ p.1 p.2 := by
  have := isGeneratedBy_tests_of_compact.{u} (A × T)
  exact continuous_quot_mk.comp (continuous_symm_comp (continuous_fst.prodMk
    (continuous_inl.comp continuous_snd)))

theorem mk_inr_eq_smashBase (a : A) (c : PUnit.{1}) :
    (Quot.mk _ (WithGeneratedByTopology.equiv.symm (a, Sum.inr c)) : Smash.{u} (T := T) a₀) =
      smashBase a₀ :=
  Quot.sound ⟨Or.inr (by simp), Or.inr (by simp)⟩

theorem smk_base (t : T) : smk.{u} a₀ a₀ t = smashBase a₀ :=
  Quot.sound ⟨Or.inl (by simp), Or.inr (by simp)⟩

theorem smash_cases (p : Smash.{u} (T := T) a₀) : p = smashBase a₀ ∨ ∃ a t, p = smk.{u} a₀ a t := by
  induction p using Quot.ind with | mk q => ?_
  obtain ⟨⟨a, c⟩, rfl⟩ := WithGeneratedByTopology.equiv.symm.surjective q
  rcases c with t | c
  · exact Or.inr ⟨a, t, rfl⟩
  · exact Or.inl (mk_inr_eq_smashBase.{u} a₀ a c)

theorem smk_eq_iff {a a' : A} {t t' : T} :
    smk.{u} a₀ a t = smk.{u} a₀ a' t' ↔ (a = a' ∧ t = t') ∨ (a = a₀ ∧ a' = a₀) := by
  unfold smk
  rw [collapse_mk_eq_iff]
  simp [wedge]

theorem smk_eq_base_iff {a : A} {t : T} : smk.{u} a₀ a t = smashBase a₀ ↔ a = a₀ := by
  unfold smk smashBase
  rw [collapse_mk_eq_iff]
  simp [wedge]

end Smash

/-! ### The reduced cylinder of the degree map -/

section Cylinder

variable (s : ℤ) (n : ℕ) [NeZero n]

instance compactSpace_wedgeSphere :
    CompactSpace (Wedge (sphereBase n) (sphereBase n)) :=
  inferInstanceAs (CompactSpace (Quot (PushoutRel (wedgeMap (sphereBase n)
    (sphereBase n)))))

instance t2Space_wedgeSphere : T2Space (Wedge (sphereBase n) (sphereBase n)) :=
  Pushout.t2Space_pushout (isClosedHEP_sphereBase.{0} n)

instance compactSpace_B : CompactSpace (SphereDegree.B s n) :=
  inferInstanceAs (CompactSpace (Quot (PushoutRel (attachMap (SphereDegree.degreeMap s n)
    (SphereDegree.degreeMap_base s n) (SphereDegree.isClosed_sphereBase n)))))

instance t2Space_B : T2Space (SphereDegree.B s n) :=
  Pushout.t2Space_pushout (ndr_prod_union_exact.{0, 0, 0} (isClosedHEP_sphereBase.{0} n)
    isClosedHEP_intervalBoundary)

/-- The cylinder point `[x, t]`. -/
abbrev cpt : C(CubeSphere n × I, SphereDegree.B s n) :=
  cylPt (SphereDegree.degreeMap s n) (SphereDegree.degreeMap_base s n)
    (SphereDegree.isClosed_sphereBase n)

theorem i_eq_cylBot (x : CubeSphere n) : SphereDegree.i s n x =
    cylBot (SphereDegree.degreeMap s n) (SphereDegree.degreeMap_base s n)
      (SphereDegree.isClosed_sphereBase n) x := rfl

theorem i_injective : Function.Injective (SphereDegree.i s n) :=
  (isClosedEmbedding_i s n).injective

theorem top_injective : Function.Injective (top s n) := by
  intro z z' h
  have h' := Pushout.inX_injective h
  by_cases hz : z ∈ ({sphereBase n} : Set (CubeSphere n))
  · rw [mem_singleton_iff] at hz
    subst hz
    rw [wedge_inB_base] at h'
    obtain ⟨hb, -⟩ := Pushout.inB_eq_inX_iff.1 h'.symm
    exact (mem_singleton_iff.1 hb).symm
  · exact Pushout.eq_of_inB_eq hz h'

theorem top_eq_i_iff (z x : CubeSphere n) :
    top s n z = SphereDegree.i s n x ↔ z = sphereBase n ∧ x = sphereBase n := by
  constructor
  · intro h
    obtain ⟨hb, hx⟩ := Pushout.inB_eq_inX_iff.1 (Pushout.inX_injective h)
    exact ⟨hb, hx.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact top_base s n

theorem top_eq_bBase_iff (z : CubeSphere n) :
    top s n z = SphereDegree.bBase s n ↔ z = sphereBase n :=
  (top_eq_i_iff s n z (sphereBase n)).trans (and_iff_left rfl)

theorem i_eq_bBase_iff (x : CubeSphere n) :
    SphereDegree.i s n x = SphereDegree.bBase s n ↔ x = sphereBase n :=
  (i_injective s n).eq_iff' (SphereDegree.i_base s n)

theorem mem_cylEnds_iff (x : CubeSphere n) (t : I) :
    (x, t) ∈ cylEnds (sphereBase n) ↔ x = sphereBase n ∨ t = 0 ∨ t = 1 := by
  simp [cylEnds, coordUnion, intervalBoundary]

theorem cpt_notMem_range_inX {p : CubeSphere n × I} (hp : p ∉ cylEnds (sphereBase n)) :
    cpt s n p ∉ range (Pushout.inX (attachMap (SphereDegree.degreeMap s n)
      (SphereDegree.degreeMap_base s n) (SphereDegree.isClosed_sphereBase n))) :=
  fun h => hp (Pushout.inB_mem_range_inX_iff.1 h)

theorem cpt_ne_top {p : CubeSphere n × I} (hp : p ∉ cylEnds (sphereBase n)) (z : CubeSphere n) :
    cpt s n p ≠ top s n z := fun h => cpt_notMem_range_inX s n hp ⟨_, h.symm⟩

theorem cpt_ne_i {p : CubeSphere n × I} (hp : p ∉ cylEnds (sphereBase n)) (x : CubeSphere n) :
    cpt s n p ≠ SphereDegree.i s n x := fun h => cpt_notMem_range_inX s n hp ⟨_, h.symm⟩

theorem cpt_inj {p p' : CubeSphere n × I} (hp : p ∉ cylEnds (sphereBase n))
    (h : cpt s n p = cpt s n p') : p = p' :=
  Pushout.eq_of_inB_eq hp h

theorem cpt_zero (x : CubeSphere n) : cpt s n (x, 0) = SphereDegree.i s n x := cylPt_zero _ _ _ x

theorem cpt_one (x : CubeSphere n) : cpt s n (x, 1) = top s n (SphereDegree.degreeMap s n x) :=
  cylPt_one _ _ _ x

theorem cpt_base (t : I) : cpt s n (sphereBase n, t) = SphereDegree.bBase s n := cylPt_base _ _ _ t

theorem B_cases (b : SphereDegree.B s n) :
    (∃ p, b = cpt s n p) ∨ (∃ z, b = top s n z) ∨ ∃ x, b = SphereDegree.i s n x := by
  induction b using Pushout.ind with
  | hB p => exact Or.inl ⟨p, rfl⟩
  | hX w =>
    induction w using Pushout.ind with
    | hB z => exact Or.inr (Or.inl ⟨z, rfl⟩)
    | hX x => exact Or.inr (Or.inr ⟨x, rfl⟩)

omit [NeZero n] in
theorem sphereMk_inj {y y' : Cube n} (hy : y ∉ cubeBoundary n) (h : sphereMk n y = sphereMk n y') :
    y = y' := by
  rcases SphereDegree.sphereRel_eqvGen_imp n (Quot.eqvGen_exact h) with h | h
  · exact h
  · exact absurd h.1 hy

end Cylinder

/-! ### The generators: compactness, Hausdorffness, range and injectivity -/

section Generators

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

instance compactSpace_jSource : CompactSpace (SphereDegree.jSource.{u} s n k) := Quot.compactSpace

instance compactSpace_jTarget : CompactSpace (SphereDegree.jTarget.{u} s n k) :=
  compactSpace_smash.{u} _

instance t2Space_jTarget : T2Space (SphereDegree.jTarget.{u} s n k) := t2Space_smash.{u} _

/-- The point `[b, t]` of the target `B ∧ I^k₊`. -/
abbrev tpt (b : SphereDegree.B s n) (t : Cube k) : SphereDegree.jTarget.{u} s n k :=
  smk.{u} (SphereDegree.bBase s n) b t

/-- The point `[b, t]`, `t ∈ ∂I^k`, of the source. -/
def srcL (b : SphereDegree.B s n) (t : cubeBoundary k) : SphereDegree.jSource.{u} s n k :=
  ppInl.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n) (SphereDegree.i_base s n)
    (bdIncl k) (smk.{u} (SphereDegree.bBase s n) b t)

/-- The point `[x, t]`, `x ∈ S^n`, of the source. -/
def srcR (x : CubeSphere n) (t : Cube k) : SphereDegree.jSource.{u} s n k :=
  ppInr.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n) (SphereDegree.i_base s n)
    (bdIncl k) (smk.{u} (sphereBase n) x t)

theorem jMap_srcL (b : SphereDegree.B s n) (t : cubeBoundary k) :
    SphereDegree.jMap.{u} s n k (srcL.{u} s n k b t) = tpt.{u} s n k b t.1 := rfl

theorem jMap_srcR (x : CubeSphere n) (t : Cube k) :
    SphereDegree.jMap.{u} s n k (srcR.{u} s n k x t) = tpt.{u} s n k (SphereDegree.i s n x) t := rfl

theorem srcL_i (x : CubeSphere n) (t : cubeBoundary k) :
    srcL.{u} s n k (SphereDegree.i s n x) t = srcR.{u} s n k x t.1 :=
  ppInl_glue.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
    (SphereDegree.i_base s n) (bdIncl k) (smk.{u} (sphereBase n) x t)

theorem srcL_base (t : cubeBoundary k) :
    srcL.{u} s n k (SphereDegree.bBase s n) t = SphereDegree.jSourceBase.{u} s n k := by
  unfold srcL
  rw [smk_base]
  rfl

theorem srcR_base (t : Cube k) :
    srcR.{u} s n k (sphereBase n) t = SphereDegree.jSourceBase.{u} s n k := by
  unfold srcR
  rw [smk_base]
  exact ppInr_base.{u} _ _ _ _ _

/-- Every point of the source is the basepoint, a point `[b, t]` with `b ≠ *` and `t ∈ ∂I^k`, or a
point `[x, t]` with `x ≠ *`. -/
theorem jSource_cases (q : SphereDegree.jSource.{u} s n k) :
    q = SphereDegree.jSourceBase.{u} s n k ∨
      (∃ b t, b ≠ SphereDegree.bBase s n ∧ q = srcL.{u} s n k b t) ∨
      ∃ x t, x ≠ sphereBase n ∧ q = srcR.{u} s n k x t := by
  induction q using Quot.ind with | mk q => ?_
  rcases q with w | w
  · rcases smash_cases.{u} _ w with rfl | ⟨b, t, rfl⟩
    · exact Or.inl rfl
    · by_cases hb : b = SphereDegree.bBase s n
      · subst hb; exact Or.inl (srcL_base.{u} s n k t)
      · exact Or.inr (Or.inl ⟨b, t, hb, rfl⟩)
  · rcases smash_cases.{u} _ w with rfl | ⟨x, t, rfl⟩
    · exact Or.inl (ppInr_base.{u} _ _ _ _ _)
    · by_cases hx : x = sphereBase n
      · subst hx; exact Or.inl (srcR_base.{u} s n k t)
      · exact Or.inr (Or.inr ⟨x, t, hx, rfl⟩)

theorem jMap_base' : SphereDegree.jMap.{u} s n k (SphereDegree.jSourceBase.{u} s n k) =
    smashBase (SphereDegree.bBase s n) := SphereDegree.jMap_base.{u} s n k

/-- **`j_{s,n,k}` is injective.** -/
theorem jMap_injective : Function.Injective (SphereDegree.jMap.{u} s n k) := by
  have key : ∀ q q', SphereDegree.jMap.{u} s n k q = SphereDegree.jMap.{u} s n k q' →
      q ≠ SphereDegree.jSourceBase.{u} s n k → q = q' := by
    intro q q' h hq
    rcases jSource_cases.{u} s n k q with rfl | ⟨b, t, hb, rfl⟩ | ⟨x, t, hx, rfl⟩
    · exact absurd rfl hq
    · rcases jSource_cases.{u} s n k q' with rfl | ⟨b', t', hb', rfl⟩ | ⟨x', t', hx', rfl⟩
      · rw [jMap_srcL, jMap_base', smk_eq_base_iff] at h
        exact absurd h hb
      · rw [jMap_srcL, jMap_srcL, smk_eq_iff] at h
        rcases h with ⟨rfl, ht⟩ | ⟨h, -⟩
        · rw [Subtype.ext ht]
        · exact absurd h hb
      · rw [jMap_srcL, jMap_srcR, smk_eq_iff] at h
        rcases h with ⟨rfl, ht⟩ | ⟨h, -⟩
        · rw [srcL_i, ht]
        · exact absurd h hb
    · have hix : SphereDegree.i s n x ≠ SphereDegree.bBase s n :=
        fun h => hx ((i_eq_bBase_iff s n x).1 h)
      rcases jSource_cases.{u} s n k q' with rfl | ⟨b', t', hb', rfl⟩ | ⟨x', t', hx', rfl⟩
      · rw [jMap_srcR, jMap_base', smk_eq_base_iff] at h
        exact absurd h hix
      · rw [jMap_srcR, jMap_srcL, smk_eq_iff] at h
        rcases h with ⟨h, ht⟩ | ⟨h, -⟩
        · rw [← h, srcL_i, ht]
        · exact absurd h hix
      · rw [jMap_srcR, jMap_srcR, smk_eq_iff] at h
        rcases h with ⟨h, rfl⟩ | ⟨h, -⟩
        · rw [i_injective s n h]
        · exact absurd h hix
  intro q q' h
  by_cases hq : q = SphereDegree.jSourceBase.{u} s n k
  · by_cases hq' : q' = SphereDegree.jSourceBase.{u} s n k
    · rw [hq, hq']
    · exact (key q' q h.symm hq').symm
  · exact key q q' h hq

/-- The range of `j_{s,n,k}`. -/
theorem mem_range_jMap_iff (p : SphereDegree.jTarget.{u} s n k) :
    p ∈ range (SphereDegree.jMap.{u} s n k) ↔ p = smashBase (SphereDegree.bBase s n) ∨
      (∃ b t, t ∈ cubeBoundary k ∧ p = tpt.{u} s n k b t) ∨
      ∃ x t, p = tpt.{u} s n k (SphereDegree.i s n x) t := by
  constructor
  · rintro ⟨q, rfl⟩
    rcases jSource_cases.{u} s n k q with rfl | ⟨b, t, -, rfl⟩ | ⟨x, t, -, rfl⟩
    · exact Or.inl (jMap_base'.{u} s n k)
    · exact Or.inr (Or.inl ⟨b, t.1, t.2, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, t, rfl⟩)
  · rintro (rfl | ⟨b, t, ht, rfl⟩ | ⟨x, t, rfl⟩)
    · exact ⟨_, jMap_base'.{u} s n k⟩
    · exact ⟨srcL.{u} s n k b ⟨t, ht⟩, rfl⟩
    · exact ⟨srcR.{u} s n k x t, rfl⟩

instance t2Space_jSource : T2Space (SphereDegree.jSource.{u} s n k) :=
  ((SphereDegree.jMap.{u} s n k).continuous.isClosedEmbedding
    (jMap_injective.{u} s n k)).isEmbedding.t2Space

end Generators

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
