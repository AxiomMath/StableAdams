module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.StabilizationToLevel
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeHomology
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LineAction
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.SequentialColimitCriterion
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `B_sing 𝒯` is the sequential colimit of the `B_sing(𝒯_{≤k})`; level support in every degree

Generic, for a continuous internal category `A` and a set `s` of objects (the full subcategory `fullSub A s`):

* **`liftStr F hF`**: a string `F` of `A` whose objects all lie in `s` is a string of `fullSub A s`, and
  **`levelMap_liftStr`**: the inclusion sends it back to `F`; **`levelMap_subValF_injective`**: the inclusion is
  injective on strings;
* **`continuous_liftStr`**: lifting is continuous on any compactly generated family of strings (k-ified level
  topologies);
* **`singNerveMap_subValF_injective`**: `B_sing(fullSub A s) → B_sing A` is degreewise injective.

For the telescope category `𝒯`:

* **`lowDiag`**: the sequence `B_sing(𝒯_{≤0}) → B_sing(𝒯_{≤1}) → ⋯`, and **`lowCocone`** with legs the inclusions;
* **`lowCoconeIsColimit`**: it is a colimit in `SSet`. A singular simplex of `B_sing 𝒯` is a continuous family of
  strings over the compact simplex; its objects form a finite set of the discrete object space, so it lies in some
  `𝒯_{≤k}`;
* **`lowHomologyIsColimit q`**: in every degree, `H_q(B_sing 𝒯) = colim_k H_q(B_sing(𝒯_{≤k}))`;
* **`exists_lowIncH`**, **`tel_level_support`**, **`tel_surjCond`**: every class of `H_q(B_sing 𝒯; ℤ)` comes from some
  `𝒯_{≤k}`, hence lies in the image of a stage leg `tLeg q k`, hence is a line-translate of a unit image:
  `∀ z, ∃ k x, tLine^k z = tLeg q 0 x`. This is the surjectivity half of criterion for `𝒯`, in every
  degree.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

section Gen

variable {A : ContArrowCat.{0}} {s : Set A.Ob}

/-- **A string with objects in `s`, as a string of the full subcategory.** -/
def liftStr {n : ℕ} (F : A.Level n) (hF : ∀ i, F.obj i ∈ s) : (fullSub A s).Level n where
  obj i := (show (fullSub A s).Obj from (⟨F.obj i, hF i⟩ : s))
  map {i j} f :=
    ⟨(show (fullSub A s).Mor from (⟨(F.map f).val,
        by rw [(F.map f).src_eq]; exact hF i, by rw [(F.map f).tgt_eq]; exact hF j⟩ : subMor A s)),
      Subtype.ext (F.map f).src_eq, Subtype.ext (F.map f).tgt_eq⟩
  map_id i := ArrowCat.Hom.ext (Subtype.ext (congrArg ArrowCat.Hom.val (F.map_id i)))
  map_comp f g := ArrowCat.Hom.ext (Subtype.ext (congrArg ArrowCat.Hom.val (F.map_comp f g)))

theorem levelMap_liftStr {n : ℕ} (F : A.Level n) (hF : ∀ i, F.obj i ∈ s) :
    (subValF A s).levelMap n (liftStr F hF) = F :=
  A.coords_injective n (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem levelMap_subValF_injective (n : ℕ) : Function.Injective ((subValF A s).levelMap n) := by
  intro F G h
  have hc := congrArg (A.coords n) h
  apply (fullSub A s).coords_injective n
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact Subtype.ext (congrFun (congrArg Prod.fst hc) i)
  · exact Subtype.ext (congrFun (congrArg Prod.snd hc) i)

theorem continuous_liftStr {X : Type} [TopologicalSpace X] [UCompactlyGeneratedSpace.{0} X] {n : ℕ}
    (g : X → A.Level n) (hg : Continuous g) (hs : ∀ x i, (g x).obj i ∈ s) :
    Continuous fun x => liftStr (g x) (hs x) := by
  have hc : Continuous fun x => A.coords n (g x) := (A.continuous_coords n).comp hg
  have hcI : @Continuous X ((fullSub A s).Level n) _
      (TopologicalSpace.induced ((fullSub A s).coords n) inferInstance) fun x => liftStr (g x) (hs x) := by
    refine continuous_induced_rng.2 ?_
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · have h1 : Continuous fun x => (A.coords n (g x)).1 i := (continuous_apply i).comp (continuous_fst.comp hc)
      have h2 : Continuous fun x => (show KSpace s from (⟨(A.coords n (g x)).1 i, hs x i⟩ : s)) :=
        continuous_toKSpace_of (h1.subtype_mk _)
      exact h2
    · have h1 : Continuous fun x => (A.coords n (g x)).2 i := (continuous_apply i).comp (continuous_snd.comp hc)
      have h2 : Continuous fun x => (show KSpace (subMor A s) from
          (⟨(A.coords n (g x)).2 i, ((liftStr (g x) (hs x)).map' i (i + 1)).val.2⟩ : subMor A s)) :=
        continuous_toKSpace_of (h1.subtype_mk _)
      exact h2
  exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X ((fullSub A s).Level n) _
    (TopologicalSpace.induced ((fullSub A s).coords n) inferInstance) _ _).1 hcI

theorem singNerveMap_subValF_injective (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((subValF A s).singNerveMap.app Δ) := by
  intro x y h
  apply ((TopCat.of ((fullSub A s).Level Δ.unop.len)).toSSetObjEquiv Δ).injective
  have h' := congrArg ((TopCat.of (A.Level Δ.unop.len)).toSSetObjEquiv Δ) h
  refine ContinuousMap.ext fun t => levelMap_subValF_injective _ ?_
  exact congrFun (congrArg DFunLike.coe h') t

end Gen

/-! ### The telescope category as the union of its parts below level `k` -/

theorem lowSet_mono {j k : ℕ} (h : j ≤ k) : lowSet j ⊆ lowSet k := fun _ (ha : _ ≤ j) => le_trans ha h

/-- `𝒯_{≤k} ⊂ 𝒯_{≤k+1}`. -/
def lowIncF (k : ℕ) : ContArrowFunctor (lowCat k) (lowCat (k + 1)) where
  obMap a := (⟨(show lowSet k from a).1, lowSet_mono (Nat.le_succ k) (show lowSet k from a).2⟩ : lowSet (k + 1))
  morMap F := (⟨(show subMor telCat (lowSet k) from F).1,
    lowSet_mono (Nat.le_succ k) (show subMor telCat (lowSet k) from F).2.1,
    lowSet_mono (Nat.le_succ k) (show subMor telCat (lowSet k) from F).2.2⟩ : subMor telCat (lowSet (k + 1)))
  continuous_obMap := by
    have := (lowCat k).cgOb
    have h1 : Continuous fun a : (lowCat k).Ob => (show lowSet k from a) := continuous_kspace_val
    exact continuous_toKSpace_of ((continuous_subtype_val.comp h1).subtype_mk _)
  continuous_morMap := by
    have := (lowCat k).cgMor
    have h1 : Continuous fun F : (lowCat k).Mor => (show subMor telCat (lowSet k) from F) :=
      continuous_kspace_val
    exact continuous_toKSpace_of ((continuous_subtype_val.comp h1).subtype_mk _)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

theorem lowIncF_comp (k : ℕ) :
    (lowIncF k).comp (subValF telCat (lowSet (k + 1))) = subValF telCat (lowSet k) :=
  ContArrowFunctor.ext' rfl rfl

theorem lowIncF_sing (k : ℕ) :
    (lowIncF k).singNerveMap ≫ (subValF telCat (lowSet (k + 1))).singNerveMap =
      (subValF telCat (lowSet k)).singNerveMap := by
  rw [← ContArrowFunctor.singNerveMap_comp, lowIncF_comp]

/-- **The sequence** `B_sing(𝒯_{≤0}) → B_sing(𝒯_{≤1}) → ⋯`. -/
abbrev lowDiag : ℕ ⥤ SSet.{0} := Functor.ofSequence fun k => (lowIncF k).singNerveMap

/-- **The inclusions into `B_sing 𝒯`.** -/
def lowCocone : Cocone lowDiag where
  pt := telCat.singNerve
  ι := NatTrans.ofSequence (F := lowDiag) (G := (Functor.const ℕ).obj _)
    (fun k => (subValF telCat (lowSet k)).singNerveMap) fun k => by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (lowIncF_sing k).trans (Category.comp_id _).symm

theorem lowCocone_ι (k : ℕ) : lowCocone.ι.app k = (subValF telCat (lowSet k)).singNerveMap := rfl

/-- The second index of the objects of a string of `𝒯`. -/
def strIdx {n : ℕ} (F : telCat.Level n) (i : Fin (n + 1)) : ℕ := (show ℕ × ℕ from F.obj i).2

theorem continuous_strIdx (n : ℕ) : Continuous fun F : telCat.Level n => fun i => strIdx F i := by
  refine continuous_pi fun i => ?_
  have h := (continuous_apply i).comp (continuous_fst.comp (telCat.continuous_coords n))
  exact (continuous_of_discreteTopology (f := fun d : ℕ × ℕ => d.2)).comp h

/-- **A compact family of strings of `𝒯` has bounded second indices.** -/
theorem exists_bound {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ} (g : C(X, telCat.Level n)) :
    ∃ K, ∀ x i, strIdx (g x) i ≤ K := by
  have hc : Continuous fun x => fun i => strIdx (g x) i := (continuous_strIdx n).comp g.continuous
  obtain ⟨K, hK⟩ := (isCompact_range hc).finite_of_discrete.bddAbove
  refine ⟨Finset.univ.sup K, fun x i => ?_⟩
  exact le_trans (hK ⟨x, rfl⟩ i) (Finset.le_sup (Finset.mem_univ i))

/-- **`B_sing 𝒯` is the sequential colimit of the `B_sing(𝒯_{≤k})`.** -/
def lowCoconeIsColimit : IsColimit lowCocone :=
  evaluationJointlyReflectsColimits _ fun Δ => Types.FilteredColimit.isColimitOf _ _
    (fun x => by
      let g := (TopCat.of (telCat.Level Δ.unop.len)).toSSetObjEquivSet Δ x
      obtain ⟨K, hK⟩ := exists_bound g
      have hs : ∀ t i, (g t).obj i ∈ lowSet K := fun t i => hK t i
      let g' : C(stdSimplex ℝ (Fin (Δ.unop.len + 1)), (lowCat K).Level Δ.unop.len) :=
        ⟨fun t => liftStr (g t) (hs t), continuous_liftStr g g.continuous hs⟩
      refine ⟨K, ((TopCat.of ((lowCat K).Level Δ.unop.len)).toSSetObjEquivSet Δ).symm g', ?_⟩
      apply ((TopCat.of (telCat.Level Δ.unop.len)).toSSetObjEquivSet Δ).injective
      change _ = (TopCat.of (telCat.Level Δ.unop.len)).toSSetObjEquivSet Δ
        ((TopCat.toSSet.map ((subValF telCat (lowSet K)).nerveMap.app Δ)).app Δ _)
      refine ContinuousMap.ext fun t => ?_
      change (subValF telCat (lowSet K)).levelMap Δ.unop.len
          (((TopCat.of ((lowCat K).Level Δ.unop.len)).toSSetObjEquivSet Δ
            (((TopCat.of ((lowCat K).Level Δ.unop.len)).toSSetObjEquivSet Δ).symm g')) t) = g t
      rw [Equiv.apply_symm_apply]
      exact levelMap_liftStr (g t) (hs t))
    (fun i j xi xj h => by
      refine ⟨i + j, homOfLE (Nat.le_add_right i j), homOfLE (Nat.le_add_left j i), ?_⟩
      have wi := congrArg (fun φ => φ.app Δ xi) (lowCocone.w (homOfLE (Nat.le_add_right i j)))
      have wj := congrArg (fun φ => φ.app Δ xj) (lowCocone.w (homOfLE (Nat.le_add_left j i)))
      simp only [NatTrans.comp_app] at wi wj
      have hk : (lowCocone.ι.app (i + j)).app Δ ((lowDiag.map (homOfLE (Nat.le_add_right i j))).app Δ xi) =
          (lowCocone.ι.app (i + j)).app Δ ((lowDiag.map (homOfLE (Nat.le_add_left j i))).app Δ xj) :=
        wi.trans (h.trans wj.symm)
      exact singNerveMap_subValF_injective Δ hk)

/-- **Integral homology of `B_sing 𝒯` is the colimit of the homologies of the `𝒯_{≤k}`**, in every degree. -/
def lowHomologyIsColimit (q : ℕ) :
    IsColimit ((SSet.homologyFunctor (ModuleCat.of ℤ ℤ) q).mapCocone lowCocone) :=
  HomFilt.hc_homology_isColimit (isColimitOfPreserves chZ lowCoconeIsColimit) q

/-- **Every class of `H_q(B_sing 𝒯)` comes from some `𝒯_{≤k}`.** -/
theorem exists_lowIncH (q : ℕ) (z : HTc q) : ∃ k y, lowIncH k q y = z := by
  obtain ⟨k, y, hy⟩ := HomFilt.mc_surj (lowHomologyIsColimit q) z
  exact ⟨k, y, hy⟩

/-- **Level support**: every class of `H_q(B_sing 𝒯)` is in the image of a stage leg. -/
theorem tel_level_support (q : ℕ) (z : HTc q) : ∃ k x, tLeg q k x = z := by
  obtain ⟨k, y, rfl⟩ := exists_lowIncH q z
  obtain ⟨x, hx⟩ := mem_range_tLeg_of_low k q y
  exact ⟨k, x, hx⟩

/-- **The surjectivity condition of criterion for `𝒯`, in every degree.** -/
theorem tel_surjCond (q : ℕ) (z : HTc q) : ∃ k x, (tLineH q ^ k) z = tLeg q 0 x := by
  obtain ⟨k, x, rfl⟩ := tel_level_support q z
  exact ⟨k, x, tLine_pow_tLeg q k x⟩

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
