module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Covering.Basic
public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Homotopy.Lifting
import StableAdams.Topology.Covering.PuncturedPlane.CoveringCohomology
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.FiniteH0
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coverings of punctured lines have finite `H¹`

Application: the
fibres of elementary fibrations have finite `H¹(-; 𝔽_p)`, so the fibre local system is a finite covering.

* `joined_lift`: under a covering with finite fibres, finitely many points of the base meeting every path component
  give finitely many points of the total space meeting every path component (path lifting);
* **`finite_H1_cover_punct`**: for distinct points `aⱼ` and a finite covering `E → ℂ ∖ {aⱼ}`, `H¹(E; k)` is finite
  dimensional (slit cover: the pieces are acyclic, and the intersection has finitely many path components).
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

/-- **Path components upstairs from path components downstairs.** -/
theorem joined_lift {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {g : E → B} (hg : IsCoveringMap g)
    (hfin : ∀ b, (g ⁻¹' {b}).Finite) (S₀ : Set B) (hS₀ : S₀.Finite) (hj : ∀ b, ∃ s ∈ S₀, Joined b s) :
    ∃ S : Set E, S.Finite ∧ ∀ e, ∃ s ∈ S, Joined e s := by
  refine ⟨g ⁻¹' S₀, (hS₀.biUnion fun b _ => hfin b).subset fun e he => mem_iUnion₂.2 ⟨g e, he, rfl⟩,
    fun e => ?_⟩
  obtain ⟨s, hs, ⟨γ⟩⟩ := hj (g e)
  let Γ := hg.liftPath γ.toContinuousMap e γ.source
  have h0 : Γ 0 = e := hg.liftPath_zero _ _ _
  have h1 : g (Γ 1) = s := by
    have := congrFun (hg.liftPath_lifts γ.toContinuousMap e γ.source) 1
    exact this.trans γ.target
  exact ⟨Γ 1, show g (Γ 1) ∈ S₀ from h1 ▸ hs, ⟨⟨Γ, h0, rfl⟩⟩⟩

variable {k : Type} [Field k] [Finite k] {n : ℕ} (a : Fin n → ℂ)

/-- **Coverings of punctured lines have finite `H¹`** (distinct real parts). -/
theorem finite_H1_cover_punct_re (hre : Function.Injective fun j => (a j).re) (E : TopCat.{0})
    (f : E → TopCat.of (Punct a)) (hf : IsCoveringMap f) (hfin : ∀ z, (f ⁻¹' {z}).Finite) :
    Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj E) (0 + 1)) := by
  let Tt := TopCat.of (Punct a)
  let U : Set Tt := {y | y.1 ∈ slitDown a}
  let V : Set Tt := {y | y.1 ∈ slitUp a}
  have hU : IsOpen U := (isOpen_slitDown a).preimage continuous_subtype_val
  have hV : IsOpen V := (isOpen_slitUp a).preimage continuous_subtype_val
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun y => ?_
    have : y.1 ∈ slitDown a ∪ slitUp a := by rw [slitDown_union_slitUp hre]; exact y.2
    exact this
  refine finite_H_cover (f ⁻¹' U) (f ⁻¹' V) (hU.preimage hf.continuous) (hV.preimage hf.continuous)
    (by rw [← preimage_union, hUV, preimage_univ]) 0 ?_ ?_ ?_
  · have := contractible_slitDown a
    let e : U ≃ₜ slitDown a :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun z => ⟨⟨z.1, ne_of_mem_slitDown a z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
    have : ContractibleSpace (TopCat.of U) := e.contractibleSpace
    exact covAcyc_of_contractible k (TopCat.of U) (TopCat.of (f ⁻¹' U)) _ (isCoveringMap_restrict hf U) 0
  · have := contractible_slitUp a
    let e : V ≃ₜ slitUp a :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun z => ⟨⟨z.1, ne_of_mem_slitUp a z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
    have : ContractibleSpace (TopCat.of V) := e.contractibleSpace
    exact covAcyc_of_contractible k (TopCat.of V) (TopCat.of (f ⁻¹' V)) _ (isCoveringMap_restrict hf V) 0
  · -- finitely many path components in `U ∩ V`, then upstairs
    let W := (U ∩ V : Set Tt)
    have hmem : ∀ t : W, ∀ j, t.1.1.re ≠ (a j).re := fun t => (mem_inter_slit t.1.1).1 t.2
    classical
    let rep : (Fin n → Bool) → Option W := fun d =>
      if h : ∃ t : W, sidePat a t.1.1 = d then some h.choose else none
    let S₀ : Set W := {t | ∃ d, rep d = some t}
    have hS₀ : S₀.Finite := by
      refine (Set.finite_range fun d => rep d).preimage_embedding ?_ |>.subset ?_
      · exact ⟨some, Option.some_injective _⟩
      · rintro t ⟨d, hd⟩; exact ⟨d, hd⟩
    have hj : ∀ t : W, ∃ s ∈ S₀, Joined t s := by
      intro t
      have hex : ∃ t' : W, sidePat a t'.1.1 = sidePat a t.1.1 := ⟨t, rfl⟩
      let r := hex.choose
      have hr : sidePat a r.1.1 = sidePat a t.1.1 := hex.choose_spec
      refine ⟨r, ⟨sidePat a t.1.1, by
        simp only [rep]
        split_ifs
        rfl⟩, ?_⟩
      let P := Set.ofPred fun z : ℂ => z ∈ slitDown a ∩ slitUp a ∧ sidePat a z = sidePat a t.1.1
      have hP : IsPathConnected P := (convex_slitPiece a _).isPathConnected ⟨t.1.1, t.2, rfl⟩
      have hJ := (hP.joinedIn t.1.1 ⟨t.2, rfl⟩ r.1.1 ⟨r.2, hr⟩).joined_subtype
      let ι : C(P, W) := ⟨fun z => ⟨⟨z.1, ne_of_mem_slitDown a z.2.1.1⟩, z.2.1⟩,
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩
      exact hJ.map ι.continuous
    let g := W.restrictPreimage f
    have hg : IsCoveringMap g := isCoveringMap_restrict hf W
    have hgfin : ∀ w, (g ⁻¹' {w}).Finite := fun w =>
      ((hfin w.1).preimage Subtype.val_injective.injOn).subset fun x hx => by
        show f x.1 = w.1
        exact congrArg Subtype.val hx
    obtain ⟨S, hS, hSj⟩ := joined_lift hg hgfin S₀ hS₀ hj
    have : Finite (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (f ⁻¹' U ∩ f ⁻¹' V : Set E))) 0) :=
      finite_H0 (T := TopCat.of (f ⁻¹' U ∩ f ⁻¹' V : Set E)) S hS hSj
    exact Module.Finite.of_finite

/-- **Coverings of punctured lines have finite `H¹`.** -/
theorem finite_H1_cover_punct (ha : Function.Injective a) (E : TopCat.{0}) (f : E → TopCat.of (Punct a))
    (hf : IsCoveringMap f) (hfin : ∀ z, (f ⁻¹' {z}).Finite) :
    Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj E) (0 + 1)) := by
  obtain ⟨t, ht⟩ := exists_shear a ha
  refine finite_H1_cover_punct_re _ ht E (shearPunct a t ∘ f) (hf.homeomorph_comp (shearPunct a t)) fun z => ?_
  have : (shearPunct a t ∘ f) ⁻¹' {z} = f ⁻¹' {(shearPunct a t).symm z} := by
    ext x; simp only [mem_preimage, Function.comp_apply, mem_singleton_iff]
    exact (shearPunct a t).eq_symm_apply.symm
  rw [this]; exact hfin _

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
