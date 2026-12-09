module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PrismRetraction
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized monomorphisms have the homotopy extension property

For a monomorphism `j : X ⟶ Y` of simplicial sets, every map `f : |Y| → Z` and every homotopy
`h : |X| × I → Z` starting at `f ∘ |j|` extend to a homotopy `H : |Y| × I → Z` starting at `f`
(`hep`).

Homotopies are handled as maps into the path space `C(I, Z)` (currying is a homeomorphism since
`I` is locally compact), so the extension is built cell by cell over Mathlib's relative skeleta
using the prism retraction `CellRetract.retr` and the pushout and coproduct universal properties
in `TopCat`, and then passed to the sequential colimit.
-/

open CategoryTheory Limits Opposite Topology Simplicial unitInterval

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace HEP

open RealizationPiZero ChainCoupling FiniteRealization ClosedMono CellForm CellRetract SSet
  SSet.relativeCellComplexOfMono

/-! ### Boundary points of the realized simplex -/

lemma mem_range_boundary {d : ℕ} (x : stdSimplex ℝ (Fin (d + 1))) (hx : ∃ i, x.1 i = 0) :
    stdSimplexHomeo.{u} d x ∈
      Set.range (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι) := by
  obtain ⟨i, hi⟩ := hx
  cases d with
  | zero =>
    exfalso
    have h1 := x.2.2
    have hi0 : x.1 0 = 0 := Subsingleton.elim i 0 ▸ hi
    rw [Fin.sum_univ_one, hi0] at h1
    exact zero_ne_one h1
  | succ d' =>
    have hsum : ∑ k, x.1 (i.succAbove k) = 1 := by
      have := x.2.2
      rw [Fin.sum_univ_succAbove _ i, hi, zero_add] at this
      exact this
    let y : stdSimplex ℝ (Fin (d' + 1)) := ⟨fun k => x.1 (i.succAbove k), fun k => x.2.1 _, hsum⟩
    have hxy : stdSimplex.map (SimplexCategory.δ i).toOrderHom y = x := by
      ext j
      by_cases hj : j = i
      · subst hj
        rw [map_apply_eq_zero (f := ⇑(SimplexCategory.δ j).toOrderHom) _
          fun k => Fin.succAbove_ne j k]
        exact hi.symm
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        exact map_apply_of_injective (f := (SimplexCategory.δ i).toOrderHom)
          (Fin.succAbove_right_injective (p := i)) y k
    have hmem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) ∈
        (∂Δ[d' + 1] : (Δ[d' + 1] : SSet.{u}).Subcomplex).obj (op ⦋d'⦌) :=
      (SSet.mem_boundary_iff_notMem_range _).2 ⟨i, fun ⟨k, hk⟩ => Fin.succAbove_ne i k hk⟩
    refine ⟨simplex (K := ((∂Δ[d' + 1] : (Δ[d' + 1] : SSet.{u}).Subcomplex) : SSet.{u}))
      (Subtype.mk _ hmem) y, ?_⟩
    refine (toTop_ι_simplex _ (Subtype.mk _ hmem) y).trans ?_
    change stdSimplexHomeo _ (stdSimplex.map (SSet.stdSimplex.objEquiv.{u}
      (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ i))).toOrderHom y) = _
    rw [Equiv.apply_symm_apply, hxy]

lemma exists_zero_of_mem_range {d : ℕ} (x : stdSimplex ℝ (Fin (d + 1)))
    (hx : stdSimplexHomeo.{u} d x ∈
      Set.range (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι)) :
    ∃ i, x.1 i = 0 := by
  by_contra h
  push Not at h
  exact not_mem_range_boundary x (fun i => lt_of_le_of_ne (x.2.1 i) (h i).symm) hx

/-! ### Extension over one cell -/

variable {Z : Type u} [TopologicalSpace Z]

/-- **Cell extension**: a homotopy on `|∂Δ[d]|` starting at the restriction of a map on
`|Δ[d]|` extends over `|Δ[d]|`. -/
theorem cell_ext {d : ℕ} (u' : C(|(∂Δ[d] : SSet.{u})|, C(I, Z))) (v : C(|(Δ[d] : SSet.{u})|, Z))
    (huv : ∀ y, u' y 0 = v (SSet.toTop.map (∂Δ[d]).ι y)) :
    ∃ E : C(|(Δ[d] : SSet.{u})|, C(I, Z)),
      (∀ y, E (SSet.toTop.map (∂Δ[d]).ι y) = u' y) ∧ ∀ x, E x 0 = v x := by
  classical
  let sh := stdSimplexHomeo.{u} d
  let e := (isClosedEmbedding_toTop_boundary.{u} d).isEmbedding.toHomeomorph
  have he : ∀ w, ((e w : Set.range _) : |(Δ[d] : SSet.{u})|) = SSet.toTop.map (∂Δ[d]).ι w :=
    fun _ => rfl
  let Φ : D (n := d) → Z := fun p =>
    if h : sh p.1 ∈ Set.range (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι) then
      u' (e.symm ⟨sh p.1, h⟩) p.2 else v (sh p.1)
  have hA : ∀ p : D (n := d), (p.2 : ℝ) = 0 → Φ p = v (sh p.1) := by
    intro p hp
    have hp0 : p.2 = 0 := Subtype.ext hp
    simp only [Φ]
    split_ifs with h
    · rw [hp0, huv, ← he, Homeomorph.apply_symm_apply]
    · rfl
  have hcontA : ContinuousOn Φ (Set.ofPred fun p : D (n := d) => (p.2 : ℝ) = 0) :=
    (v.continuous.comp (sh.continuous.comp continuous_fst)).continuousOn.congr
      fun p hp => hA p hp
  have hB : ∀ p : D (n := d), (∃ i, p.1.1 i = 0) →
      sh p.1 ∈ Set.range (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι) :=
    fun p hp => mem_range_boundary p.1 hp
  have hcontB : ContinuousOn Φ (Set.ofPred fun p : D (n := d) => ∃ i, p.1.1 i = 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Set.domRestrict (Set.ofPred fun p : D (n := d) => ∃ i, p.1.1 i = 0) Φ =
        fun q => u' (e.symm ⟨sh q.1.1, hB q.1 q.2⟩) q.1.2 := by
      funext q
      change Φ q.1 = _
      exact dite_eq_left_of_eq_true (eq_true (hB q.1 q.2))
    rw [this]
    refine continuous_eval.comp
      ((u'.continuous.comp (e.symm.continuous.comp ?_)).prodMk
        (continuous_snd.comp continuous_subtype_val))
    exact (sh.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  have hclA : IsClosed (Set.ofPred fun p : D (n := d) => (p.2 : ℝ) = 0) :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
  have hclB : IsClosed (Set.ofPred fun p : D (n := d) => ∃ i, p.1.1 i = 0) := by
    have : (Set.ofPred fun p : D (n := d) => ∃ i, p.1.1 i = 0) = ⋃ i, (Set.ofPred fun p : D (n := d) => p.1.1 i = 0) := by
      ext p
      simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
        continuous_const
  have hcont : ContinuousOn Φ box := hcontA.union_of_isClosed hcontB hclA hclB
  let F : |(Δ[d] : SSet.{u})| × I → Z := fun q => Φ (retr (sh.symm q.1, q.2))
  have hF : Continuous F := hcont.comp_continuous
    (retr.continuous.comp ((sh.symm.continuous.comp continuous_fst).prodMk continuous_snd))
    fun q => retr_mem_box _
  refine ⟨ContinuousMap.curry ⟨F, hF⟩, fun y => ?_, fun x => ?_⟩
  · ext t
    change Φ (retr (sh.symm (SSet.toTop.map (∂Δ[d]).ι y), t)) = u' y t
    have hmem : sh (sh.symm (SSet.toTop.map (∂Δ[d]).ι y)) ∈
        Set.range (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι) := by
      rw [Homeomorph.apply_symm_apply]
      exact ⟨y, rfl⟩
    rw [retr_of_mem_box (Or.inr (exists_zero_of_mem_range (sh.symm _) hmem))]
    simp only [Φ, hmem, ↓reduceDIte]
    congr 2
    apply e.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    exact (Homeomorph.apply_symm_apply sh _).trans (he y).symm
  · change Φ (retr (sh.symm x, 0)) = v x
    rw [retr_of_mem_box (Or.inl rfl), hA _ rfl, Homeomorph.apply_symm_apply]

/-! ### One skeletal stage -/

variable {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j]

omit [Mono j] in
theorem stage (d : ℕ) (f : C(|Y|, Z)) (H : C(|(skeletonOfMono j d : SSet.{u})|, C(I, Z)))
    (hH : ∀ q, H q 0 = f (SSet.toTop.map (skeletonOfMono j d).ι q)) :
    ∃ H' : C(|(skeletonOfMono j (d + 1) : SSet.{u})|, C(I, Z)),
      (∀ q, H' (SSet.toTop.map (r j d) q) = H q) ∧
        ∀ p, H' p 0 = f (SSet.toTop.map (skeletonOfMono j (d + 1)).ι p) := by
  have hmap : ∀ c : Cell j d, ∀ x, SSet.toTop.map (skeletonOfMono j (d + 1)).ι
      (SSet.toTop.map (b j d) (SSet.toTop.map c.ιSigmaStdSimplex x)) = SSet.toTop.map c.map x := by
    intro c x
    change (SSet.toTop.map _ ≫ SSet.toTop.map _ ≫ SSet.toTop.map _) x = _
    rw [← Functor.map_comp, ← Functor.map_comp, Cell.ι_b_ι]
  have hbd : ∀ c : Cell j d, ∀ y, SSet.toTop.map (skeletonOfMono j d).ι
      (SSet.toTop.map (t j d) (SSet.toTop.map c.ιSigmaBoundary y)) =
        SSet.toTop.map c.map (SSet.toTop.map (∂Δ[d]).ι y) := by
    intro c y
    change (SSet.toTop.map _ ≫ SSet.toTop.map _ ≫ SSet.toTop.map _) y =
      (SSet.toTop.map _ ≫ SSet.toTop.map _) y
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, Cell.ι_t_ι_eq_ι_l_b_ι,
      Cell.ι_b_ι]
  have : ∀ c : Cell j d, ∃ E : C(|(Δ[d] : SSet.{u})|, C(I, Z)),
      (∀ y, E (SSet.toTop.map (∂Δ[d]).ι y) =
        H (SSet.toTop.map (t j d) (SSet.toTop.map c.ιSigmaBoundary y))) ∧
        ∀ x, E x 0 = f (SSet.toTop.map c.map x) := by
    intro c
    exact cell_ext ((H.comp (SSet.toTop.map (t j d)).hom).comp
      (SSet.toTop.map c.ιSigmaBoundary).hom) (f.comp (SSet.toTop.map c.map).hom)
      (fun y => (hH _).trans (congrArg f (hbd c y)))
  choose E hE₁ hE₂ using this
  let hΔ := isColimitOfPreserves SSet.toTop
    (colimit.isColimit (Discrete.functor fun _ : Cell j d => (Δ[d] : SSet.{u})))
  let P : TopCat.{u} := TopCat.of C(I, Z)
  let cc : Cocone (Discrete.functor (fun _ : Cell j d => (Δ[d] : SSet.{u})) ⋙ SSet.toTop) :=
    { pt := P
      ι := Discrete.natTrans fun c => TopCat.ofHom (E c.as) }
  let Eh := hΔ.desc cc
  have hEι : ∀ (c : Cell j d) x, Eh (SSet.toTop.map c.ιSigmaStdSimplex x) = E c x :=
    fun c x => ConcreteCategory.congr_hom (hΔ.fac cc ⟨c⟩) x
  have w : SSet.toTop.map (t j d) ≫ TopCat.ofHom H = SSet.toTop.map (l j d) ≫ Eh := by
    let hB := isColimitOfPreserves SSet.toTop
      (colimit.isColimit (Discrete.functor fun _ : Cell j d => (∂Δ[d] : SSet.{u})))
    apply hB.hom_ext
    rintro ⟨c⟩
    apply ConcreteCategory.hom_ext
    intro q
    change H (SSet.toTop.map (t j d) (SSet.toTop.map c.ιSigmaBoundary q)) =
      Eh (SSet.toTop.map (l j d) (SSet.toTop.map c.ιSigmaBoundary q))
    have hl := ConcreteCategory.congr_hom (congrArg SSet.toTop.map (Cell.ι_l c)) q
    simp only [Functor.map_comp] at hl
    change SSet.toTop.map (l j d) (SSet.toTop.map c.ιSigmaBoundary q) =
      SSet.toTop.map c.ιSigmaStdSimplex (SSet.toTop.map (∂Δ[d]).ι q) at hl
    rw [hl, hEι, hE₁]
  let hP := (isPushout j d).map SSet.toTop
  let G := hP.desc (TopCat.ofHom H) Eh w
  refine ⟨G.hom, fun q => ConcreteCategory.congr_hom (hP.inl_desc (TopCat.ofHom H) Eh w) q,
    fun p => ?_⟩
  have hT := hP.map (forget TopCat.{u})
  rcases Types.eq_or_eq_of_isPushout hT p with ⟨q, rfl⟩ | ⟨z, rfl⟩
  · change G (SSet.toTop.map (r j d) q) 0 = _
    rw [show G (SSet.toTop.map (r j d) q) = H q from
      ConcreteCategory.congr_hom (hP.inl_desc (TopCat.ofHom H) Eh w) q, hH]
    congr 1
    change _ = (SSet.toTop.map (r j d) ≫ SSet.toTop.map _) q
    rw [← Functor.map_comp, Subcomplex.homOfLE_ι]
  · let hΔ' := isColimitOfPreserves SSet.toTop
      (colimit.isColimit (Discrete.functor fun _ : Cell j d => (Δ[d] : SSet.{u})))
    obtain ⟨⟨c⟩, x, rfl⟩ := jointly_surjective hΔ' z
    have hG : G (SSet.toTop.map (b j d) (SSet.toTop.map c.ιSigmaStdSimplex x)) = E c x :=
      (ConcreteCategory.congr_hom (hP.inr_desc (TopCat.ofHom H) Eh w) _).trans (hEι c x)
    change G (SSet.toTop.map (b j d) (SSet.toTop.map c.ιSigmaStdSimplex x)) 0 =
      f (SSet.toTop.map (skeletonOfMono j (d + 1)).ι
        (SSet.toTop.map (b j d) (SSet.toTop.map c.ιSigmaStdSimplex x)))
    rw [hG, hE₂, hmap]

/-! ### The homotopy extension property -/

/-- Homotopy extension in path-space form. -/
theorem hep_path (f : C(|Y|, Z)) (h : C(|X|, C(I, Z))) (h0 : ∀ x, h x 0 = f (SSet.toTop.map j x)) :
    ∃ H : C(|Y|, C(I, Z)), (∀ y, H y 0 = f y) ∧ ∀ x, H (SSet.toTop.map j x) = h x := by
  let R := relativeCellComplexOfMono j
  let P : TopCat.{u} := TopCat.of C(I, Z)
  have hinc : ∀ n q, SSet.toTop.map (R.incl.app n) q = SSet.toTop.map (skeletonOfMono j n).ι q :=
    fun _ _ => rfl
  have hfac : ∀ x, SSet.toTop.map j x =
      SSet.toTop.map (R.incl.app ⊥) (SSet.toTop.map R.isoBot.inv x) := by
    intro x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, R.fac]
  let H₀ : {H : C(|(skeletonOfMono j 0 : SSet.{u})|, C(I, Z)) //
      ∀ q, H q 0 = f (SSet.toTop.map (skeletonOfMono j 0).ι q)} :=
    ⟨h.comp (SSet.toTop.map R.isoBot.hom).hom, fun q => by
      change h (SSet.toTop.map R.isoBot.hom q) 0 = _
      rw [h0, hfac]
      congr 2
      exact ConcreteCategory.congr_hom (SSet.toTop.mapIso R.isoBot).hom_inv_id q⟩
  let ext : ∀ n, {H : C(|(skeletonOfMono j n : SSet.{u})|, C(I, Z)) //
      ∀ q, H q 0 = f (SSet.toTop.map (skeletonOfMono j n).ι q)} :=
    fun n => Nat.rec H₀ (fun n H => ⟨Classical.choose (stage j n f H.1 H.2),
      (Classical.choose_spec (stage j n f H.1 H.2)).2⟩) n
  have hstep : ∀ n z, (ext (n + 1)).1 (SSet.toTop.map (r j n) z) = (ext n).1 z :=
    fun n => (Classical.choose_spec (stage j n f (ext n).1 (ext n).2)).1
  have hle : ∀ m n (hmn : m ≤ n) z,
      (ext n).1 ((R.F ⋙ SSet.toTop).map (homOfLE hmn) z) = (ext m).1 z := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      intro z
      rw [show (homOfLE (le_refl m) : m ⟶ m) = 𝟙 m from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id]
      rfl
    | succ n hmn ih =>
      intro z
      rw [show (homOfLE (hmn.trans (Nat.le_succ n)) : m ⟶ n + 1) =
        homOfLE hmn ≫ homOfLE (Nat.le_succ n) from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
      exact (hstep n _).trans (ih z)
  let cc : Cocone (R.F ⋙ SSet.toTop) :=
    { pt := P
      ι := { app := fun n => TopCat.ofHom (ext n).1
             naturality := fun m n g => by
               apply ConcreteCategory.hom_ext
               intro z
               change (ext n).1 ((R.F ⋙ SSet.toTop).map g z) = (ext m).1 z
               rw [show g = homOfLE (leOfHom g) from Subsingleton.elim _ _, hle] } }
  let hc := isColimitOfPreserves SSet.toTop R.isColimit
  let Hc := hc.desc cc
  have hHc : ∀ n q, Hc (SSet.toTop.map (R.incl.app n) q) = (ext n).1 q :=
    fun n q => ConcreteCategory.congr_hom (hc.fac cc n) q
  refine ⟨Hc.hom, fun y => ?_, fun x => ?_⟩
  · obtain ⟨n, q, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget TopCat.{u}) hc) y
    change Hc (SSet.toTop.map (R.incl.app n) q) 0 = f (SSet.toTop.map (R.incl.app n) q)
    rw [hHc]
    exact ((ext n).2 q).trans (congrArg f (hinc n q).symm)
  · change Hc (SSet.toTop.map j x) = h x
    rw [hfac, hHc]
    change h (SSet.toTop.map R.isoBot.hom (SSet.toTop.map R.isoBot.inv x)) = h x
    exact congrArg h (ConcreteCategory.congr_hom (SSet.toTop.mapIso R.isoBot).inv_hom_id x)

/-- **The homotopy extension property for realized monomorphisms.** -/
theorem hep (f : C(|Y|, Z)) (h : C(|X| × I, Z)) (h0 : ∀ x, h (x, 0) = f (SSet.toTop.map j x)) :
    ∃ H : C(|Y| × I, Z), (∀ y, H (y, 0) = f y) ∧ ∀ x t, H (SSet.toTop.map j x, t) = h (x, t) := by
  obtain ⟨H, hH0, hHj⟩ := hep_path j f (ContinuousMap.curry h) h0
  refine ⟨ContinuousMap.uncurry H, fun y => hH0 y, fun x t => ?_⟩
  change H (SSet.toTop.map j x) t = h (x, t)
  rw [hHj]
  rfl

end HEP

end StableAdams.GammaSpaceHomotopyTheory
