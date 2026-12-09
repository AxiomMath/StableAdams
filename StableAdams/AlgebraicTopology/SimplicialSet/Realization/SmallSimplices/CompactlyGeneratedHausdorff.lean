module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CechColumn
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Category.CGWH.OpenSubspace
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.DiagonalWeakEquivalence
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Small simplices for compactly generated Hausdorff spaces

Let `X` be (`u`-)compactly generated and Hausdorff, and `𝒰` an open cover of `X`. Let
`q : Σ V ∈ 𝒰, V → X` be the cover map and `cechAug q` its concrete Čech nerve.

* `isCGWHSimplicial_cech`: every Čech level is CGWH (it is the union of the open pieces
  `{f | the summands of f are i}`, each homeomorphic to the open set `⋂ⱼ i j` of `X`);
* `isProper_cech`: the Čech nerve is proper: by the latching identification
  (`isClosedEmbedding_latchMap`, `latchHomeo`), only the HEP of the degenerate subspace is needed,
  and that subspace is clopen (it is cut out by the locally constant summand indices);
* every simplex of a Čech level is small (a simplex is connected, so it lies in one summand), so
  the row inclusions are isomorphisms;
* **`isWeak_smallSub_of_cgT2`**: the inclusion of `𝒰`-small singular simplices is a weak
  equivalence (from the column lemma `isWeak_diag_ψ_cech` and the comparison square).
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set Topology

namespace StableAdams.EtaleHomotopyType

namespace SmallSimplices

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SingDescent ConcreteCech

variable {X : Type u} [TopologicalSpace X] (𝒰 : Set (Set X))

/-- The total space of the cover. -/
abbrev Sg := Σ V : 𝒰, (V : Set X)

/-- **The cover map.** -/
def qC : C(Sg 𝒰, X) := ⟨fun z => z.2.1, continuous_sigma fun _ => continuous_subtype_val⟩

lemma qC_apply (z : Sg 𝒰) : qC 𝒰 z = z.2.1 := rfl

variable {𝒰}

lemma lev_ext {n : ℕ} {f : Fin (n + 1) → Sg 𝒰} (hf : f ∈ Lev (qC 𝒰) n) {a b : Fin (n + 1)}
    (h : (f a).1 = (f b).1) : f a = f b :=
  Sigma.subtype_ext h (lev_eq (qC 𝒰) hf a b)

/-- The summand indices of a Čech tuple. -/
def idx {n : ℕ} (f : Lev (qC 𝒰) n) : Fin (n + 1) → 𝒰 := fun j => (f.1 j).1

lemma isOpen_idx_preimage {n : ℕ} (S : Set (Fin (n + 1) → 𝒰)) :
    IsOpen (idx ⁻¹' S : Set (Lev (qC 𝒰) n)) := by
  have : (idx ⁻¹' S : Set (Lev (qC 𝒰) n)) = ⋃ i ∈ S, ⋂ j, {f | (f.1 j).1 = i j} := by
    ext f
    simp only [mem_preimage, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨i, hi, h⟩ => (funext h : idx f = i) ▸ hi⟩
  rw [this]
  refine isOpen_biUnion fun i _ => isOpen_iInter_of_finite fun j => ?_
  change IsOpen ((fun f : Lev (qC 𝒰) n => f.1 j) ⁻¹' (Sigma.fst ⁻¹' ({i j} : Set 𝒰)))
  exact (isOpen_sigma_fst_preimage (σ := fun V : 𝒰 => (V : Set X)) {i j}).preimage
    ((continuous_apply j).comp continuous_subtype_val)

lemma isClopen_idx_preimage {n : ℕ} (S : Set (Fin (n + 1) → 𝒰)) :
    IsClopen (idx ⁻¹' S : Set (Lev (qC 𝒰) n)) :=
  ⟨⟨by rw [← preimage_compl]; exact isOpen_idx_preimage _⟩, isOpen_idx_preimage S⟩

/-- The open piece of tuples with summands `i`, and its homeomorphism with `⋂ⱼ i j`. -/
def piece {n : ℕ} (i : Fin (n + 1) → 𝒰) : Set (Lev (qC 𝒰) n) := idx ⁻¹' {i}

/-- The open subset `⋂ⱼ i j` of `X`. -/
def inter {n : ℕ} (i : Fin (n + 1) → 𝒰) : Set X := {x | ∀ j, x ∈ (i j : Set X)}

lemma isOpen_inter (hopen : ∀ U ∈ 𝒰, IsOpen U) {n : ℕ} (i : Fin (n + 1) → 𝒰) :
    IsOpen (inter i) := by
  have : inter i = ⋂ j, (i j : Set X) := by ext; simp [inter]
  rw [this]
  exact isOpen_iInter_of_finite fun j => hopen _ (i j).2

/-- **A piece is homeomorphic to an open subset of `X`.** -/
def pieceHomeo {n : ℕ} (i : Fin (n + 1) → 𝒰) : piece i ≃ₜ inter i where
  toFun f := ⟨qC 𝒰 (f.1.1 0), fun j => by
    have h1 : (f.1.1 j).1 = i j := congrFun f.2 j
    have h2 := lev_eq (qC 𝒰) f.1.2 0 j
    rw [h2, ← h1]
    exact (f.1.1 j).2.2⟩
  invFun x := ⟨⟨fun j => ⟨i j, ⟨x.1, x.2 j⟩⟩, fun _ => rfl⟩, rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    exact Sigma.subtype_ext (congrFun f.2 j).symm (lev_eq (qC 𝒰) f.1.2 0 j)
  right_inv x := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ((qC 𝒰).continuous.comp ((continuous_apply 0).comp
      (continuous_subtype_val.comp continuous_subtype_val))) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    exact continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)

variable [UCompactlyGeneratedSpace.{u} X] [T2Space X]

omit [T2Space X] in
lemma uCG_piece (hopen : ∀ U ∈ 𝒰, IsOpen U) {n : ℕ} (i : Fin (n + 1) → 𝒰) :
    UCompactlyGeneratedSpace.{u} (piece i) := by
  have := CGOpen.uCG_of_isOpen (isOpen_inter hopen i)
  exact uCompactlyGeneratedSpace_of_coinduced (pieceHomeo i).symm.continuous
    (pieceHomeo i).symm.isQuotientMap.eq_coinduced

omit [T2Space X] in
lemma uCG_lev (hopen : ∀ U ∈ 𝒰, IsOpen U) (n : ℕ) : UCompactlyGeneratedSpace.{u} (Lev (qC 𝒰) n) := by
  refine CGOpen.uCG_of_openCover (range fun i : Fin (n + 1) → 𝒰 => piece i) ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact isOpen_idx_preimage _
  · refine eq_univ_of_forall fun f => ⟨piece (idx f), ⟨_, rfl⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact uCG_piece hopen i

variable (𝒰) in
/-- **The Čech nerve of an open cover is CGWH.** -/
theorem isCGWHSimplicial_cech (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    IsCGWHSimplicial (cechObj (qC 𝒰)) where
  cg n := uCG_lev hopen n.unop.len
  wh n := by
    have : T2Space ((cechObj (qC 𝒰)).obj n) := inferInstanceAs (T2Space (Lev (qC 𝒰) n.unop.len))
    exact StableAdams.ArithmeticFractureSquare.CWHEP.isWeakHausdorff_of_t2

/-! ### Properness -/

/-- The indices cutting out the degenerate tuples. -/
def degIdx (n : ℕ) : Set (Fin (n + 1) → 𝒰) :=
  {i | ∃ α : LatchIdx n, ∀ a b, α.hom.toOrderHom a = α.hom.toOrderHom b → i a = i b}

omit [UCompactlyGeneratedSpace.{u} X] [T2Space X] in
/-- **The degenerate subspace of the Čech nerve of a cover is cut out by indices.** -/
lemma degenUnion_eq (n : ℕ) :
    degenUnion (cechObj (qC 𝒰)) n = (idx ⁻¹' degIdx n : Set (Lev (qC 𝒰) n)) := by
  ext f
  simp only [degenUnion, mem_iUnion, mem_range]
  constructor
  · rintro ⟨α, g, rfl⟩
    exact ⟨α, fun a b h => by
      change (g.1 (α.hom.toOrderHom a)).1 = (g.1 (α.hom.toOrderHom b)).1
      rw [h]⟩
  · rintro ⟨α, hα⟩
    have hsurj : Function.Surjective α.hom.toOrderHom := by
      have := α.epi
      exact SimplexCategory.epi_iff_surjective.1 this
    let sec := Function.surjInv hsurj
    refine ⟨α, ⟨f.1 ∘ sec, lev_comp (qC 𝒰) sec f.2⟩, ?_⟩
    apply Subtype.ext
    funext a
    change f.1 (sec (α.hom.toOrderHom a)) = f.1 a
    refine lev_ext f.2 (hα _ _ ?_)
    exact Function.surjInv_eq hsurj _

variable (𝒰) in
/-- **The Čech nerve of an open cover is proper.** -/
theorem isProper_cech (hopen : ∀ U ∈ 𝒰, IsOpen U) : IsProperSimplicialSpace (cechObj (qC 𝒰)) := by
  intro n
  have hZ := isCGWHSimplicial_cech 𝒰 hopen
  refine ⟨isClosedEmbedding_latchMap n hZ, ?_⟩
  have h1 := hasHEP_incl_congr (X := (cechObj (qC 𝒰)).obj (op (SimplexCategory.mk n)))
    (degenUnion_eq n).symm
    (CGOpen.hasHEP_incl_of_isClopen (isClopen_idx_preimage (degIdx n)))
  have h3 := hasHEP_comp_homeo (latchHomeo n hZ) _ h1
  have e : (latchMap (cechObj (qC 𝒰)) n).hom =
      (StableAdams.ArithmeticFractureSquare.NDR.incl (degenUnion (cechObj (qC 𝒰)) n)).comp
        ⟨latchHomeo n hZ, (latchHomeo n hZ).continuous⟩ := by
    ext x; rfl
  rw [e]
  exact h3

/-! ### Every simplex of a Čech level is small -/

omit [UCompactlyGeneratedSpace.{u} X] [T2Space X] in
lemma small_all {m l : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj ((cechObj (qC 𝒰)).obj m)).obj l) :
    σ ∈ (rowSub (𝒰 : Set (Set (TopCat.of X))) (εC (qC 𝒰)) m).obj l := by
  let g := ((cechObj (qC 𝒰)).obj m).toSSetObjEquivSet l σ
  let i0 : stdSimplex ℝ (Fin (l.unop.len + 1)) → 𝒰 := fun y => ((g y).1 0).1
  have hloc : IsLocallyConstant i0 := fun S =>
    (isOpen_idx_preimage {i | i 0 ∈ S}).preimage g.continuous
  obtain ⟨y₀⟩ : Nonempty (stdSimplex ℝ (Fin (l.unop.len + 1))) := inferInstance
  refine ⟨(i0 y₀ : Set X), (i0 y₀).2, fun y => ?_⟩
  change ((((cechObj (qC 𝒰)).obj m).toSSetObjEquiv l σ y).1 0).2.1 ∈ (i0 y₀ : Set X)
  rw [TopCat.toSSetObjEquiv_apply_eq,
    ← hloc.apply_eq_of_preconnectedSpace (Convexity.StdSimplex.toStdSimplexSet _ y) y₀]
  exact ((g (Convexity.StdSimplex.toStdSimplexSet _ y)).1 0).2.2

/-- A subcomplex containing every simplex has a weak equivalence as inclusion. -/
lemma isWeak_ι_of_forall {K : SSet.{u}} (A : K.Subcomplex) (h : ∀ n (x : K.obj n), x ∈ A.obj n) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence A.ι := by
  have : IsIso A.ι := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    exact ⟨fun a b hab => Subtype.ext hab, fun x => ⟨⟨x, h n x⟩, rfl⟩⟩
  exact isWeak_of_homeomorph (TopCat.homeoOfIso (asIso (SSet.toTop.map A.ι)))

variable (𝒰) in
/-- **Small simplices for a compactly generated Hausdorff space.** -/
theorem isWeak_smallSub_of_cgT2 (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = univ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (smallSub (T := TopCat.of X) 𝒰).ι := by
  have hsec : ∀ V ∈ (𝒰 : Set (Set (TopCat.of X))), ∃ sc : C(V, Sg 𝒰), ∀ x, qC 𝒰 (sc x) = (x : X) :=
    fun V hV => ⟨⟨fun x => ⟨⟨V, hV⟩, x⟩,
      continuous_sigmaMk (σ := fun W : 𝒰 => (W : Set X)) (i := ⟨V, hV⟩)⟩, fun _ => rfl⟩
  have hloc : ∀ t : X, ∃ U : Set X, IsOpen U ∧ t ∈ U ∧ ∃ sc : C(U, Sg 𝒰),
      ∀ x : U, qC 𝒰 (sc x) = (x : X) := by
    intro t
    have : t ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    obtain ⟨V, hV, ht⟩ := this
    exact ⟨V, hopen V hV, ht, hsec V hV⟩
  have hS : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug (εC (qC 𝒰))) :=
    (isWeak_singAug_iff _ (isCGWHSimplicial_cech 𝒰 hopen) (isProper_cech 𝒰 hopen)).2
      (isWeak_augQ_cechAug (qC 𝒰) hloc)
  have hcol := isWeak_diag_ψ_cech hsec
  have hι : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (smallι (𝒰 : Set (Set (TopCat.of X)))
      (εC (qC 𝒰)))) :=
    DiagonalWE.isWeak_diag_of_rowwise _ fun m => isWeak_ι_of_forall _ fun _ σ => small_all σ
  have sq := congrArg (fun φ => (SSet.toTop.map φ).hom) (square (𝒰 : Set (Set (TopCat.of X)))
    (εC (qC 𝒰)))
  simp only [Functor.map_comp, TopCat.hom_comp] at sq
  have hL : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((SSet.toTop.map (singAug (εC (qC 𝒰)))).hom.comp
      (SSet.toTop.map (diag.map (smallι (𝒰 : Set (Set (TopCat.of X))) (εC (qC 𝒰))))).hom) :=
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp hS hι
  rw [sq] at hL
  have hiso : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      (SSet.toTop.map (diagConst (smallSub (T := TopCat.of X) 𝒰).toSSet).hom).hom :=
    isWeak_of_homeomorph (TopCat.homeoOfIso (SSet.toTop.mapIso (diagConst _)))
  have hcol' : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      (SSet.toTop.map (diag.map (ψ (𝒰 : Set (Set (TopCat.of X))) (εC (qC 𝒰))))).hom := hcol
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_right hiso
    (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_right hcol' hL)

end SmallSimplices

end StableAdams.EtaleHomotopyType
