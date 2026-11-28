module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.TietzeExtension
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.SimplexProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realizations are Hausdorff

* `extension`: for a monomorphism `j : X ⟶ Y`, every continuous `φ : |X| → ℝ` extends along
  `|j|` (Tietze extension cell by cell over Mathlib's relative skeleta of `j`, then passage to
  the sequential colimit);
* `t2Space`: `|K|` is Hausdorff for every simplicial set `K`: two points lie in a finite
  subcomplex, whose realization is compact Hausdorff, so Urysohn's lemma separates them there,
  and the separating function extends to `|K|`.

Here `|K|` is Mathlib's
realization.
-/

open CategoryTheory Limits Opposite Topology Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Hausdorff

open RealizationPiZero FiniteRealization ClosedMono CompactFactor SSet
  SSet.relativeCellComplexOfMono

/-- The real line in `TopCat.{u}`. -/
abbrev Rl : TopCat.{u} := TopCat.of (ULift.{u} ℝ)

/-- A real function as a morphism to `Rl`. -/
def upHom {Z : TopCat.{u}} (g : C(Z, ℝ)) : Z ⟶ Rl.{u} :=
  TopCat.ofHom ⟨fun z => ULift.up (g z), continuous_uliftUp.comp g.continuous⟩

/-- A morphism to `Rl` as a real function. -/
def downMap {Z : TopCat.{u}} (h : Z ⟶ Rl.{u}) : C(Z, ℝ) :=
  ⟨fun z => (h z).down, continuous_uliftDown.comp h.hom.continuous⟩

section Stage

variable {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j]

omit [Mono j] in
/-- One cell-attaching stage: real functions extend from `|K^{<d}|` to `|K^{<d+1}|`. -/
theorem stage (d : ℕ) (g : C(|(skeletonOfMono j d : SSet.{u})|, ℝ)) :
    ∃ G : C(|(skeletonOfMono j (d + 1) : SSet.{u})|, ℝ),
      ∀ z, G (SSet.toTop.map (r j d) z) = g z := by
  have hE := isClosedEmbedding_toTop_boundary.{u} d
  have := compactSpace_of_finite (Δ[d] : SSet.{u})
  have : ∀ c : Cell j d, ∃ e : C(|(Δ[d] : SSet.{u})|, ℝ),
      ∀ q, e (SSet.toTop.map (∂Δ[d]).ι q) =
        g (SSet.toTop.map (t j d) (SSet.toTop.map c.ιSigmaBoundary q)) := by
    intro c
    obtain ⟨e, he⟩ := ContinuousMap.exists_extension' hE
      ((g.comp (SSet.toTop.map (t j d)).hom).comp (SSet.toTop.map c.ιSigmaBoundary).hom)
    exact ⟨e, fun q => congrFun he q⟩
  choose e he using this
  let hΔ := isColimitOfPreserves SSet.toTop
    (colimit.isColimit (Discrete.functor fun _ : Cell j d => (Δ[d] : SSet.{u})))
  let cc : Cocone (Discrete.functor (fun _ : Cell j d => (Δ[d] : SSet.{u})) ⋙ SSet.toTop) :=
    { pt := Rl.{u}
      ι := Discrete.natTrans fun c => upHom (e c.as) }
  let E := hΔ.desc cc
  have hEι : ∀ (c : Cell j d) y, E (SSet.toTop.map c.ιSigmaStdSimplex y) = ULift.up (e c y) :=
    fun c y => ConcreteCategory.congr_hom (hΔ.fac cc ⟨c⟩) y
  have w : SSet.toTop.map (t j d) ≫ upHom g = SSet.toTop.map (l j d) ≫ E := by
    let hB := isColimitOfPreserves SSet.toTop
      (colimit.isColimit (Discrete.functor fun _ : Cell j d => (∂Δ[d] : SSet.{u})))
    apply hB.hom_ext
    rintro ⟨c⟩
    apply ConcreteCategory.hom_ext
    intro q
    change ULift.up (g (SSet.toTop.map (t j d) (SSet.toTop.map c.ιSigmaBoundary q))) =
      E (SSet.toTop.map (l j d) (SSet.toTop.map c.ιSigmaBoundary q))
    have hl := ConcreteCategory.congr_hom (congrArg SSet.toTop.map (Cell.ι_l c)) q
    simp only [Functor.map_comp] at hl
    change SSet.toTop.map (l j d) (SSet.toTop.map c.ιSigmaBoundary q) =
      SSet.toTop.map c.ιSigmaStdSimplex (SSet.toTop.map (∂Δ[d]).ι q) at hl
    rw [hl, hEι, he]
  let hP := (isPushout j d).map SSet.toTop
  refine ⟨downMap (hP.desc (upHom g) E w), fun z => ?_⟩
  have := ConcreteCategory.congr_hom (hP.inl_desc (upHom g) E w) z
  exact congrArg ULift.down this

/-- **Real functions extend along realized monomorphisms.** -/
theorem extension (φ : C(|X|, ℝ)) : ∃ Φ : C(|Y|, ℝ), ∀ x, Φ (SSet.toTop.map j x) = φ x := by
  let R := relativeCellComplexOfMono j
  let φ₀ : C(|(skeletonOfMono j 0 : SSet.{u})|, ℝ) := φ.comp (SSet.toTop.map R.isoBot.hom).hom
  let ext : ∀ n, C(|(skeletonOfMono j n : SSet.{u})|, ℝ) :=
    fun n => Nat.rec φ₀ (fun n g => Classical.choose (stage j n g)) n
  have hstep : ∀ n z, ext (n + 1) (SSet.toTop.map (r j n) z) = ext n z :=
    fun n => Classical.choose_spec (stage j n (ext n))
  have hle : ∀ m n (h : m ≤ n) z,
      ext n ((R.F ⋙ SSet.toTop).map (homOfLE h) z) = ext m z := by
    intro m n h
    induction n, h using Nat.le_induction with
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
    { pt := Rl.{u}
      ι := { app := fun n => upHom (ext n)
             naturality := fun m n f => by
               apply ConcreteCategory.hom_ext
               intro z
               change ULift.up (ext n ((R.F ⋙ SSet.toTop).map f z)) = ULift.up (ext m z)
               rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _, hle] } }
  let hc := isColimitOfPreserves SSet.toTop R.isColimit
  refine ⟨downMap (hc.desc cc), fun x => ?_⟩
  have hfac : SSet.toTop.map j x =
      SSet.toTop.map (R.incl.app ⊥) (SSet.toTop.map R.isoBot.inv x) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, R.fac]
  rw [hfac]
  have h0 := ConcreteCategory.congr_hom (hc.fac cc ⊥) (SSet.toTop.map R.isoBot.inv x)
  refine (congrArg ULift.down h0).trans ?_
  change φ (SSet.toTop.map R.isoBot.hom (SSet.toTop.map R.isoBot.inv x)) = φ x
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]
  rfl

end Stage

/-- **Every realization is Hausdorff.** -/
instance t2Space (K : SSet.{u}) : T2Space |K| := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨n, s, t, rfl⟩ := exists_simplex x
  obtain ⟨n', s', t', rfl⟩ := exists_simplex y
  let A : K.Subcomplex := ⨆ b : Bool, if b then Subcomplex.ofSimplex s else Subcomplex.ofSimplex s'
  have hA : (A : SSet.{u}).Finite := (finite_iSup_iff _).2 fun b => by
    cases b
    · exact (inferInstance : (Subcomplex.ofSimplex s' : SSet.{u}).Finite)
    · exact (inferInstance : (Subcomplex.ofSimplex s : SSet.{u}).Finite)
  have hs : s ∈ A.obj _ := (le_iSup (fun b : Bool => if b then Subcomplex.ofSimplex s
    else Subcomplex.ofSimplex s') true) _ (Subcomplex.mem_ofSimplex_obj s)
  have hs' : s' ∈ A.obj _ := (le_iSup (fun b : Bool => if b then Subcomplex.ofSimplex s
    else Subcomplex.ofSimplex s') false) _ (Subcomplex.mem_ofSimplex_obj s')
  rw [simplex_eq_ι (A := A) (Subtype.mk s hs), simplex_eq_ι (A := A) (Subtype.mk s' hs')] at hxy ⊢
  have := t2Space_of_finite (A : SSet.{u})
  have := compactSpace_of_finite (A : SSet.{u})
  have hne : simplex (K := (A : SSet.{u})) (Subtype.mk s hs) t ≠
      simplex (K := (A : SSet.{u})) (Subtype.mk s' hs') t' := fun h => hxy (congrArg _ h)
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.2 hne)
  obtain ⟨Φ, hΦ⟩ := extension A.ι f
  refine ⟨Φ ⁻¹' Set.Iio (1 / 2), Φ ⁻¹' Set.Ioi (1 / 2), isOpen_Iio.preimage Φ.continuous,
    isOpen_Ioi.preimage Φ.continuous, ?_, ?_, ?_⟩
  · change Φ _ < 1 / 2
    rw [hΦ, hf0 rfl]
    norm_num
  · change 1 / 2 < Φ _
    rw [hΦ, hf1 rfl]
    norm_num
  · rw [Set.disjoint_left]
    intro z h1 h2
    have h1' := Set.mem_Iio.1 (Set.mem_preimage.1 h1)
    have h2' := Set.mem_Ioi.1 (Set.mem_preimage.1 h2)
    linarith

end Hausdorff

end StableAdams.GammaSpaceHomotopyTheory
