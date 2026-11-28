module

public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.AssemblyMap
import all Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.AlgebraicTopology.TopologicalSimplex
import all Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.CounitLoop
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The assembly map is a weak equivalence for connected `B`

For a Γ-space `B` the composite of the level-zero adjoint of `∇(Ω̃B)` with `Ω` of the
assembly map,

`|∇(Ω̃B)₀| → Ω|∇(Ω̃B)₁| → ΩΩ|∇B₁|`,

is **equal** (`asm_adjoint_eq`) to the composite

`|∇(Ω̃B)₀| → Ω|B(𝟏)| → ΩΩ|∇B₁| → ΩΩ|∇B₁|`

of the counit, `Ω` of the level-zero adjoint of `∇B`, and the transposition of the two loop
coordinates (`flipC`). The identity is checked on common product simplices
(`exists_common_simplex`) and reduces to the simplicial identity `ch_smashLeft`
(`B(x ∧ -)` followed by a chart is the structure map of `∇B` at level `0`).

Consequently (`asm_weak`): if `B` is special with path-connected `|B(𝟏)|` and `Ω̃B` is special
and grouplike (universe `0`, the scope of `realAdjoint_nabla_zero_weak`), the assembly
map `|∇(Ω̃B)₁| → Ω|∇B₁|` is a weak homotopy equivalence (`Ω` of it is weak by two-out-of-three,
both sides are path-connected, `isWeakHomotopyEquivalence_of_pathPost`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.Spectrum
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

/-! ### Transposition of double loops -/

section Flip

variable {X : Type u} [TopologicalSpace X] {x : X}

/-- The transpose `(s, t) ↦ Γ(t)(s)` of a double loop. -/
def flipPath (Γ : Path (Path.refl x) (Path.refl x)) : Path (Path.refl x) (Path.refl x) where
  toFun t :=
    { toFun := fun s => Γ s t
      continuous_toFun := (continuous_eval_const t).comp Γ.continuous
      source' := by simp
      target' := by simp }
  continuous_toFun := by
    refine Path.continuous_uncurry_iff.1 ?_
    exact continuous_eval.comp ((Γ.continuous.comp continuous_snd).prodMk continuous_fst)
  source' := by ext s; simp
  target' := by ext s; simp

lemma flipPath_apply (Γ : Path (Path.refl x) (Path.refl x)) (t s : I) :
    flipPath Γ t s = Γ s t := rfl

lemma flipPath_flipPath (Γ : Path (Path.refl x) (Path.refl x)) : flipPath (flipPath Γ) = Γ := by
  ext s t
  rfl

lemma continuous_flipPath : Continuous (flipPath (x := x)) := by
  refine Path.continuous_uncurry_iff.1 ?_
  refine Path.continuous_uncurry_iff.1 ?_
  have h : Continuous fun p : Path (Path.refl x) (Path.refl x) × I × I => (p.1 p.2.2) p.2.1 :=
    continuous_eval.comp ((continuous_eval.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd))).prodMk (continuous_fst.comp continuous_snd))
  refine (h.comp (f := fun q : (Path (Path.refl x) (Path.refl x) × I) × I => (q.1.1, q.1.2, q.2))
    ?_)
  exact (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk
    continuous_snd)

/-- **The transposition of the two loop coordinates** is a homeomorphism. -/
def flipHomeo : Path (Path.refl x) (Path.refl x) ≃ₜ Path (Path.refl x) (Path.refl x) where
  toFun := flipPath
  invFun := flipPath
  left_inv := flipPath_flipPath
  right_inv := flipPath_flipPath
  continuous_toFun := continuous_flipPath
  continuous_invFun := continuous_flipPath

/-- The transposition as a continuous map. -/
def flipC : C(Path (Path.refl x) (Path.refl x), Path (Path.refl x) (Path.refl x)) :=
  ⟨flipPath, continuous_flipPath⟩

lemma flipC_weak : IsWeakHomotopyEquivalence (flipC (x := x)) := by
  have h := IsWeakHomotopyEquivalence.of_homeomorph (flipHomeo (x := x))
  exact h

end Flip

/-! ### The counit on characteristic maps -/

lemma counit_simplex (Y : TopCat.{u}) {n : ℕ} (y : (TopCat.toSSet.obj Y) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    (sSetTopAdj.counit.app Y) (simplex y t) = (Y.toSSetObjEquivSet _ y) t := by
  have h := adj_simplex (𝟙 (TopCat.toSSet.obj Y)) y t
  rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

/-! ### The chart identity -/

variable (B : GammaSpace.{u})

/-- The level-zero structure map of `∇B`, typed into `∇B₁`. -/
def stB : toSSet.obj (B.nablaLevel 0) ⊗ (Δ[1] : SSet.{u}) ⟶ N1 B := B.nabla.structSimplicial 0

/-- `B(c ∧ -) : B(𝟏) → B(S¹ₙ ∧ 𝟏)`, typed into the row. -/
def slB (n : ℕ) (c : (circle.obj (op ⦋n⦌)).Elt) : toSSet.obj (B.obj.obj (FinPt.of 1)) ⟶ Row B n :=
  toSSet.map (B.obj.map (FinPt.smashLeft (circle.obj (op ⦋n⦌)) c (FinPt.of 1)))

/-- **`B(c ∧ -)` followed by a chart is the level-zero structure map of `∇B`.** -/
lemma ch_smashLeft (n : ℕ) (e : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (slB B n (CircleQuotient.quot.app (op ⦋n⦌) e).down ⊗ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
        ch B n =
      (toSSet.map B.nablaZeroIso.inv ⊗ₘ SSet.yonedaEquiv.symm e) ≫ stB B := by
  ext r ⟨b, γ⟩
  change B.act ((sphere 1).map (SSet.stdSimplex.objEquiv γ).op) r
      (B.act (FinPt.smashLeft (circle.obj (op ⦋n⦌)) (CircleQuotient.quot.app (op ⦋n⦌) e).down
        (FinPt.of 1)) r b) =
    B.act (FinPt.smashLeft (circle.obj r) (CircleQuotient.quot.app r
      ((SSet.yonedaEquiv.symm e).app r γ)).down ((sphere 0).obj r)) r b
  refine (GammaSpace.act_comp B _ _ r b).symm.trans (congrArg (fun h => B.act h r b) ?_)
  have hq : (CircleQuotient.quot.app r ((SSet.yonedaEquiv.symm e).app r γ)).down =
      (circle.map (SSet.stdSimplex.objEquiv γ).op).toFun
        (CircleQuotient.quot.app (op ⦋n⦌) e).down := by
    have h := ConcreteCategory.congr_hom
      (CircleQuotient.quot.naturality (SSet.stdSimplex.objEquiv γ).op) e
    exact congrArg ULift.down h
  rw [hq]
  exact (FinPt.smashLeft_naturality (circle.map (SSet.stdSimplex.objEquiv γ).op)
    (𝟙 (FinPt.of 1)) _).trans (Category.id_comp _)

/-! ### The identity `Ω(asm) ∘ α' = flip ∘ Ω(α ∘ ζ) ∘ ε` -/

/-- A simplex of `∇(Ω̃B)₀` as a singular simplex of `Ω|B(𝟏)|`. -/
def xPath {n : ℕ} (x : (toSSet.obj ((OmB B).nablaLevel 0)) _⦋n⦌) :
    C(stdSimplex ℝ (Fin (n + 1)),
      Path (realBase (B.obj.obj (FinPt.of 1))) (realBase (B.obj.obj (FinPt.of 1)))) :=
  TopCat.toSSetObjEquivSet (TopCat.of (Path (realBase (B.obj.obj (FinPt.of 1)))
    (realBase (B.obj.obj (FinPt.of 1))))) (op ⦋n⦌) x

/-- The counit `|∇(Ω̃B)₀| → Ω|B(𝟏)|`. -/
def epsO : C(|toSSet.obj ((OmB B).nablaLevel 0)|,
    Path (realBase (B.obj.obj (FinPt.of 1))) (realBase (B.obj.obj (FinPt.of 1)))) :=
  (OmegaSpectrumReplacement.epsP (loop (OmegaSpectrumReplacement.rp (B.obj.obj (FinPt.of 1))))).f.comp
    (SSet.toTop.map (toSSet.map (OmB B).nablaZeroIso.hom)).hom

lemma epsO_simplex {n : ℕ} (x : (toSSet.obj ((OmB B).nablaLevel 0)) _⦋n⦌)
    (w : stdSimplex ℝ (Fin (n + 1))) :
    epsO B (simplex x w) = xPath B x w := by
  change (sSetTopAdj.counit.app _) (SSet.toTop.map (toSSet.map (OmB B).nablaZeroIso.hom)
    (simplex x w)) = _
  rw [simplex_naturality]
  exact counit_simplex _ _ w

/-- `α ∘ ζ : |B(𝟏)| → Ω|∇B₁|`, the level-zero adjoint of `∇B` on `B(𝟏)`. -/
def adjB : C(|toSSet.obj (B.obj.obj (FinPt.of 1))|, Path (b1 B) (b1 B)) :=
  (B.nabla.realAdjoint 0).comp (SSet.toTop.map (toSSet.map B.nablaZeroIso.inv)).hom

lemma adjB_base : adjB B (realBase _) = Path.refl (b1 B) := by
  change B.nabla.realAdjoint 0 (SSet.toTop.map (toSSet.map B.nablaZeroIso.inv) (realBase _)) = _
  rw [Spectrum.realBase_naturality]
  exact (B.nabla.alphaHom 0).map_pt

/-- **The pointwise two-shift identity.** -/
theorem asm_realStruct (z : |toSSet.obj ((OmB B).nablaLevel 0)|) (s t : I) :
    asm B ((OmB B).nabla.realStruct 0 (z, s)) t =
      B.nabla.realStruct 0 (SSet.toTop.map (toSSet.map B.nablaZeroIso.inv) (epsO B z t), s) := by
  obtain ⟨n, x, e, w, rfl, he⟩ := exists_common_simplex z (Spectrum.intervalHomeo.{u} s)
  have hL : (OmB B).nabla.realStruct 0 (simplex x w, s) =
      simplex (((OmB B).nabla.structSimplicial 0).app _ (x, e)) w := by
    change SSet.toTop.map ((OmB B).nabla.structSimplicial 0)
      ((coordEquiv _ _).symm (simplex x w, Spectrum.intervalHomeo s)) = _
    rw [← he]
    exact (congrArg (SSet.toTop.map ((OmB B).nabla.structSimplicial 0))
      (coord_symm_simplex (K := toSSet.obj ((OmB B).nablaLevel 0)) (L := Δ[1])
        (show (toSSet.obj ((OmB B).nablaLevel 0) ⊗ Δ[1]) _⦋n⦌ from (x, e)) w)).trans
      (simplex_naturality _ _ _)
  have he' : SSet.toTop.map (SSet.yonedaEquiv.symm e) (stdSimplexHomeo n w) =
      Spectrum.intervalHomeo s := by
    rw [← he, stdSimplexHomeo_eq, simplex_naturality]
    exact congrArg (fun z => simplex z w) (SSet.yonedaEquiv.apply_symm_apply e)
  set p := xPath B x w t with hp
  set h := stdSimplexHomeo n w with hh
  calc asm B ((OmB B).nabla.realStruct 0 (simplex x w, s)) t
      = asm B (simplex (((OmB B).nabla.structSimplicial 0).app _ (x, e)) w) t := by rw [hL]
    _ = rc B n ((sEq B n (((OmB B).nabla.structSimplicial 0).app _ (x, e)) w) t, h) :=
        asm_simplex B _ w t
    _ = SSet.toTop.map (ch B n) ((coordEquiv _ _).symm
          (SSet.toTop.map (slB B n (CircleQuotient.quot.app (op ⦋n⦌) e).down) p,
          SSet.toTop.map (𝟙 (Δ[n] : SSet.{u})) h)) := by
        rw [CategoryTheory.Functor.map_id]
        rfl
    _ = SSet.toTop.map (ch B n) (SSet.toTop.map (slB B n (CircleQuotient.quot.app (op ⦋n⦌) e).down
          ⊗ₘ 𝟙 (Δ[n] : SSet.{u})) ((coordEquiv _ _).symm (p, h))) := by
        rw [coord_symm_naturality]
    _ = SSet.toTop.map ((slB B n (CircleQuotient.quot.app (op ⦋n⦌) e).down
          ⊗ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ ch B n) ((coordEquiv _ _).symm (p, h)) := by
        rw [Functor.map_comp]
        rfl
    _ = SSet.toTop.map ((toSSet.map B.nablaZeroIso.inv ⊗ₘ SSet.yonedaEquiv.symm e) ≫
          stB B) ((coordEquiv _ _).symm (p, h)) := by
        rw [ch_smashLeft]
    _ = SSet.toTop.map (stB B) ((coordEquiv _ _).symm
          (SSet.toTop.map (toSSet.map B.nablaZeroIso.inv) p,
            SSet.toTop.map (SSet.yonedaEquiv.symm e) h)) := by
        rw [coord_symm_naturality, Functor.map_comp]
        rfl
    _ = SSet.toTop.map (stB B) ((coordEquiv _ _).symm
          (SSet.toTop.map (toSSet.map B.nablaZeroIso.inv) (epsO B (simplex x w) t),
            Spectrum.intervalHomeo s)) := by
        rw [he', epsO_simplex]

/-- **The two-shift identity**: `Ω(asm) ∘ α' = flip ∘ Ω(α ∘ ζ) ∘ ε`. -/
theorem asm_adjoint_eq :
    (pathPost (asm B) (asm_base B)).comp ((OmB B).nabla.realAdjoint 0) =
      flipC.comp ((pathPost (adjB B) (adjB_base B)).comp (epsO B)) := by
  ext z s t
  exact asm_realStruct B z s t

/-! ### Weakness of the assembly map -/

/-- A weak homotopy equivalence from a path-connected space has path-connected target. -/
lemma subsingleton_zeroth_of_weak {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton (ZerothHomotopy X)] (g : C(X, Y)) (hg : IsWeakHomotopyEquivalence g) :
    Subsingleton (ZerothHomotopy Y) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hg.1.2 a
  obtain ⟨b', rfl⟩ := hg.1.2 b
  rw [Subsingleton.elim a' b']

end StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap
