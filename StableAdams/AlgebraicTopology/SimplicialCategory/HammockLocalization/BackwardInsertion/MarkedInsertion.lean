module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.InverseZigzags
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The marked-only backward identity insertion

The marked-only part performs the
same construction at `K = Δ[0]` and then regards each ordinary arrow as its constant
`q`-simplex. For marked-only hammocks every positive column is the constant simplex of an
ordinary weak map (`ρX`: read at level `0` and pushed by restriction `[q] → [0]`, or at
level `q`). All new forward arrows are ordinary weak: in the cotensor part their composite with a
trivial fibration is a composite of ordinary weak arrows (`prefix_isW0`), in the tensor part their
composite with a trivial cofibration is (`ConstantPositiveRunCompletion.RunOrd.gC_ordinary_weak`); two-out-of-three is
applied in `M` only. Hence every functor and transformation of the zigzags stays inside the
marked-only categories (`liftNat`), giving `R_m` and its zigzags (`mk_big`, `mk_small`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Marked

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Read StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.ReadIns
 StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Zig StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.BwdIns
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun (QA dg oT tT oT_tT oT_comp oT_tens_comp dg_comp dg_id gC)
open StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.RunOrd (IsW0 ord0 dg_ord0 dg_injective res res_dg gC_ordinary_weak)
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC (exM exM_P exM_eq Wq' oo oo_cf)
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (markedOnly WqMarked we_of_tf)
open StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix (Run Prefix)
open StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd (Wc)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q i j : ℕ} {X Y : McfS M} {𝒞 : Type u'} [Category.{v'} 𝒞]

/-! ### Restriction is injective -/

lemma res_inj {U V : M} (s t : QA 0 U V) (h : res q s = res q t) : s = t := by
  rw [← dg_ord0 s, ← dg_ord0 t] at h ⊢
  rw [res_dg, res_dg] at h
  rw [dg_injective h]

/-! ### Marked readings -/

/-- The marked-only property of the big hammocks. -/
abbrev MkB (q i j : ℕ) (X Y : McfS M) (A : BB q i j X Y) : Prop :=
  markedOnly (Wc M) q (mpm2 i j) (toDeg q X) (toDeg q Y) A

variable (G : 𝒞 ⥤ BB q i j X Y) (hG : ∀ c, MkB q i j X Y (G.obj c))

/-- The ordinary weak map of a marked positive column. -/
def oc (c : 𝒞) (p : ℕ) (hp : p < (mpm2 i j).n) (hs : (mpm2 i j).s ⟨p, hp⟩ = true) :
    vo (G.obj c) p ⟶ vo (G.obj c) (p + 1) :=
  (exM (fc_W (G.obj c) p hp hs (hG c _))).hom

lemma oc_W (c : 𝒞) (p : ℕ) hp hs : weakEquivalences M (oc G hG c p hp hs) :=
  exM_P (fc_W (G.obj c) p hp hs (hG c _))

lemma dg_oc (c : 𝒞) (p : ℕ) hp hs : dg q (oc G hG c p hp hs) = fc (G.obj c) p hp hs :=
  exM_eq (fc_W (G.obj c) p hp hs (hG c _))

/-- **Readings of marked-only hammocks** by the ordinary weak maps of the positive columns. -/
def ρX {r₁ r₂ : ℕ} (π₁ : Push (M := M) r₁ q) (π₂ : Push (M := M) r₂ q)
    (inj₁ : ∀ {U V : M} (s t : QA r₁ U V), π₁.map s = π₁.map t → s = t)
    (inj₂ : ∀ {U V : M} (s t : QA r₂ U V), π₂.map s = π₂.map t → s = t) : RD G r₁ r₂ where
  π₁ := π₁
  π₂ := π₂
  inj₁ := inj₁
  inj₂ := inj₂
  fP c l h := dg r₁ (oc G hG c (l + 1) (by change _ < i + j + 3; omega)
    (mpm2_s_P _ (by omega) (by omega) _))
  fS c l h := dg r₂ (oc G hG c (i + 2 + l) (by change _ < i + j + 3; omega)
    (mpm2_s_S _ (by omega) (by omega) _))
  hP c l h := (π₁.map_dg _).trans (dg_oc G hG c _ _ _)
  hS c l h := (π₂.map_dg _).trans (dg_oc G hG c _ _ _)

/-- Readings at level `0`, pushed by restriction (`K = Δ[0]`). -/
abbrev ρM : RD G 0 0 := ρX G hG (Push.res q) (Push.res q) res_inj res_inj

/-! ### The new forward arrows are ordinary weak -/

lemma isW0_dg {U V : M} {g : U ⟶ V} (hg : weakEquivalences M g) : IsW0 (dg 0 g) := ⟨g, hg, rfl⟩

lemma Wq_res {U V : M} {hU : cfProperty M U} {hV : cfProperty M V} {s : QA 0 U V}
    (hs : IsW0 s) : Wq' q (lq q (hU := hU) (hV := hV) (res q s)) := by
  obtain ⟨g, hg, rfl⟩ := hs
  rw [res_dg]
  exact Wq_ld hg

/-- **The cotensor prefix arrows of an ordinary input are ordinary weak.** -/
lemma prefix_isW0 {r₂ : ℕ} {I : In M 0 r₂ i j (ob X) (ob Y)} (hf : ∀ l h, IsW0 (I.f l h))
    (P : Prefix (run D I)) (l : ℕ) (h : l < i) : IsW0 (oT D 0 (P.g l h)) := by
  obtain ⟨f, hfw, hfe⟩ := hf l h
  refine ⟨ord0 (oT D 0 (P.g l h)), ?_, dg_ord0 _⟩
  have hs : ord0 (oT D 0 (P.g l h)) ≫ P.u (l + 1) h = P.u l h.le ≫ f := by
    apply dg_injective (q := 0)
    rw [dg_comp, dg_ord0, ← oT_comp, P.hg l h, oT_tens_comp, dg_comp, hfe]
    exact congrArg (dg 0 (P.u l h.le) ≫ ·) (oT_tT _)
  have h2 : weakEquivalences M (ord0 (oT D 0 (P.g l h)) ≫ P.u (l + 1) h) := by
    rw [hs]; exact (weakEquivalences M).comp_mem _ _ (we_of_tf (P.hu l h.le)) hfw
  exact (weakEquivalences M).of_postcomp _ _ (we_of_tf (P.hu (l + 1) h)) h2

/-- **The tensor suffix arrows of an ordinary input are ordinary weak.** -/
lemma suffix_isW0 {r₁ : ℕ} {I : In M r₁ 0 i j (ob X) (ob Y)} (hg : ∀ l h, IsW0 (I.g l h))
    (l : ℕ) (h : l < j) : IsW0 (Input.In.G D I l h) :=
  gC_ordinary_weak _ (hg l h) (v_tc D I l h.le)

/-! ### Marked-only chain data -/

variable {W : MorphismProperty (Deg (McfS M) q)} [W.IsMultiplicative]

lemma CD1.marked (c : CD1 W 𝒞 i j (toDeg q X) (toDeg q Y))
    (hpf : ∀ A l h, W (c.pf A l h)) (hsf : ∀ A l h, W (c.sf A l h)) (A : 𝒞) :
    ∀ {k k' : Vtx (mpm (i + j))} (e : k ⟶ k'), W ((mkH c.toDat A).G.map e) := by
  intro k k' e
  refine gen_cases (P := fun {k k'} (e : k ⟶ k') => W ((mkH c.toDat A).G.map e))
    (fun p h => ?_) (fun p h => ?_) e
  · rw [mkH_map_fwd]
    change W (c.fw A p.val (mpm_fwd i j h) p.isLt)
    unfold CD1.fw
    split_ifs
    · exact W_conj W (hpf _ _ _) _ _
    · exact W_conj W (hsf _ _ _) _ _
  · rw [mkH_map_bwd]; exact c.toDat.hb A p h

lemma CD2.marked (c : CD2 W 𝒞 i j (toDeg q X) (toDeg q Y))
    (hpf : ∀ A l h, W (c.pf A l h)) (hsf : ∀ A l h, W (c.sf A l h)) (A : 𝒞) :
    ∀ {k k' : Vtx (mpm2 i j)} (e : k ⟶ k'), W ((mkH c.toDat A).G.map e) := by
  intro k k' e
  refine gen_cases (P := fun {k k'} (e : k ⟶ k') => W ((mkH c.toDat A).G.map e))
    (fun p h => ?_) (fun p h => ?_) e
  · rw [mkH_map_fwd]
    change W (c.fw A p.val (mpm2_fwd i j h) p.isLt)
    unfold CD2.fw
    split_ifs
    · exact W_conj W (hpf _ _ _) _ _
    · exact W_conj W (hsf _ _ _) _ _
  · rw [mkH_map_bwd]; exact c.toDat.hb A p h

/-! ### Transformations into full subcategories -/

/-- A natural transformation after the inclusion of a full subcategory. -/
def liftNat {𝒟 : Type*} [Category 𝒟] {P : ObjectProperty 𝒟} {F₁ F₂ : 𝒞 ⥤ P.FullSubcategory}
    (α : F₁ ⋙ P.ι ⟶ F₂ ⋙ P.ι) : F₁ ⟶ F₂ where
  app c := ObjectProperty.homMk (α.app c)
  naturality c c' φ := ObjectProperty.hom_ext _ (α.naturality φ)

/-! ### Markedness of the constructions -/

section Mk

variable {G hG}

lemma readM_f (c : 𝒞) (l : ℕ) (h : l < i) : IsW0 (((readG (ρM G hG)).obj c).f l h) :=
  isW0_dg (oc_W G hG c _ _ _)

lemma readM_g (c : 𝒞) (l : ℕ) (h : l < j) : IsW0 (((readG (ρM G hG)).obj c).g l h) :=
  isW0_dg (oc_W G hG c _ _ _)

variable (G hG)

/-- The smaller-word functors of marked readings land in the marked-only hammocks. -/
lemma rf_marked (P : FP D (readG (ρM G hG))) (c : 𝒞) :
    markedOnly (Wc M) q (mpm (i + j)) (toDeg q X) (toDeg q Y) ((Rf D (ρM G hG) P).obj c) :=
  CD1.marked _ (fun A l h => Wq_res (prefix_isW0 D (readM_f A) (P.P A) l h))
    (fun A l h => Wq_res (suffix_isW0 D (readM_g A) l h)) c

/-- The intermediate functor of marked readings lands in the marked-only hammocks. -/
lemma lf_marked (c : 𝒞) : MkB q i j X Y ((Lf D (ρM G hG)).obj c) :=
  CD2.marked _ (fun A l h => Wq_res (prefix_isW0 D (readM_f A) ((canonFP D _).P A) l h))
    (fun A l h => Wq_res (readM_g A l h)) c

end Mk

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Marked
