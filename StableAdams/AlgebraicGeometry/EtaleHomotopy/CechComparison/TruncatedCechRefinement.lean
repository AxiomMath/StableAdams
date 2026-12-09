module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechSplitting
public import StableAdams.AlgebraicTopology.SimplicialObject.Truncated.HomExtension
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Truncated
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Truncated Čech refinement from Artin splitting

`ArtinSplit Ω X` is the rigid-cover form of the splitting statement expected from M. Artin, *On
the joins of Hensel rings* (1971): every étale surjective cover `V ⟶ Č(A)_k` of a Čech term of
a rigid cover `A` is refined by the Čech term of a refined rigid cover `A'`, compatibly with the
induced map of Čech terms. It is a hypothesis here, never an axiom.

**Theorem** (`truncCechRefine_of_artinSplit`). For `Ω` separably closed receiving the residue
fields of `X`, `ArtinSplit Ω X` implies `TruncCechRefine Ω X n` for every `n`. The proof builds the
truncated map degree by degree: given `φ : tr_k Č(A) ⟶ tr_k K`, the induced matching map
`Č(A)_{k+1} ⟶ M_{k+1} K` is lifted through the étale surjection `K_{k+1} ⟶ M_{k+1} K` after
refining `A` (Artin), on the nondegenerate summand of the split Čech nerve
(`RigidCover.cechSplitting`); on each degenerate summand `Č(e)(N_b)` the value is forced to be
`φ_b ≫ K(e)`. The face and degeneracy conditions are checked summandwise.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.HomRestriction StableAdams.EtaleHomotopyType.TruncMatching

namespace StableAdams.EtaleHomotopyType

variable (Ω : Type u) [Field Ω] (X : Scheme.{u})

/-- **Artin splitting**, rigid-cover form. -/
def ArtinSplit : Prop :=
  ∀ (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) (k : ℕ) {V : Scheme.{u}}
    (q : V ⟶ (Arrow.mk A.totalMap).cechNerve.obj (op ⦋k⦌)) [Etale q] [Surjective q],
    ∃ (A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) (r : A'.total ⟶ A.total)
      (hr : r ≫ A.totalMap = A'.totalMap ≫ 𝟙 X)
      (s : (Arrow.mk A'.totalMap).cechNerve.obj (op ⦋k⦌) ⟶ V),
      s ≫ q = (Arrow.mapCechNerve (Arrow.homMk (f := Arrow.mk A'.totalMap)
        (g := Arrow.mk A.totalMap) r (𝟙 X) hr)).app (op ⦋k⦌)

namespace ArtinTrunc

variable {Ω X}

/-- The map of Čech nerves over `X` induced by a map of total spaces over `X`. -/
def cechOverMapOf {A A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X} (r : A'.total ⟶ A.total)
    (hr : r ≫ A.totalMap = A'.totalMap ≫ 𝟙 X) :
    cechOver (Arrow.mk A'.totalMap) ⟶ cechOver (Arrow.mk A.totalMap) where
  app m := Over.homMk ((Arrow.mapCechNerve (Arrow.homMk (f := Arrow.mk A'.totalMap)
      (g := Arrow.mk A.totalMap) r (𝟙 X) hr)).app m) (by
    change WidePullback.lift _ _ _ ≫ WidePullback.base _ = WidePullback.base _
    rw [WidePullback.lift_base]
    exact Category.comp_id _)
  naturality _ _ φ := Over.OverMorphism.ext ((Arrow.mapCechNerve _).naturality φ)

variable {n : ℕ}

/-- The transpose of a truncated map into the coskeleton. -/
abbrev tT {V K : SimplicialObject (Over X)}
    (φ : (SimplicialObject.truncation n).obj V ⟶ (SimplicialObject.truncation n).obj K) :
    V ⟶ (SimplicialObject.cosk n).obj K :=
  (SimplicialObject.coskAdj n).homEquiv _ _ φ

/-- The unit `K ⟶ cosk_n K`. -/
abbrev uK (K : SimplicialObject (Over X)) : K ⟶ (SimplicialObject.cosk n).obj K :=
  (SimplicialObject.coskAdj n).unit.app K

lemma tT_π {V K : SimplicialObject (Over X)}
    (φ : (SimplicialObject.truncation n).obj V ⟶ (SimplicialObject.truncation n).obj K)
    {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    (tT φ).app (op ⦋n + 1⦌) ≫ π ((SimplicialObject.truncation n).obj K) hb β =
      V.map β.op ≫ φ.app (op ⟨b, hb⟩) := by
  rw [tT, Adjunction.homEquiv_unit, NatTrans.comp_app, Category.assoc]
  erw [coskMap_π φ hb β]
  rw [← Category.assoc]
  erw [coskAdj_unit_π V hb β]

lemma tr_tT {V K : SimplicialObject (Over X)}
    (φ : (SimplicialObject.truncation n).obj V ⟶ (SimplicialObject.truncation n).obj K) :
    (SimplicialObject.truncation n).map (tT φ) = φ ≫ (SimplicialObject.truncation n).map (uK K) := by
  have h1 : (SimplicialObject.truncation n).map (tT φ) ≫
      (SimplicialObject.coskAdj n).counit.app ((SimplicialObject.truncation n).obj K) = φ := by
    have := (SimplicialObject.coskAdj n).homEquiv_counit (X := V)
      (Y := (SimplicialObject.truncation n).obj K) (g := tT φ)
    rw [← this]
    exact Equiv.symm_apply_apply _ _
  rw [← cancel_mono ((SimplicialObject.coskAdj n).counit.app ((SimplicialObject.truncation n).obj K)),
    h1, Category.assoc, (SimplicialObject.coskAdj n).left_triangle_components K, Category.comp_id]

lemma tT_low {V K : SimplicialObject (Over X)}
    (φ : (SimplicialObject.truncation n).obj V ⟶ (SimplicialObject.truncation n).obj K)
    {b : ℕ} (hb : b ≤ n) :
    (tT φ).app (op ⦋b⦌) = φ.app (op ⟨⦋b⦌, hb⟩) ≫ (uK K).app (op ⦋b⦌) :=
  congrArg (fun z => z.app (op ⟨⦋b⦌, hb⟩)) (tr_tT φ)

lemma tT_deg {V K : SimplicialObject (Over X)}
    (φ : (SimplicialObject.truncation n).obj V ⟶ (SimplicialObject.truncation n).obj K)
    {b : ℕ} (hb : b ≤ n) (e : ⦋n + 1⦌ ⟶ ⦋b⦌) :
    V.map e.op ≫ (tT φ).app (op ⦋n + 1⦌) =
      φ.app (op ⟨⦋b⦌, hb⟩) ≫ K.map e.op ≫ (uK K).app (op ⦋n + 1⦌) := by
  rw [(tT φ).naturality, tT_low φ hb]
  erw [Category.assoc, ← (uK K).naturality]

lemma tT_comp {V V' K : SimplicialObject (Over X)} (c : V' ⟶ V)
    (φ : (SimplicialObject.truncation n).obj V ⟶ (SimplicialObject.truncation n).obj K) :
    tT ((SimplicialObject.truncation n).map c ≫ φ) = c ≫ tT φ :=
  (SimplicialObject.coskAdj n).homEquiv_naturality_left c φ

section step

variable [IsSepClosed Ω] (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))

/-- The restricted truncated map on the refined cover. -/
abbrev restr {K : SimplicialObject (Over X)} {k : ℕ} {A A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X}
    (φ : (SimplicialObject.truncation k).obj (cechOver (Arrow.mk A.totalMap)) ⟶
      (SimplicialObject.truncation k).obj K)
    (r : A'.total ⟶ A.total) (hr : r ≫ A.totalMap = A'.totalMap ≫ 𝟙 X) :
    (SimplicialObject.truncation k).obj (cechOver (Arrow.mk A'.totalMap)) ⟶
      (SimplicialObject.truncation k).obj K :=
  (SimplicialObject.truncation k).map (cechOverMapOf (A := A) (A' := A') r hr) ≫ φ

lemma tT_restr {K : SimplicialObject (Over X)} {k : ℕ} {A A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X}
    (φ : (SimplicialObject.truncation k).obj (cechOver (Arrow.mk A.totalMap)) ⟶
      (SimplicialObject.truncation k).obj K)
    (r : A'.total ⟶ A.total) (hr : r ≫ A.totalMap = A'.totalMap ≫ 𝟙 X) :
    ((tT (restr φ r hr)).app (op ⦋k + 1⦌)).left =
      ((cechOverMapOf (A := A) (A' := A') r hr).app (op ⦋k + 1⦌)).left ≫
        ((tT φ).app (op ⦋k + 1⦌)).left := by
  rw [restr, tT_comp]
  rfl

/-- The summand components of the new top map. -/
def F' {K : SimplicialObject (Over X)} {k : ℕ} {A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X}
    (φ' : (SimplicialObject.truncation k).obj (cechOver (Arrow.mk A'.totalMap)) ⟶
      (SimplicialObject.truncation k).obj K)
    (ψ₀ : (Arrow.mk A'.totalMap).cechNerve.obj (op ⦋k + 1⦌) ⟶ (K.obj (op ⦋k + 1⦌)).left)
    (B : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌)) :
    (RigidCover.cechSplitting hΩ₀ A').N B.1.unop.len ⟶ (K.obj (op ⦋k + 1⦌)).left :=
  if h : B.1.unop.len ≤ k then
    (RigidCover.cechSplitting hΩ₀ A').ι _ ≫ (φ'.app (op ⟨B.1.unop, h⟩)).left ≫ (K.map B.e.op).left
  else ((RigidCover.cechSplitting hΩ₀ A').cofan _).inj B ≫ ψ₀

/-- **The new top map**: forced on degenerate summands, `ψ₀` on the nondegenerate one. -/
def ψ {K : SimplicialObject (Over X)} {k : ℕ} {A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X}
    (φ' : (SimplicialObject.truncation k).obj (cechOver (Arrow.mk A'.totalMap)) ⟶
      (SimplicialObject.truncation k).obj K)
    (ψ₀ : (Arrow.mk A'.totalMap).cechNerve.obj (op ⦋k + 1⦌) ⟶ (K.obj (op ⦋k + 1⦌)).left) :
    (Arrow.mk A'.totalMap).cechNerve.obj (op ⦋k + 1⦌) ⟶ (K.obj (op ⦋k + 1⦌)).left :=
  (RigidCover.cechSplitting hΩ₀ A').desc (op ⦋k + 1⦌) (F' hΩ₀ φ' ψ₀)

lemma ψ_matching {K : SimplicialObject (Over X)} {k : ℕ} {A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X}
    (φ' : (SimplicialObject.truncation k).obj (cechOver (Arrow.mk A'.totalMap)) ⟶
      (SimplicialObject.truncation k).obj K)
    (ψ₀ : (Arrow.mk A'.totalMap).cechNerve.obj (op ⦋k + 1⦌) ⟶ (K.obj (op ⦋k + 1⦌)).left)
    (hψ₀ : ψ₀ ≫ matchingHom K k = ((tT φ').app (op ⦋k + 1⦌)).left) :
    ψ hΩ₀ φ' ψ₀ ≫ matchingHom K k = ((tT φ').app (op ⦋k + 1⦌)).left := by
  refine (RigidCover.cechSplitting hΩ₀ A').hom_ext' _ _ fun B => ?_
  rw [← Category.assoc, ψ, SimplicialObject.Splitting.ι_desc, F']
  by_cases h : B.1.unop.len ≤ k
  · rw [dite_eq_left h]
    have hd := congrArg CommaMorphism.left (tT_deg φ' (b := B.1.unop.len) h B.e)
    simp only [Over.comp_left] at hd
    exact (Category.assoc _ _ _).trans ((congrArg ((RigidCover.cechSplitting hΩ₀ A').ι _ ≫ ·)
      ((Category.assoc _ _ _).trans hd.symm)).trans (Category.assoc _ _ _).symm)
  · rw [dite_eq_right h]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hψ₀)

section ext

variable {K : SimplicialObject (Over X)} {k : ℕ} {A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X}
  (φ' : (SimplicialObject.truncation k).obj (cechOver (Arrow.mk A'.totalMap)) ⟶
    (SimplicialObject.truncation k).obj K)
  (ψ₀ : (Arrow.mk A'.totalMap).cechNerve.obj (op ⦋k + 1⦌) ⟶ (K.obj (op ⦋k + 1⦌)).left)
  (hψ₀ : ψ₀ ≫ matchingHom K k = ((tT φ').app (op ⦋k + 1⦌)).left)

include hψ₀ in
lemma ψ_w : ψ hΩ₀ φ' ψ₀ ≫ (K.obj (op ⦋k + 1⦌)).hom =
    ((cechOver (Arrow.mk A'.totalMap)).obj (op ⦋k + 1⦌)).hom := by
  have h₁ := Over.w ((uK (n := k) K).app (op ⦋k + 1⦌))
  have h₂ := Over.w ((tT φ').app (op ⦋k + 1⦌))
  rw [← h₁, ← Category.assoc, ψ_matching hΩ₀ φ' ψ₀ hψ₀]
  exact h₂

/-- The new top map, over `X`. -/
def ψO : (cechOver (Arrow.mk A'.totalMap)).obj (op ⦋k + 1⦌) ⟶ K.obj (op ⦋k + 1⦌) :=
  Over.homMk (ψ hΩ₀ φ' ψ₀) (ψ_w hΩ₀ φ' ψ₀ hψ₀)

include hψ₀ in
lemma hface (b : ℕ) (hb : b ≤ k) (i : ⦋b⦌ ⟶ ⦋k + 1⦌) [Mono i] :
    ψO hΩ₀ φ' ψ₀ hψ₀ ≫ K.map i.op =
      (cechOver (Arrow.mk A'.totalMap)).map i.op ≫ TruncExtend.φl φ' hb := by
  apply Over.OverMorphism.ext
  have h₁ := congrArg CommaMorphism.left (coskAdj_unit_π K (b := ⦋b⦌) hb i)
  have h₂ := congrArg CommaMorphism.left (tT_π φ' (b := ⦋b⦌) hb i)
  simp only [Over.comp_left] at h₁ h₂ ⊢
  exact (congrArg (ψ hΩ₀ φ' ψ₀ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (ψ_matching hΩ₀ φ' ψ₀ hψ₀)).trans h₂))

lemma hdeg (b : ℕ) (hb : b ≤ k) (e : ⦋k + 1⦌ ⟶ ⦋b⦌) [Epi e] :
    (cechOver (Arrow.mk A'.totalMap)).map e.op ≫ ψO hΩ₀ φ' ψ₀ hψ₀ =
      TruncExtend.φl φ' hb ≫ K.map e.op := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  change (Arrow.mk A'.totalMap).cechNerve.map e.op ≫ ψ hΩ₀ φ' ψ₀ = _
  refine (RigidCover.cechSplitting hΩ₀ A').hom_ext' (Δ := op ⦋b⦌) _ _ fun B => ?_
  have hB : (B.epiComp e.op).1.unop.len ≤ k :=
    (SimplexCategory.len_le_of_epi B.e).trans hb
  have hn1 := SimplicialObject.Splitting.cofan_inj_epi_naturality (RigidCover.cechSplitting hΩ₀ A')
    B e.op
  have hn2 := SimplicialObject.Splitting.ι_desc (RigidCover.cechSplitting hΩ₀ A') (op ⦋k + 1⦌)
    (F' hΩ₀ φ' ψ₀) (B.epiComp e.op)
  have hF : F' hΩ₀ φ' ψ₀ (B.epiComp e.op) = (RigidCover.cechSplitting hΩ₀ A').ι _ ≫
      (φ'.app (op ⟨(B.epiComp e.op).1.unop, hB⟩)).left ≫ (K.map (B.epiComp e.op).e.op).left := by
    rw [F', dite_eq_left hB]
  have hn := congrArg CommaMorphism.left (TruncExtend.φl_nat φ' hB hb B.e)
  simp only [Over.comp_left] at hn
  have hK : (K.map (B.epiComp e.op).e.op).left = (K.map B.e.op).left ≫ (K.map e.op).left := by
    change (K.map (e ≫ B.e).op).left = _
    rw [op_comp, K.map_comp, Over.comp_left]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ hΩ₀ φ' ψ₀) hn1).trans
    (hn2.trans (hF.trans ?_)))
  rw [hK]
  refine (congrArg ((RigidCover.cechSplitting hΩ₀ A').ι _ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans (Category.assoc _ _ _))

/-- **The extension to degree `k + 1`.** -/
def extendStep : (SimplicialObject.truncation (k + 1)).obj (cechOver (Arrow.mk A'.totalMap)) ⟶
    (SimplicialObject.truncation (k + 1)).obj K :=
  TruncExtend.extend φ' (ψO hΩ₀ φ' ψ₀ hψ₀) (hface hΩ₀ φ' ψ₀ hψ₀) (hdeg hΩ₀ φ' ψ₀ hψ₀)

end ext

end step

/-- A map of `0`-truncations from a map in degree `0`. -/
def zeroHom {V K : SimplicialObject (Over X)} (g : V.obj (op ⦋0⦌) ⟶ K.obj (op ⦋0⦌)) :
    (SimplicialObject.truncation 0).obj V ⟶ (SimplicialObject.truncation 0).obj K where
  app x := eqToHom (congrArg (fun y => ((SimplicialObject.truncation 0).obj V).obj y)
      (RigidCofiltered.zero_obj x)) ≫ g ≫
    eqToHom (congrArg (fun y => ((SimplicialObject.truncation 0).obj K).obj y)
      (RigidCofiltered.zero_obj x).symm)
  naturality x y f := by
    obtain rfl := RigidCofiltered.zero_obj x
    obtain rfl := RigidCofiltered.zero_obj y
    have : f = 𝟙 _ := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
    subst this
    simp

variable [IsSepClosed Ω] (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))

include hΩ₀ in
lemma step (hA : ArtinSplit Ω X) {K : SimplicialObject (Over X)} (hK : IsPHyper (etSurj X) K)
    {k : ℕ} {A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X}
    (φ : (SimplicialObject.truncation k).obj (cechOver (Arrow.mk A.totalMap)) ⟶
      (SimplicialObject.truncation k).obj K) :
    ∃ A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X,
      Nonempty ((SimplicialObject.truncation (k + 1)).obj (cechOver (Arrow.mk A'.totalMap)) ⟶
        (SimplicialObject.truncation (k + 1)).obj K) := by
  let μ := ((tT φ).app (op ⦋k + 1⦌)).left
  have hm := hK.2 k
  have : Etale (matchingHom K k) := hm.1
  have : Surjective (matchingHom K k) := hm.2
  let q : pullback (matchingHom K k) μ ⟶ (Arrow.mk A.totalMap).cechNerve.obj (op ⦋k + 1⦌) :=
    pullback.snd _ _
  have : Etale q := MorphismProperty.of_isPullback (P := @Etale)
    (IsPullback.of_hasPullback (matchingHom K k) μ) ‹Etale (matchingHom K k)›
  have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective)
    (IsPullback.of_hasPullback (matchingHom K k) μ) ‹Surjective (matchingHom K k)›
  obtain ⟨A', r, hr, s₀, hs⟩ := hA A (k + 1) q
  let ψ₀ := s₀ ≫ pullback.fst (matchingHom K k) μ
  have hψ₀ : ψ₀ ≫ matchingHom K k = ((tT (restr φ r hr)).app (op ⦋k + 1⦌)).left := by
    rw [tT_restr]
    change (s₀ ≫ pullback.fst _ _) ≫ _ = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (s₀ ≫ q) ≫ μ = _
    rw [hs]
    rfl
  exact ⟨A', ⟨extendStep hΩ₀ (restr φ r hr) ψ₀ hψ₀⟩⟩

omit [IsSepClosed Ω] in
lemma base [IsLocallyNoetherian X] (hA : ArtinSplit Ω X) {K : SimplicialObject (Over X)}
    (hK : IsPHyper (etSurj X) K) :
    ∃ A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X,
      Nonempty ((SimplicialObject.truncation 0).obj (cechOver (Arrow.mk A.totalMap)) ⟶
        (SimplicialObject.truncation 0).obj K) := by
  let A₀ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X := Classical.arbitrary _
  have := etale_zero_of_isPHyper hK
  have := surjective_zero_of_isPHyper hK
  let q : pullback (K.obj (op ⦋0⦌)).hom (CechFace.base (Arrow.mk A₀.totalMap) 0) ⟶
      (Arrow.mk A₀.totalMap).cechNerve.obj (op ⦋0⦌) := pullback.snd _ _
  have : Etale q := MorphismProperty.of_isPullback (P := @Etale)
    (IsPullback.of_hasPullback (K.obj (op ⦋0⦌)).hom (CechFace.base (Arrow.mk A₀.totalMap) 0))
    ‹Etale (K.obj (op ⦋0⦌)).hom›
  have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective)
    (IsPullback.of_hasPullback (K.obj (op ⦋0⦌)).hom (CechFace.base (Arrow.mk A₀.totalMap) 0))
    ‹Surjective (K.obj (op ⦋0⦌)).hom›
  obtain ⟨A', r, hr, s₀, hs⟩ := hA A₀ 0 q
  let g : (cechOver (Arrow.mk A'.totalMap)).obj (op ⦋0⦌) ⟶ K.obj (op ⦋0⦌) :=
    Over.homMk (s₀ ≫ pullback.fst _ _) (by
      change (s₀ ≫ pullback.fst _ _) ≫ (K.obj (op ⦋0⦌)).hom = WidePullback.base _
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (s₀ ≫ q) ≫ _ = _
      rw [hs]
      change WidePullback.lift _ _ _ ≫ WidePullback.base _ = _
      rw [WidePullback.lift_base]
      exact Category.comp_id _)
  exact ⟨A', ⟨zeroHom g⟩⟩

include hΩ₀ in
theorem exists_trunc [IsLocallyNoetherian X] (hA : ArtinSplit Ω X) {K : SimplicialObject (Over X)}
    (hK : IsPHyper (etSurj X) K) : ∀ k : ℕ, ∃ A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X,
      Nonempty ((SimplicialObject.truncation k).obj (cechOver (Arrow.mk A.totalMap)) ⟶
        (SimplicialObject.truncation k).obj K) :=
  fun k => Nat.rec (motive := fun k => ∃ A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X,
      Nonempty ((SimplicialObject.truncation k).obj (cechOver (Arrow.mk A.totalMap)) ⟶
        (SimplicialObject.truncation k).obj K)) (base hA hK)
    (fun _ ih => by
      obtain ⟨A, ⟨φ⟩⟩ := ih
      exact step hΩ₀ hA hK φ) k

end ArtinTrunc

open ArtinTrunc in
/-- **Truncated Čech refinement from Artin splitting.** For `X` locally noetherian and `Ω`
separably closed receiving the residue fields of `X`, `ArtinSplit Ω X` implies
`TruncCechRefine Ω X n` for every `n`. -/
theorem truncCechRefine_of_artinSplit [IsLocallyNoetherian X] [IsSepClosed Ω]
    (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω)) (hA : ArtinSplit Ω X)
    (n : ℕ) : TruncCechRefine Ω X n :=
  fun _ hK => exists_trunc hΩ₀ hA hK n

end StableAdams.EtaleHomotopyType
