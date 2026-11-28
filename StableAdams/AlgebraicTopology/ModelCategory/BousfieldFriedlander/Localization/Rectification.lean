module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.ModelCategory.LocalizationRightHomotopy

@[expose] public section

/-!
# Rectifying a localized factorization in a proper model category

Let `C` be
a proper model category (`IsLeftProper`, `IsRightProper`: pushouts of weak equivalences along
cofibrations and pullbacks of weak equivalences along fibrations are weak) and `L` a localization
at the (old) weak equivalences. Given `f : X ⟶ Y`, an object `T` and `u : L X ⟶ L T`,
`v : L T ⟶ L Y` with `L f = v ∘ u`, there are actual arrows `X --i--> Z --j--> Y`, `j ∘ i = f`,
`i` a cofibration, `j` a fibration, and a finite zigzag of weak equivalences from `T` to `Z`
(`WeakZigzag`) whose induced isomorphism `w : L T ≅ L Z` (`WeakZigzag.iso`) satisfies
`w ∘ u = L i` and `L j ∘ w = v` (`exists_rectification`). The special case `X` cofibrant,
`Y` fibrant needs no properness (`exists_rectification_of_cofibrant_fibrant`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe w v u

namespace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- **Left properness**: the pushout of a weak equivalence along a cofibration is weak. -/
class IsLeftProper (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  weakEquivalence_of_isPushout {A B X P : C} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ P} {b : X ⟶ P}
    (h : IsPushout t l r b) [WeakEquivalence t] [Cofibration l] : WeakEquivalence b

/-- **Right properness**: the pullback of a weak equivalence along a fibration is weak. -/
class IsRightProper (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  weakEquivalence_of_isPullback {P X Y B : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ B} {g : Y ⟶ B}
    (h : IsPullback fst snd f g) [WeakEquivalence f] [Fibration g] : WeakEquivalence snd

/-- A finite zigzag of (old) weak equivalences from `X` to `Z`. -/
inductive WeakZigzag : C → C → Type (max u v)
  | refl (X : C) : WeakZigzag X X
  | fwd {X Y Z : C} (w : X ⟶ Y) (hw : weakEquivalences C w) (z : WeakZigzag Y Z) : WeakZigzag X Z
  | bwd {X Y Z : C} (w : Y ⟶ X) (hw : weakEquivalences C w) (z : WeakZigzag Y Z) : WeakZigzag X Z

namespace WeakZigzag

variable {H : Type w} [Category H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

/-- The isomorphism `L X ≅ L Z` induced by a zigzag of weak equivalences. -/
noncomputable def iso : {X Z : C} → WeakZigzag X Z → (L.obj X ≅ L.obj Z)
  | _, _, refl X => Iso.refl _
  | _, _, fwd w hw z => Localization.isoOfHom L (weakEquivalences C) w hw ≪≫ z.iso
  | _, _, bwd w hw z => (Localization.isoOfHom L (weakEquivalences C) w hw).symm ≪≫ z.iso

/-- Concatenation of zigzags. -/
def trans : {X Y Z : C} → WeakZigzag X Y → WeakZigzag Y Z → WeakZigzag X Z
  | _, _, _, refl _, z' => z'
  | _, _, _, fwd w hw z, z' => fwd w hw (z.trans z')
  | _, _, _, bwd w hw z, z' => bwd w hw (z.trans z')

lemma iso_trans {X Y Z : C} (z : WeakZigzag X Y) (z' : WeakZigzag Y Z) :
    (z.trans z').iso L = z.iso L ≪≫ z'.iso L := by
  induction z with
  | refl X => ext; simp [trans, iso]
  | fwd w hw z ih => simp [trans, iso, ih]
  | bwd w hw z ih => simp [trans, iso, ih]

end WeakZigzag

section Proof

variable {H : Type w} [Category H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

local notation "W" => weakEquivalences C

lemma map_isIso_of_weak {A B : C} (g : A ⟶ B) [WeakEquivalence g] : IsIso (L.map g) :=
  Localization.inverts L W g ((weakEquivalence_iff g).1 inferInstance)

/-- **The special case** (`X` cofibrant, `Y` fibrant); no properness is needed. -/
theorem exists_rectification_of_cofibrant_fibrant {X Y T : C} [IsCofibrant X] [IsFibrant Y]
    (f : X ⟶ Y) (u : L.obj X ⟶ L.obj T) (v : L.obj T ⟶ L.obj Y) (huv : u ≫ v = L.map f) :
    ∃ (Z : C) (i : X ⟶ Z) (j : Z ⟶ Y) (_ : i ≫ j = f) (_ : Cofibration i) (_ : Fibration j)
      (z : WeakZigzag T Z), u ≫ (z.iso L).hom = L.map i ∧ (z.iso L).hom ≫ L.map j = v := by
  -- bifibrant replacement `T ← T_c → T'`
  let F₁ := factorizationData (cofibrations C) (trivialFibrations C) (initial.to T)
  have hc₁ : Cofibration F₁.i := (cofibration_iff _).2 F₁.hi
  have : IsCofibrant F₁.Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to F₁.Z) F₁.i]; exact hc₁
  have hcw : weakEquivalences C F₁.p := F₁.hp.2
  let F₂ := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from F₁.Z)
  have : Cofibration F₂.i := (cofibration_iff _).2 F₂.hi.1
  have hfib₂ : Fibration F₂.p := (fibration_iff _).2 F₂.hp
  have : IsFibrant F₂.Z := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from F₂.Z) F₂.p]; exact hfib₂
  have : IsCofibrant F₂.Z := isCofibrant_of_cofibration F₂.i
  have htw : weakEquivalences C F₂.i := F₂.hi.2
  let e : L.obj T ≅ L.obj F₂.Z :=
    (Localization.isoOfHom L W F₁.p hcw).symm ≪≫ Localization.isoOfHom L W F₂.i htw
  -- representatives
  obtain ⟨a, ha⟩ := StableAdams.GammaSpaceHomotopyTheory.LocalizationRightHomotopy.localization_map_surjective L X F₂.Z (u ≫ e.hom)
  obtain ⟨b, hb⟩ := StableAdams.GammaSpaceHomotopyTheory.LocalizationRightHomotopy.localization_map_surjective L F₂.Z Y (e.inv ≫ v)
  -- `a = q ∘ i₀`
  let F₃ := factorizationData (cofibrations C) (trivialFibrations C) a
  have : Cofibration F₃.i := (cofibration_iff _).2 F₃.hi
  have : Fibration F₃.p := (fibration_iff _).2 F₃.hp.1
  have hqw : weakEquivalences C F₃.p := F₃.hp.2
  have : IsCofibrant F₃.Z := isCofibrant_of_cofibration F₃.i
  have : IsFibrant F₃.Z := isFibrant_of_fibration F₃.p
  have hL : L.map (F₃.i ≫ F₃.p ≫ b) = L.map f := by
    rw [← Category.assoc, F₃.fac, L.map_comp, ha, hb, ← huv]
    simp
  have hrel : RightHomotopyRel (F₃.i ≫ F₃.p ≫ b) f :=
    (StableAdams.GammaSpaceHomotopyTheory.LocalizationRightHomotopy.localization_map_eq_iff L X Y).2 hL
  obtain ⟨P, hP, ⟨Hh⟩⟩ := StableAdams.GammaSpaceHomotopyTheory.LocalizationRightHomotopy.rightHomotopy_good hrel
  have := hP
  obtain ⟨b', H', hH'⟩ := StableAdams.GammaSpaceHomotopyTheory.LocalizationRightHomotopy.rightHomotopy_extension Hh F₃.i (F₃.p ≫ b) rfl
  have hb'f : F₃.i ≫ b' = f := by
    rw [← H'.h₁, ← Category.assoc, hH', Hh.h₁]
  have hb'L : L.map b' = L.map (F₃.p ≫ b) :=
    ((StableAdams.GammaSpaceHomotopyTheory.LocalizationRightHomotopy.localization_map_eq_iff L F₃.Z Y).1 ⟨P, ⟨H'⟩⟩).symm
  -- `b' = j ∘ k`
  let F₄ := factorizationData (trivialCofibrations C) (fibrations C) b'
  have : Cofibration F₄.i := (cofibration_iff _).2 F₄.hi.1
  have hkw : weakEquivalences C F₄.i := F₄.hi.2
  have : Fibration F₄.p := (fibration_iff _).2 F₄.hp
  let z : WeakZigzag T F₄.Z :=
    .bwd F₁.p hcw (.fwd F₂.i htw (.bwd F₃.p hqw (.fwd F₄.i hkw (.refl _))))
  have hz : (z.iso L).hom = e.hom ≫ (Localization.isoOfHom L W F₃.p hqw).inv ≫ L.map F₄.i := by
    simp [z, e, WeakZigzag.iso]
  refine ⟨F₄.Z, F₃.i ≫ F₄.i, F₄.p, by rw [Category.assoc, F₄.fac, hb'f], inferInstance,
    inferInstance, z, ?_, ?_⟩
  · have hfa : L.map a = L.map F₃.i ≫ L.map F₃.p := by rw [← L.map_comp, F₃.fac]
    rw [hz, ← Category.assoc, ← ha, hfa, L.map_comp]
    simp
  · rw [hz, Category.assoc, Category.assoc, ← L.map_comp, F₄.fac, hb'L, L.map_comp, hb]
    simp

/-- **Rectification of a localized factorization in a proper model category.** -/
theorem exists_rectification [IsLeftProper C] [IsRightProper C] {X Y T : C}
    (f : X ⟶ Y) (u : L.obj X ⟶ L.obj T) (v : L.obj T ⟶ L.obj Y) (huv : u ≫ v = L.map f) :
    ∃ (Z : C) (i : X ⟶ Z) (j : Z ⟶ Y) (_ : i ≫ j = f) (_ : Cofibration i) (_ : Fibration j)
      (z : WeakZigzag T Z), u ≫ (z.iso L).hom = L.map i ∧ (z.iso L).hom ≫ L.map j = v := by
  -- cofibrant replacement of `X`, fibrant replacement of `Y`
  let Fx := factorizationData (cofibrations C) (trivialFibrations C) (initial.to X)
  have : IsCofibrant Fx.Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to Fx.Z) Fx.i]
    exact (cofibration_iff _).2 Fx.hi
  have : WeakEquivalence Fx.p := (weakEquivalence_iff _).2 Fx.hp.2
  let Fy := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from Y)
  have : IsFibrant Fy.Z := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from Fy.Z) Fy.p]
    exact (fibration_iff _).2 Fy.hp
  have : WeakEquivalence Fy.i := (weakEquivalence_iff _).2 Fy.hi.2
  let s := Fx.p
  let t := Fy.i
  have := map_isIso_of_weak L s
  have := map_isIso_of_weak L t
  obtain ⟨Z₀, a, b, hab, ha, hb, z₀, h₁, h₂⟩ :=
    exists_rectification_of_cofibrant_fibrant L (s ≫ f ≫ t) (L.map s ≫ u) (v ≫ L.map t)
      (by simp [Category.assoc, reassoc_of% huv])
  -- pushout along the cofibration `a`
  let l := pushout.inl a s
  let x := pushout.inr a s
  have : Cofibration x := inferInstance
  have hlw : WeakEquivalence l :=
    IsLeftProper.weakEquivalence_of_isPushout (IsPushout.of_hasPushout a s).flip
  let b₁ : pushout a s ⟶ Fy.Z := pushout.desc b (f ≫ t) (by rw [hab])
  let F₅ := factorizationData (trivialCofibrations C) (fibrations C) b₁
  have : WeakEquivalence F₅.i := (weakEquivalence_iff _).2 F₅.hi.2
  have : Fibration F₅.p := (fibration_iff _).2 F₅.hp
  -- pullback along the fibration `b₂`
  let q := pullback.fst t F₅.p
  let r := pullback.snd t F₅.p
  have : Fibration q := inferInstance
  have hrw : WeakEquivalence r :=
    IsRightProper.weakEquivalence_of_isPullback (IsPullback.of_hasPullback t F₅.p)
  have hd : f ≫ t = (x ≫ F₅.i) ≫ F₅.p := by
    rw [Category.assoc, F₅.fac]; exact (pushout.inr_desc _ _ _).symm
  let d : X ⟶ pullback t F₅.p := pullback.lift f (x ≫ F₅.i) hd
  let F₆ := factorizationData (cofibrations C) (trivialFibrations C) d
  have : Cofibration F₆.i := (cofibration_iff _).2 F₆.hi
  have : Fibration F₆.p := (fibration_iff _).2 F₆.hp.1
  have : WeakEquivalence F₆.p := (weakEquivalence_iff _).2 F₆.hp.2
  have := map_isIso_of_weak L l
  have := map_isIso_of_weak L F₅.i
  have := map_isIso_of_weak L r
  have := map_isIso_of_weak L F₆.p
  let z : WeakZigzag T F₆.Z := z₀.trans
    (.fwd l ((weakEquivalence_iff _).1 hlw) (.fwd F₅.i ((weakEquivalence_iff _).1 inferInstance)
      (.bwd r ((weakEquivalence_iff _).1 hrw) (.bwd F₆.p ((weakEquivalence_iff _).1 inferInstance)
        (.refl _)))))
  have hz : (z.iso L).hom = (z₀.iso L).hom ≫ L.map l ≫ L.map F₅.i ≫ inv (L.map r) ≫
      inv (L.map F₆.p) := by
    simp [z, WeakZigzag.iso_trans, WeakZigzag.iso, Localization.isoOfHom]
  have hdq : d ≫ q = f := pullback.lift_fst _ _ _
  have hdr : d ≫ r = x ≫ F₅.i := pullback.lift_snd _ _ _
  refine ⟨F₆.Z, F₆.i, F₆.p ≫ q, by rw [← Category.assoc, F₆.fac, hdq], inferInstance,
    inferInstance, z, ?_, ?_⟩
  · -- `w u = L i`, after cancelling `L s`
    have key : u ≫ (z₀.iso L).hom ≫ L.map l = L.map x := by
      rw [← cancel_epi (L.map s), ← Category.assoc, ← Category.assoc, h₁, ← L.map_comp,
        ← L.map_comp, (IsPushout.of_hasPushout a s).w]
    rw [hz, ← cancel_mono (L.map F₆.p), ← cancel_mono (L.map r)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% key]
    simp only [← L.map_comp]
    rw [← Category.assoc F₆.i, F₆.fac, hdr]
  · -- `L j ∘ w = v`, after cancelling `L t`
    rw [← cancel_mono (L.map t), hz, ← h₂]
    simp only [Category.assoc, ← L.map_comp]
    rw [pullback.condition, L.map_comp F₆.p, L.map_comp (pullback.snd t F₅.p) F₅.p]
    simp only [IsIso.inv_hom_id_assoc]
    change _ ≫ L.map l ≫ L.map F₅.i ≫ inv (L.map r) ≫ L.map r ≫ _ = _
    simp only [IsIso.inv_hom_id_assoc]
    rw [← L.map_comp F₅.i F₅.p, F₅.fac, ← L.map_comp]
    congr 2
    exact pushout.inl_desc _ _ _

end Proof

end StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
