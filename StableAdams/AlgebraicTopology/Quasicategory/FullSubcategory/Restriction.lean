module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.MarkedRestriction
public import StableAdams.AlgebraicTopology.SimplicialSet.FullSubcomplex
import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.Core
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.CategoricalEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification QCat CTest Core

namespace StableAdams.PicardGammaSpace.FullRestriction

noncomputable section
universe u

def liftFull {K Y : SSet.{u}} (f : K ⟶ Y) (Q : Y _⦋0⦌ → Prop)
    (hf : ∀ x : K _⦋0⦌, Q (f.app _ x)) :
    K ⟶ (TermFam.full Q : SSet.{u}) :=
  Subcomplex.lift f (by
    rintro U _ ⟨s, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact hf _)

@[reassoc (attr := simp)]
theorem liftFull_ι {K Y : SSet.{u}} (f : K ⟶ Y) (Q : Y _⦋0⦌ → Prop)
    (hf : ∀ x : K _⦋0⦌, Q (f.app _ x)) :
    liftFull f Q hf ≫ (TermFam.full Q).ι = f := rfl

def fullMap {X Y : SSet.{u}} (f : X ⟶ Y)
    (P : X _⦋0⦌ → Prop) (Q : Y _⦋0⦌ → Prop)
    (hf : ∀ x, P x → Q (f.app _ x)) :
    (TermFam.full P : SSet.{u}) ⟶ (TermFam.full Q : SSet.{u}) :=
  liftFull ((TermFam.full P).ι ≫ f) Q fun x =>
    hf x.1 ((TermFam.mem_full_zero_iff _).1 x.2)

@[reassoc (attr := simp)]
theorem fullMap_ι {X Y : SSet.{u}} (f : X ⟶ Y)
    (P : X _⦋0⦌ → Prop) (Q : Y _⦋0⦌ → Prop)
    (hf : ∀ x, P x → Q (f.app _ x)) :
    fullMap f P Q hf ≫ (TermFam.full Q).ι = (TermFam.full P).ι ≫ f := rfl

theorem jVertex_surjective (j : J.{u} _⦋0⦌) : ∃ i : Fin 2, jVertex i = j := by
  refine ⟨(nerveEquiv j).as.down, ?_⟩
  apply nerveEquiv.injective
  rw [jVertex, Equiv.apply_symm_apply]

theorem jHomotopy_vertex {K Z : SSet.{u}} [Z.Quasicategory]
    {a b : K ⟶ Z} (H : JHomotopy a b) (x : K _⦋0⦌) :
    EqRel Z (a.app _ x) (b.app _ x) := by
  let jh : J.{u} ⟶ Z := lift (SSet.const x) (𝟙 _) ≫ H.H
  have hend (i : Fin 2) (c : K ⟶ Z)
      (hc : lift (𝟙 K) (SSet.const (jVertex i)) ≫ H.H = c) :
      (SSet.const (jVertex i) : (Δ[0] : SSet.{u}) ⟶ J.{u}) ≫ jh =
        SSet.const (c.app _ x) := by
    change (SSet.const (jVertex i)) ≫ lift (SSet.const x) (𝟙 _) ≫ H.H = _
    have he : (SSet.const (jVertex i) : (Δ[0] : SSet.{u}) ⟶ J.{u}) ≫
        lift (SSet.const x) (𝟙 _) =
        SSet.const x ≫ lift (𝟙 K) (SSet.const (jVertex i)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, he, Category.assoc, hc, SSet.const_comp]
  let e := ΔJ.{u} ≫ jh
  have hs : Z.δ 1 (SSet.yonedaEquiv e) = a.app _ x := by
    refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) e).trans ?_
    change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ ΔJ ≫ jh) = _
    have hd : stdSimplex.δ 1 ≫ ΔJ.{u} = SSet.const (jVertex 0) := by
      simpa using δ_ΔJ (0 : Fin 2)
    rw [← Category.assoc, hd, hend 0 a H.h₀, SSet.yonedaEquiv_const]
  have ht : Z.δ 0 (SSet.yonedaEquiv e) = b.app _ x := by
    refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) e).trans ?_
    change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ ΔJ ≫ jh) = _
    have hd : stdSimplex.δ 0 ≫ ΔJ.{u} = SSet.const (jVertex 1) := by
      simpa using δ_ΔJ (1 : Fin 2)
    rw [← Category.assoc, hd, hend 1 b H.h₁, SSet.yonedaEquiv_const]
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv e) hs ht, ?_⟩
  exact (isEquivEdge_congr (SSet.Edge.mk' (SSet.yonedaEquiv e))
      (SSet.Edge.mk (SSet.yonedaEquiv e) hs ht) rfl).1
    (eqE_comp ΔJ jh PW.isEquivEdge_ΔJ)

private theorem endpoint_natural {K L : SSet.{u}} (f : K ⟶ L) (i : Fin 2) :
    lift (𝟙 K) (SSet.const (jVertex i)) ≫ (f ▷ J.{u}) =
      f ≫ lift (𝟙 L) (SSet.const (jVertex i)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

def restrictJHomotopy {X Y : SSet.{u}} (P : X _⦋0⦌ → Prop)
    (Q : Y _⦋0⦌ → Prop) {a b : X ⟶ Y} (H : JHomotopy a b)
    (a' b' : (TermFam.full P : SSet.{u}) ⟶ (TermFam.full Q : SSet.{u}))
    (ha : a' ≫ (TermFam.full Q).ι = (TermFam.full P).ι ≫ a)
    (hb : b' ≫ (TermFam.full Q).ι = (TermFam.full P).ι ≫ b) :
    JHomotopy a' b' := by
  let h := ((TermFam.full P).ι ▷ J.{u}) ≫ H.H
  have hh : ∀ x : ((TermFam.full P : SSet.{u}) ⊗ J.{u}) _⦋0⦌,
      Q (h.app _ x) := by
    rintro ⟨x, j⟩
    obtain ⟨i, rfl⟩ := jVertex_surjective j
    fin_cases i
    · change Q (H.H.app _ (x.1, jVertex 0))
      have e0 := congrArg (fun m => m.app (op ⦋0⦌) x.1) H.h₀
      have ea := congrArg (fun m => m.app (op ⦋0⦌) x) ha
      change H.H.app _ (x.1, jVertex 0) = a.app _ x.1 at e0
      change (a'.app _ x).1 = a.app _ x.1 at ea
      rw [e0, ← ea]
      exact (TermFam.mem_full_zero_iff _).1 (a'.app _ x).2
    · change Q (H.H.app _ (x.1, jVertex 1))
      have e1 := congrArg (fun m => m.app (op ⦋0⦌) x.1) H.h₁
      have eb := congrArg (fun m => m.app (op ⦋0⦌) x) hb
      change H.H.app _ (x.1, jVertex 1) = b.app _ x.1 at e1
      change (b'.app _ x).1 = b.app _ x.1 at eb
      rw [e1, ← eb]
      exact (TermFam.mem_full_zero_iff _).1 (b'.app _ x).2
  refine { H := liftFull h Q hh, h₀ := ?_, h₁ := ?_ }
  · rw [← cancel_mono (TermFam.full Q).ι, Category.assoc, liftFull_ι]
    change lift (𝟙 _) (SSet.const (jVertex 0)) ≫
      ((TermFam.full P).ι ▷ J.{u}) ≫ H.H = _
    rw [← Category.assoc, endpoint_natural, Category.assoc, H.h₀, ← ha]
  · rw [← cancel_mono (TermFam.full Q).ι, Category.assoc, liftFull_ι]
    change lift (𝟙 _) (SSet.const (jVertex 1)) ≫
      ((TermFam.full P).ι ▷ J.{u}) ≫ H.H = _
    rw [← Category.assoc, endpoint_natural, Category.assoc, H.h₁, ← hb]

theorem full_saturated_restriction
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (hf : JInv.IsCatEquivJ f)
    (P : X _⦋0⦌ → Prop) (Q : Y _⦋0⦌ → Prop)
    (_hP : ∀ x x', EqRel X x x' → P x → P x')
    (hQ : ∀ y y', EqRel Y y y' → Q y → Q y')
    (hPQ : ∀ x, P x ↔ Q (f.app (op ⦋0⦌) x)) :
    ∃ f' : (TermFam.full P : SSet.{u}) ⟶ (TermFam.full Q : SSet.{u}),
      f' ≫ (TermFam.full Q).ι = (TermFam.full P).ι ≫ f ∧
      JInv.IsCatEquivJ f' := by
  obtain ⟨g, ⟨H1⟩, ⟨H2⟩⟩ := CatLF.t2_of_isCatEquivJ f hf
  have hg : ∀ y, Q y → P (g.app _ y) := by
    intro y hy
    apply (hPQ _).2
    have h := jHomotopy_vertex H2 y
    change EqRel Y (f.app _ (g.app _ y)) y at h
    obtain ⟨e⟩ := (FullCore.eqRel_iff_iso _ _).1 h
    exact hQ y _ ((FullCore.eqRel_iff_iso _ _).2 ⟨e.symm⟩) hy
  let f' := fullMap f P Q fun x hx => (hPQ x).1 hx
  let g' := fullMap g Q P hg
  have hf' : f' ≫ (TermFam.full Q).ι = (TermFam.full P).ι ≫ f := rfl
  have hg' : g' ≫ (TermFam.full P).ι = (TermFam.full Q).ι ≫ g := rfl
  have H1' : JHomotopy (f' ≫ g') (𝟙 _) :=
    restrictJHomotopy P P H1 (f' ≫ g') (𝟙 _)
      (by rw [Category.assoc, hg', ← Category.assoc, hf', Category.assoc])
      (by simp)
  have H2' : JHomotopy (g' ≫ f') (𝟙 _) :=
    restrictJHomotopy Q Q H2 (g' ≫ f') (𝟙 _)
      (by rw [Category.assoc, hf', ← Category.assoc, hg', Category.assoc])
      (by simp)
  exact ⟨f', hf', JInv.isCatEquivJ_of_jInverse f' g' H2' H1'⟩

theorem fullMap_catEquiv
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (hf : JInv.IsCatEquivJ f)
    (P : X _⦋0⦌ → Prop) (Q : Y _⦋0⦌ → Prop)
    (hP : ∀ x x', EqRel X x x' → P x → P x')
    (hQ : ∀ y y', EqRel Y y y' → Q y → Q y')
    (hPQ : ∀ x, P x ↔ Q (f.app (op ⦋0⦌) x)) :
    JInv.IsCatEquivJ (fullMap f P Q fun x hx => (hPQ x).1 hx) := by
  obtain ⟨f', hs, he⟩ := full_saturated_restriction f hf P Q hP hQ hPQ
  have h : f' = fullMap f P Q (fun x hx => (hPQ x).1 hx) := by
    rw [← cancel_mono (TermFam.full Q).ι, hs, fullMap_ι]
  rwa [h] at he

end
end StableAdams.PicardGammaSpace.FullRestriction
