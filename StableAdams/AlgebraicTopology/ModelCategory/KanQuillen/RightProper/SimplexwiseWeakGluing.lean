module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.PullbackSmallColimit
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.DirectColimit
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.Pushout
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.ReedyColimitLargeIndex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplexwise weak maps remain weak under arbitrary base change

Let `f : E → E'` be a map over `S` whose pullback over every simplex `Δ[n] → S` is a Kan–Quillen weak
equivalence. The class of bases `T → S` over which the pulled-back comparison is weak is closed under
colimits computed by gluing — arbitrary coproducts, pushouts along monomorphisms and sequential
colimits of monomorphisms — because pullback preserves colimits (`PC_isColimit`) and the
corresponding mono-colimit gluing theorems hold. Filtering `T` by its skeleta, each attaching a coproduct
of simplices along their boundaries, every base is in the class.
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification.Univ

universe u v

namespace SxBaseU

open SSet StableAdams.GammaSpaceHomotopyTheory MonoGlueU

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {S E E' : SSet.{u}} {p : E ⟶ S} {p' : E' ⟶ S} (f : E ⟶ E') (hf : f ≫ p' = p)

/-- The pulled-back comparison `E ×_S T → E' ×_S T`. -/
noncomputable def fT {T : SSet.{u}} (g : T ⟶ S) : pullback p g ⟶ pullback p' g :=
  pullback.map p g p' g f (𝟙 T) (𝟙 S) (by rw [Category.comp_id, hf]) (by simp)

lemma fT_fst {T : SSet.{u}} (g : T ⟶ S) : fT f hf g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f := by
  simp only [fT, pullback.map, pullback.lift_fst]

lemma fT_snd {T : SSet.{u}} (g : T ⟶ S) : fT f hf g ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp only [fT, pullback.map, pullback.lift_snd, Category.comp_id]

/-- **The base `g` is good** when the pulled-back comparison is weak. -/
def Good {T : SSet.{u}} (g : T ⟶ S) : Prop := SSetW.IsWeakEquivalence (fT f hf g)

lemma weq_iff_of_arrow_iso {A B A' B' : SSet.{u}} (u : A ⟶ B) (v : A' ⟶ B') (i : A ≅ A') (j : B ≅ B')
    (w : u ≫ j.hom = i.hom ≫ v) : SSetW.IsWeakEquivalence u ↔ SSetW.IsWeakEquivalence v := by
  rw [← KanQuillen.weakEquivalence_iff, ← KanQuillen.weakEquivalence_iff, weakEquivalence_iff, weakEquivalence_iff]
  exact (weakEquivalences SSet.{u}).arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk i j w.symm)

/-! ### Closure under colimits -/

section Colim

variable {J : Type v} [SmallCategory J] {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) (g : c.pt ⟶ S)

/-- The comparison of the pulled-back diagrams. -/
noncomputable def φnat : PF p c g ⟶ PF p' c g where
  app j := fT f hf (c.ι.app j ≫ g)
  naturality j j' ψ := by
    apply pullback.hom_ext
    · rw [Category.assoc, fT_fst, ← Category.assoc, PF_map_fst, Category.assoc, PF_map_fst, fT_fst]
    · rw [Category.assoc, fT_snd, PF_map_snd, Category.assoc, PF_map_snd, ← Category.assoc, fT_snd]

lemma φnat_PC (j : J) : (φnat f hf g).app j ≫ (PC p' c g).ι.app j = (PC p c g).ι.app j ≫ fT f hf g := by
  apply pullback.hom_ext
  · rw [Category.assoc, PC_fst, Category.assoc, fT_fst, ← Category.assoc, PC_fst]
    exact fT_fst f hf _
  · rw [Category.assoc, PC_snd, Category.assoc, fT_snd, PC_snd, ← Category.assoc]
    change (fT f hf (c.ι.app j ≫ g) ≫ pullback.snd _ _) ≫ _ = _
    rw [fT_snd]

include hc in
/-- **Good bases are closed under gluing colimits.** -/
theorem good_of_colim [HasColimitsOfShape J SSet.{u}] (hw : SSetW.IsWeakEquivalence (colimMap (φnat f hf g))) : Good f hf g := by
  let i := (colimit.isColimit (PF p c g)).coconePointUniqueUpToIso (PC_isColimit p g hc)
  let i' := (colimit.isColimit (PF p' c g)).coconePointUniqueUpToIso (PC_isColimit p' g hc)
  refine (weq_iff_of_arrow_iso _ _ i i' ?_).1 hw
  apply colimit.hom_ext
  intro j
  have e1 : colimit.ι (PF p c g) j ≫ i.hom = (PC p c g).ι.app j :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j
  have e2 : colimit.ι (PF p' c g) j ≫ i'.hom = (PC p' c g).ι.app j :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j
  rw [ι_colimMap_assoc, e2, ← Category.assoc, e1]
  exact φnat_PC f hf g j

lemma PF_map_mono {j j' : J} (ψ : j ⟶ j') [Mono (F.map ψ)] : Mono ((PF p c g).map ψ) := by
  constructor
  intro Z a b e
  apply pullback.hom_ext
  · rw [← PF_map_fst p c g ψ, ← Category.assoc, e, Category.assoc]
  · rw [← cancel_mono (F.map ψ), Category.assoc, Category.assoc, ← PF_map_snd p c g ψ, ← Category.assoc, e,
      Category.assoc]

end Colim

/-! ### The three gluing shapes -/

/-- Colimits over a discrete category of objectwise weak maps are weak. -/
theorem discrete_colim_weq (K : Type u) {X Y : Discrete K ⥤ SSet.{u}} (φ : X ⟶ Y)
    (hφ : ∀ k, SSetW.IsWeakEquivalence (φ.app k)) : SSetW.IsWeakEquivalence (colimMap φ) :=
  MonoGlueBig.direct_colim_weq (MonoGlueBig.discreteReedy K) (fun _ _ _ h => h) (X := X) (Y := Y)
    (fun x => MonoGlueBig.latchMap_mono_of_isEmpty (MonoGlueBig.discreteReedy K) _ x)
    (fun x => MonoGlueBig.latchMap_mono_of_isEmpty (MonoGlueBig.discreteReedy K) _ x)
    φ hφ

/-- Good bases are closed under arbitrary coproducts. -/
theorem good_of_cofan {K : Type u} {X : K → SSet.{u}} {c : Cofan X} (hc : IsColimit c) (g : c.pt ⟶ S)
    (h : ∀ k, Good f hf (c.inj k ≫ g)) : Good f hf g :=
  good_of_colim f hf hc g (discrete_colim_weq K _ fun ⟨k⟩ => h k)

/-- Good bases are invariant under isomorphism. -/
theorem good_of_iso {T T' : SSet.{u}} (e : T ≅ T') (g : T' ⟶ S) (h : Good f hf (e.hom ≫ g)) : Good f hf g := by
  let c : Cofan (fun _ : PUnit.{u+1} => T) := Cofan.mk T' (fun _ => e.hom)
  have hc : IsColimit c := Cofan.IsColimit.mk c (fun s => e.inv ≫ s.inj PUnit.unit) (fun s _ => by simp [c])
    (fun s m hm => by rw [← hm PUnit.unit]; simp [c])
  exact good_of_cofan f hf hc g fun _ => h

/-- Good bases are closed under pushouts along monomorphisms. -/
theorem good_of_isPushout {A B C D : SSet.{u}} {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D} [Mono t]
    (sq : IsPushout t l r b) (g : D ⟶ S) (hA : Good f hf (t ≫ r ≫ g)) (hB : Good f hf (r ≫ g))
    (hC : Good f hf (b ≫ g)) : Good f hf g := by
  refine good_of_colim f hf sq.isColimit g ?_
  refine span_colim_weq ?_ ?_ _ ?_
  · have : Mono ((span t l).map WalkingSpan.Hom.fst) := by simpa using (inferInstance : Mono t)
    exact PF_map_mono (p := p) (c := PushoutCocone.mk r b sq.w) g WalkingSpan.Hom.fst
  · have : Mono ((span t l).map WalkingSpan.Hom.fst) := by simpa using (inferInstance : Mono t)
    exact PF_map_mono (p := p') (c := PushoutCocone.mk r b sq.w) g WalkingSpan.Hom.fst
  · rintro (_ | _ | _)
    · change Good f hf ((t ≫ r) ≫ g)
      rw [Category.assoc]
      exact hA
    · exact hB
    · exact hC

/-- Good bases are closed under sequential colimits of monomorphisms. -/
theorem good_of_seq {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) (hF : ∀ n, Mono (F.map (homOfLE (Nat.le_succ n))))
    (g : c.pt ⟶ S) (h : ∀ n, Good f hf (c.ι.app n ≫ g)) : Good f hf g := by
  refine good_of_colim f hf hc g (seq_colim_weq ?_ ?_ _ h)
  · intro n
    have := hF n
    exact PF_map_mono (p := p) g _
  · intro n
    have := hF n
    exact PF_map_mono (p := p') g _

end SxBaseU

end StableAdams.SectionedFibrationClassification.Univ
