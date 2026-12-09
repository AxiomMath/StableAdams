module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.UnitCounitNaturality
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma rectification adjunction `L_B ⊣ R_B`

The functors `L_B : sSet/N B → Fun(B, sSet)` and `R_B : Fun(B, sSet) → sSet/N B`, the two literal
triangle identities `ε_{L E} ∘ L η_E = 1` and `R ε_Y ∘ η_{R Y} = 1`, and the resulting adjunction.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet RelNerve

variable {B : Type u} [SmallCategory B]

/-- Pairs agreeing in the first coordinate and the last structure arrow coincide. -/
lemma pair2_eq_of_last {E : SSet.{u}} (p : E ⟶ nerve B) {c : B} {m : ℕ} {e e' : E _⦋m⦌} (he : e = e')
    (y : ComposableArrows (Over c) m) (hy) (y' : ComposableArrows (Over c) m) (hy')
    (hl0 : (y.obj (Fin.last m)).left = (y'.obj (Fin.last m)).left)
    (hlast : (y.obj (Fin.last m)).hom = eqToHom hl0 ≫ (y'.obj (Fin.last m)).hom) :
    pair2 p e y hy = pair2 p e' y' hy' := by
  have := eqToHom_app_pair2' p rfl he y hy y' hy' hl0 (by rw [eqToHom_refl, Category.comp_id]; exact hlast) rfl
  exact this

/-! ### The functors -/

/-- **`L_B : sSet/N B → Fun(B, sSet)`.** -/
noncomputable def Lfun : Over (nerve B) ⥤ (B ⥤ SSet.{u}) where
  obj X := LBFunctor X.hom
  map f := LBnat f.left (Over.w f)
  map_id X := by
    refine NatTrans.ext (funext fun b => ?_)
    apply pullback.hom_ext
    · change LBf (CommaMorphism.left (𝟙 X)) (Over.w (𝟙 X)) b ≫ _ = 𝟙 _ ≫ _
      rw [LBf_fst, Category.id_comp]
      exact Category.comp_id _
    · change LBf (CommaMorphism.left (𝟙 X)) (Over.w (𝟙 X)) b ≫ _ = 𝟙 _ ≫ _
      rw [LBf_snd, Category.id_comp]
  map_comp f g := by
    refine NatTrans.ext (funext fun b => ?_)
    apply pullback.hom_ext
    · change LBf (f ≫ g).left (Over.w (f ≫ g)) b ≫ _ = (LBf f.left (Over.w f) b ≫ LBf g.left (Over.w g) b) ≫ _
      rw [LBf_fst, Category.assoc, LBf_fst, ← Category.assoc, LBf_fst, Category.assoc]
      rfl
    · change LBf (f ≫ g).left (Over.w (f ≫ g)) b ≫ _ = (LBf f.left (Over.w f) b ≫ LBf g.left (Over.w g) b) ≫ _
      rw [LBf_snd, Category.assoc, LBf_snd, LBf_snd]

/-- **`R_B : Fun(B, sSet) → sSet/N B`**, the relative nerve. -/
noncomputable def Rfun : (B ⥤ SSet.{u}) ⥤ Over (nerve B) where
  obj Y := Over.mk (proj Y)
  map φ := Over.homMk (RelNerve.map φ) (map_proj φ)
  map_id Y := by
    ext : 1
    exact RelNerve.map_id
  map_comp φ ψ := by
    ext : 1
    exact RelNerve.map_comp φ ψ

/-! ### The triangle identities -/

section Tri1

variable {E : SSet.{u}} (p : E ⟶ nerve B)

lemma topv_unitS {n : ℕ} (e : E _⦋n⦌) :
    topv (unitS p e) = (LBmap p ((p.app _ e).map (homOfLE (Fin.le_last _)))).app _
      ((lab p e Finset.univ Finset.univ_nonempty).app _ (fs _ (𝟙 _) (fun _ => Finset.mem_univ _))) := rfl

lemma tri1_ofPair {b : B} {n : ℕ} (e : E _⦋n⦌) (β : (p.app _ e).obj (Fin.last n) ⟶ b) :
    (counitApp (LBFunctor p) b).app _ ((LBf (unit p) (unit_proj p) b).app _ (ofPair p e β)) = ofPair p e β := by
  rw [LBf_ofPair, counitApp_ofPair]
  erw [eqToHom_comp_self]
  change (LBmap p β).app _ (topv (unitS p e)) = _
  rw [topv_unitS, lab_app, LBmap_pair2, LBmap_pair2, ofPair_eq_pair2]
  refine pair2_eq_of_last p ?_ _ _ _ _ rfl ?_
  · change E.map (𝟙 _) e = e
    rw [CategoryTheory.Functor.map_id]
    rfl
  · erw [eqToHom_comp_self]
    change (((p.app _ e).map _ ≫ (p.app _ e).map _) ≫ (p.app _ e).map _) ≫ β = (p.app _ e).map _ ≫ β
    erw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (· ≫ β) (congrArg (p.app _ e).map (Subsingleton.elim _ _))

lemma tri1_pt {b : B} {n : ℕ} (s : (LB p b) _⦋n⦌) :
    (counitApp (LBFunctor p) b).app _ ((LBf (unit p) (unit_proj p) b).app _ s) = s := by
  obtain ⟨β, hβ⟩ := exists_ofPair p s
  rw [hβ]
  exact tri1_ofPair p _ β

/-- **First triangle identity** `ε_{L E} ∘ L η_E = 1_{L E}`. -/
theorem triangle_left : LBnat (unit p) (unit_proj p) ≫ counit (LBFunctor p) = 𝟙 _ := by
  refine NatTrans.ext (funext fun b => NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_))
  obtain ⟨⟨n⟩⟩ := U
  exact tri1_pt p s

end Tri1

section Tri2

variable (Y : B ⥤ SSet.{u})

lemma tri2_lab {n : ℕ} (σ : (RN Y) _⦋n⦌) (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) {m : ℕ}
    (α : (stdSimplex.face.{u} J : SSet.{u}) _⦋m⦌) :
    (counitApp Y _).app _ ((lab (proj Y) σ J hJ).app _ α) = ((σ : Simp Y n).y J hJ).app _ α := by
  rw [lab_app]
  change (counitApp Y _).app _ (ofPair (proj Y) ((RN Y).map (stdSimplex.objEquiv α.1).op σ) _) = _
  refine (counitApp_ofPair Y _ _).trans ?_
  have h := y_app_fs (σ : Simp Y n) J hJ (stdSimplex.objEquiv α.1) (fun k => face_mem α k)
  exact h.symm

lemma tri2_pt {n : ℕ} (σ : (RN Y) _⦋n⦌) :
    mapY (counit Y) (unitS (proj Y) σ) = (σ : Simp Y n) := by
  refine Simp.ext' rfl fun J hJ => ?_
  erw [eqToHom_refl, Category.comp_id]
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun α => ?_)
  obtain ⟨⟨m⟩⟩ := V
  exact tri2_lab Y σ J hJ α

/-- **Second triangle identity** `R ε_Y ∘ η_{R Y} = 1_{R Y}`. -/
theorem triangle_right : unit (proj Y) ≫ RelNerve.map (counit Y) = 𝟙 _ := by
  ext U σ
  obtain ⟨⟨n⟩⟩ := U
  exact tri2_pt Y σ

end Tri2

/-! ### The adjunction -/

/-- The unit transformation `1 → R_B L_B`. -/
noncomputable def unitNat : 𝟭 (Over (nerve B)) ⟶ Lfun ⋙ Rfun where
  app X := Over.homMk (unit X.hom) (unit_proj X.hom)
  naturality X X' f := by
    ext : 1
    exact unit_nat f.left (Over.w f)

/-- The counit transformation `L_B R_B → 1`. -/
noncomputable def counitNat : Rfun ⋙ Lfun ⟶ 𝟭 (B ⥤ SSet.{u}) where
  app Y := counit Y
  naturality _ _ φ := counit_nat φ

/-- **The ordinary comma rectification adjunction** `L_B ⊣ R_B`, with the explicit unit
(subset labels of the identity of `L_B E`) and counit `ε_Y(e, β) = Y(β) y_{[n]}`. -/
noncomputable def adj : (Lfun : Over (nerve B) ⥤ (B ⥤ SSet.{u})) ⊣ Rfun where
  unit := unitNat
  counit := counitNat
  left_triangle_components X := triangle_left X.hom
  right_triangle_components Y := by
    ext : 1
    exact triangle_right Y

end CommaRect

end StableAdams.SectionedFibrationClassification
