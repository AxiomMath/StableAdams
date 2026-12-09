module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.RigidSectionSplitting
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SphereFactorSplitting
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic sphere factor splits over the support

For a graded system `P` with analytic points, a grading `I` and a support `R`, the continuous action
of `∏_t G_{I t}(ℂ)` on the sphere coordinates `∏_k X_{I t_k}(ℂ)` is the product of the
per-coordinate actions of `G_{I t_k}(ℂ)` on `X_{I t_k}(ℂ)` and the trivial action of the
complementary group `∏_{t ∉ R} G_{I t}(ℂ)` (`anSphSplitIso`). This is the analytic counterpart of
`sphSplitIso`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-! ### Levelwise products of simplicial spaces indexed by a type -/

section piTop

variable {Ix : Type} (Y : Ix → SimplexCategoryᵒᵖ ⥤ TopCat.{0})

/-- The levelwise product of a family of simplicial spaces. -/
abbrev topPi : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj s := TopCat.of (∀ i, (Y i).obj s)
  map α := TopCat.ofHom ⟨fun x i => (Y i).map α (x i),
    continuous_pi fun i => ((Y i).map α).hom.continuous.comp (continuous_apply i)⟩
  map_id s := ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    ConcreteCategory.congr_hom ((Y i).map_id s) (x i)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    ConcreteCategory.congr_hom ((Y i).map_comp α β) (x i)

/-- `Sing (∏ A_i) ≅ ∏ Sing A_i` in each degree. -/
def singPiEquiv (A : Ix → TopCat.{0}) (s : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (TopCat.of (∀ i, A i))).obj s ≃ ∀ i, (TopCat.toSSet.obj (A i)).obj s :=
  ((TopCat.toSSetObjEquiv _ s).trans (ContinuousMap.piEquiv _ (fun i => A i)).symm).trans
    (Equiv.piCongrRight fun i => (TopCat.toSSetObjEquiv (A i) s).symm)

/-- **The diagonal singular set of a levelwise product is the product of the diagonal singular sets.** -/
def diagSingPiIso : diagSing (topPi Y) ≅ StableAdams.ArithmeticFractureSquare.Bar.piSSet fun i => diagSing (Y i) :=
  NatIso.ofComponents (fun s => (singPiEquiv (fun i => (Y i).obj s) s).toIso) fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl

variable {H : Ix → Type} [∀ i, TopologicalSpace (H i)] [∀ i, Group (H i)] [∀ i, IsTopologicalGroup (H i)]

/-- The product of a family of continuous simplicial actions. -/
def piTopAct (A : ∀ i, TopSimpAct (Y i) (H i)) : TopSimpAct (topPi Y) (∀ i, H i) where
  D :=
    { act := fun s => piAct fun i => (A i).D.act s
      equivariant := fun α x g => funext fun i => (A i).D.equivariant α (x i) (g i) }
  cont s := continuous_pi fun i => by
    have h1 := (A i).cont s
    have h2 : Continuous (X := (∀ i, (Y i).obj s) × (∀ i, H i)) (Y := (Y i).obj s × H i)
        fun p => (p.1 i, p.2 i) :=
      ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
    exact h1.comp h2

/-- **The nerve space of a product family of actions is the product of the nerve spaces.** -/
def topDiagPiIso (A : ∀ i, TopSimpAct (Y i) (H i)) :
    topDiag (piTopAct Y A) ≅ topPi (fun i => topDiag (A i)) :=
  NatIso.ofComponents (fun s =>
    { hom := TopCat.ofHom ⟨fun p i => (p.1 i, fun k => p.2 k i), continuous_pi fun i =>
        ((continuous_apply i).comp continuous_fst).prodMk
          (continuous_pi fun k => (continuous_apply i).comp ((continuous_apply k).comp continuous_snd))⟩
      inv := TopCat.ofHom ⟨fun p => (fun i => (p i).1, fun k i => (p i).2 k),
        (continuous_pi fun i => continuous_fst.comp (continuous_apply i)).prodMk
          (continuous_pi fun k => continuous_pi fun i =>
            (continuous_apply k).comp (continuous_snd.comp (continuous_apply i)))⟩
      hom_inv_id := rfl
      inv_hom_id := rfl })
    fun {s t} α => ConcreteCategory.hom_ext _ _ fun p => by
      obtain ⟨x, g⟩ := p
      have h := congrArg (fun z => fun i => (z.1 i, fun k => z.2 k i))
        (nerveOp_piAct (fun i => (A i).D.act t) α.unop (fun i => (Y i).map α (x i)) g)
      exact h

end piTop

/-- The trivial continuous action of a topological group on the point. -/
def trivTopAct (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    TopSimpAct (constTop PUnit) G where
  D :=
    { act := fun _ => { act := fun x _ => x, act_one := fun _ => rfl, act_mul := fun _ _ _ => rfl }
      equivariant := fun _ _ _ => rfl }
  cont _ := continuous_fst

/-! ### Splitting a product of groups over a subset -/

section eSplit

variable {n : ℕ} (G : Fin n → Type) (S : Finset (Fin n))

/-- Splitting `∏_t G_t` into the support coordinates and the complement. -/
def eSplitG (g : ∀ t, G t) : (∀ k : Fin S.card, G (sEnum S k)) × (∀ t : {t : Fin n // t ∉ S}, G t.1) :=
  (fun k => g (sEnum S k), fun t => g t.1)

/-- The inverse of `eSplitG`. -/
def eSplitInv (p : (∀ k : Fin S.card, G (sEnum S k)) × (∀ t : {t : Fin n // t ∉ S}, G t.1)) : ∀ t, G t :=
  fun t => if ht : t ∈ S then cast (congrArg G (sEnum_idx ht)) (p.1 (idx ht)) else p.2 ⟨t, ht⟩

lemma cast_idxG {k k' : Fin S.card} (hk : k' = k) (a : ∀ k : Fin S.card, G (sEnum S k))
    (h : sEnum S k' = sEnum S k) : cast (congrArg G h) (a k') = a k := by
  subst hk; rfl

lemma cast_eqG {t t' : Fin n} (e : t' = t) (g : ∀ t, G t) : cast (congrArg G e) (g t') = g t := by
  subst e; rfl

lemma eSplitG_inv (p) : eSplitG G S (eSplitInv G S p) = p := by
  refine Prod.ext (funext fun k => ?_) (funext fun t => ?_)
  · change (if ht : sEnum S k ∈ S then _ else _) = p.1 k
    rw [dite_eq_left_of_eq_true (eq_true (Finset.orderEmbOfFin_mem S rfl k))]
    exact cast_idxG G S (idx_sEnum S k) p.1 (sEnum_idx _)
  · change (if ht : t.1 ∈ S then _ else _) = p.2 t
    rw [dite_eq_right_of_eq_false (eq_false t.2)]

lemma eSplitInv_G (g : ∀ t, G t) : eSplitInv G S (eSplitG G S g) = g := by
  funext t
  by_cases ht : t ∈ S
  · change (if ht : t ∈ S then _ else _) = g t
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact cast_eqG G (sEnum_idx ht) g
  · change (if ht : t ∈ S then _ else _) = g t
    rw [dite_eq_right_of_eq_false (eq_false ht)]
    rfl

variable [∀ t, TopologicalSpace (G t)]

lemma continuous_cast_eq {t t' : Fin n} (e : t' = t) : Continuous fun x : G t' => cast (congrArg G e) x := by
  subst e; exact continuous_id

lemma continuous_eSplitG : Continuous (eSplitG G S) :=
  (continuous_pi fun k => continuous_apply (sEnum S k)).prodMk (continuous_pi fun t => continuous_apply t.1)

lemma continuous_eSplitInv : Continuous (eSplitInv G S) := by
  refine continuous_pi fun t => ?_
  by_cases ht : t ∈ S
  · have h : (fun p : (∀ k : Fin S.card, G (sEnum S k)) × (∀ t : {t : Fin n // t ∉ S}, G t.1) =>
        eSplitInv G S p t) = fun p => cast (congrArg G (sEnum_idx ht)) (p.1 (idx ht)) :=
      funext fun _ => dite_eq_left_of_eq_true (eq_true ht)
    rw [h]
    exact (continuous_cast_eq G (sEnum_idx ht)).comp ((continuous_apply (idx ht)).comp continuous_fst)
  · have h : (fun p : (∀ k : Fin S.card, G (sEnum S k)) × (∀ t : {t : Fin n // t ∉ S}, G t.1) =>
        eSplitInv G S p t) = fun p => p.2 ⟨t, ht⟩ :=
      funext fun _ => dite_eq_right_of_eq_false (eq_false ht)
    rw [h]
    exact (continuous_apply _).comp continuous_snd

end eSplit

/-! ### The analytic sphere factor -/

section sph

variable (P : GradedPermCat (Over SpecC))

/-- The analytic points of the sphere coordinate `X_i`, as a simplicial space. -/
def anXiS (i : ℕ) : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj s := TopCat.of (P.XP i s)
  map α := TopCat.ofHom ⟨opAn α, continuous_opAn' α⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => opAn_id x
  map_comp α β := ConcreteCategory.hom_ext _ _ fun x => opAn_comp α β x

/-- **The analytic action of `G_i(ℂ)` on the sphere coordinate `X_i(ℂ)`.** -/
def anXiAct (i : ℕ) : TopSimpAct (anXiS P i) (P.GP i) where
  D :=
    { act := fun _ =>
        { act := fun x g => actAn x g
          act_one := fun x => actAn_one x
          act_mul := fun x g h => (actAn_mul x g h).symm }
      equivariant := fun α x g => opAn_actAn α x g }
  cont s := continuous_actAn' s i

variable {m : ℕ} (I : Fin m → ℕ) (R : Finset (Fin m))

/-- The analytic complementary group `∏_{t ∉ R} G_{I t}(ℂ)`. -/
abbrev anCompGroup : Type := ∀ t : {t : Fin m // t ∉ R}, P.GP (I t.1)

/-- The product of the per-coordinate analytic sphere actions over the support. -/
abbrev anPiSph := piTopAct (fun k : Fin R.card => anXiS P (I (sEnum R k))) fun k => anXiAct P (I (sEnum R k))

/-- **The splitting coordinate functor of the analytic sphere factor.** -/
def anSphSplitCoord : TopSimpCoord (anSphActG P I R) (prodTopAct (anPiSph P I R) (trivTopAct (anCompGroup P I R))) where
  Ψ :=
    { Φ := fun _ =>
        { F := fun v => (v, PUnit.unit)
          L := fun _ g => eSplitG (fun t => P.GP (I t)) R g
          tgt := fun _ _ => Prod.ext (funext fun _ => rfl) rfl
          one := fun _ => rfl
          mul := fun _ _ _ => rfl }
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := continuous_id.prodMk continuous_const
  contL _ := (continuous_eSplitG (fun t => P.GP (I t)) R).comp continuous_snd

/-- The components of the analytic sphere splitting are homeomorphisms. -/
def anSphSplitHomeo (s : SimplexCategoryᵒᵖ) :
    (topDiag (anSphActG P I R)).obj s ≃ₜ
      (topDiag (prodTopAct (anPiSph P I R) (trivTopAct (anCompGroup P I R)))).obj s where
  toFun p := ((p.1, PUnit.unit), fun j => eSplitG (fun t => P.GP (I t)) R (p.2 j))
  invFun q := (q.1.1, fun j => eSplitInv (fun t => P.GP (I t)) R (q.2 j))
  left_inv _ := Prod.ext rfl (funext fun _ => eSplitInv_G _ R _)
  right_inv q := Prod.ext (Prod.ext rfl (Subsingleton.elim _ _))
    (funext fun j => eSplitG_inv (fun t => P.GP (I t)) R (q.2 j))
  continuous_toFun := (continuous_fst.prodMk continuous_const).prodMk
    (continuous_pi fun j => (continuous_eSplitG _ R).comp ((continuous_apply j).comp continuous_snd))
  continuous_invFun := (continuous_fst.comp continuous_fst).prodMk
    (continuous_pi fun j => (continuous_eSplitInv _ R).comp ((continuous_apply j).comp continuous_snd))

/-- **The analytic sphere factor splits** into the per-coordinate sphere actions over the support and the
bar construction of the complementary group. -/
def anSphSplitIso : topDiag (anSphActG P I R) ≅
    topProd (topPi fun k : Fin R.card => topDiag (anXiAct P (I (sEnum R k))))
      (topDiag (trivTopAct (anCompGroup P I R))) :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (anSphSplitHomeo P I R s))
      (fun α => ConcreteCategory.hom_ext _ _ fun p =>
        ConcreteCategory.congr_hom ((anSphSplitCoord P I R).topDiagHom.naturality α) p) ≪≫
    topDiagProdIso _ _ ≪≫
    NatIso.ofComponents (fun s =>
      { hom := TopCat.ofHom ⟨fun p => (((topDiagPiIso _ _).hom.app s) p.1, p.2),
          (((topDiagPiIso _ _).hom.app s).hom.continuous.comp continuous_fst).prodMk continuous_snd⟩
        inv := TopCat.ofHom ⟨fun p => (((topDiagPiIso _ _).inv.app s) p.1, p.2),
          (((topDiagPiIso _ _).inv.app s).hom.continuous.comp continuous_fst).prodMk continuous_snd⟩
        hom_inv_id := rfl
        inv_hom_id := rfl })
      (fun α => ConcreteCategory.hom_ext _ _ fun p => by
        have h := ConcreteCategory.congr_hom ((topDiagPiIso _ _).hom.naturality α) p.1
        exact Prod.ext h rfl)

end sph

end StableAdams.ArithmeticFractureSquare.PointNerve
