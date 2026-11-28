module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.RegularAction
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Splitting the sphere factor of the `(S, N)` rigid sections

* Generic: diagonal action nerves of products indexed by a type (`piSimpAct`, `ptDiagPiIso`),
  products of isomorphisms (`prodIsoOf`).
* The action of `G^J = ∏_t N_{J t}` on the sphere coordinates over `S` splits, through the group bijection
  `eSplit : G^J ≅ (∏_{k} N_{J(t_k)}) × ∏_{t ∉ S} N_{J t}`, as the product of the per-coordinate sphere actions
  (`sphData`, the homotopy-orbit nerves of `N_i(F)` on `S^i(F)`) and the trivial action of the complementary
  group (its bar construction): `sphSplitIso`.
* The Teichmüller maps of the factors: `sphDataTeich` on each per-coordinate sphere homotopy-orbit
  nerve and `compTeich` on the complementary bar construction.
-/

open CategoryTheory Opposite Simplicial StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-! ### Products indexed by a type -/

section pi

variable {ι : Type} {S : ι → Type} {H : ι → Type} [∀ i, Group (H i)]

/-- The product of a family of right actions. -/
def piAct (A : ∀ i, RightActData (S i) (H i)) : RightActData (∀ i, S i) (∀ i, H i) where
  act x g i := (A i).act (x i) (g i)
  act_one x := funext fun i => (A i).act_one (x i)
  act_mul _ _ _ := funext fun i => (A i).act_mul _ _ _

lemma prefixProd_apply {r : ℕ} (g : Fin r → ∀ i, H i) (m : Fin (r + 1)) (i : ι) :
    prefixProd g m i = prefixProd (fun k => g k i) m := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih => rw [prefixProd_succ, prefixProd_succ, Pi.mul_apply, ih]

lemma nerveOp_piAct (A : ∀ i, RightActData (S i) (H i)) {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) (x : ∀ i, S i)
    (g : Fin r → ∀ i, H i) :
    nerveOp (piAct A) α (x, g) =
      (fun i => (nerveOp (A i) α (x i, fun k => g k i)).1, fun k i => (nerveOp (A i) α (x i, fun k => g k i)).2 k) := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => funext fun i => ?_)
  · change (A i).act (x i) (prefixProd g _ i) = _
    rw [prefixProd_apply]; rfl
  · change ((prefixProd g _)⁻¹ * prefixProd g _) i = _
    rw [Pi.mul_apply, Pi.inv_apply, prefixProd_apply, prefixProd_apply]; rfl

variable {X : ι → SimplexCategoryᵒᵖ ⥤ Type}

/-- The levelwise product of a family of simplicial sets. -/
abbrev piF (X : ι → SimplexCategoryᵒᵖ ⥤ Type) : SimplexCategoryᵒᵖ ⥤ Type where
  obj s := ∀ i, (X i).obj s
  map α := TypeCat.ofHom fun x i => (X i).map α (x i)
  map_id s := by ext x : 3; funext i; exact (X i).map_id_apply _ (x i)
  map_comp α β := by ext x : 3; funext i; exact (X i).map_comp_apply α β (x i)

/-- The product of a family of simplicial actions. -/
def piSimpAct (D : ∀ i, SimpActData (X i) (H i)) : SimpActData (piF X) (∀ i, H i) where
  act s := piAct fun i => (D i).act s
  equivariant α x g := funext fun i => (D i).equivariant α (x i) (g i)

/-- **The diagonal action nerve of a product family is the product of the diagonal action nerves.** -/
def ptDiagPiIso (D : ∀ i, SimpActData (X i) (H i)) :
    ptDiag (piSimpAct D) ≅ StableAdams.ArithmeticFractureSquare.Bar.piSSet fun i => ptDiag (D i) where
  hom :=
    { app := fun s => TypeCat.ofHom fun p i => (p.1 i, fun k => p.2 k i)
      naturality := fun s t α => by
        ext p : 3
        obtain ⟨x, g⟩ := p
        exact congrArg (fun z => fun i => (z.1 i, fun k => z.2 k i))
          (nerveOp_piAct (fun i => (D i).act t) α.unop _ g) }
  inv :=
    { app := fun s => TypeCat.ofHom fun p => (fun i => (p i).1, fun k i => (p i).2 k)
      naturality := fun s t α => by
        ext p : 3
        exact (nerveOp_piAct (fun i => (D i).act t) α.unop (fun i => (X i).map α (p i).1)
          fun k i => (p i).2 k).symm }
  hom_inv_id := NatTrans.ext (funext fun _ => rfl)
  inv_hom_id := NatTrans.ext (funext fun _ => rfl)

variable {X' : ι → SimplexCategoryᵒᵖ ⥤ Type} {H' : ι → Type} [∀ i, Group (H' i)]

end pi

lemma prodMap_comp' {K L M Z W V : SSet.{0}} (f : K ⟶ L) (f' : L ⟶ M) (g : Z ⟶ W) (g' : W ⟶ V) :
    StableAdams.ArithmeticFractureSquare.Bar.prodMap f g ≫ StableAdams.ArithmeticFractureSquare.Bar.prodMap f' g' = StableAdams.ArithmeticFractureSquare.Bar.prodMap (f ≫ f') (g ≫ g') :=
  NatTrans.ext (funext fun _ => rfl)

lemma prodMap_id' (K Z : SSet.{0}) : StableAdams.ArithmeticFractureSquare.Bar.prodMap (𝟙 K) (𝟙 Z) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => rfl)

/-- The product of two isomorphisms of simplicial sets. -/
def prodIsoOf {K L Z W : SSet.{0}} (e1 : K ≅ L) (e2 : Z ≅ W) :
    StableAdams.ArithmeticFractureSquare.Bar.prodSSet K Z ≅ StableAdams.ArithmeticFractureSquare.Bar.prodSSet L W where
  hom := StableAdams.ArithmeticFractureSquare.Bar.prodMap e1.hom e2.hom
  inv := StableAdams.ArithmeticFractureSquare.Bar.prodMap e1.inv e2.inv
  hom_inv_id := by rw [prodMap_comp', e1.hom_inv_id, e2.hom_inv_id, prodMap_id']
  inv_hom_id := by rw [prodMap_comp', e1.inv_hom_id, e2.inv_hom_id, prodMap_id']

/-! ### The sphere factor -/

section sphere

variable (F : Type) [Field F]

/-- **The simplicial action of `N_i(F)` on the sphere model `S^i(F)`.** -/
def sphData (i : ℕ) : SimpActData ((sphereModel i).obj (unitsDisc F) ⋙ forget TopCat) (Normalizer i Fˣ) where
  act s := mActData F i s
  equivariant α v x := mAct_map F i α v x

/-- The trivial action of a group on the point. -/
def trivData (G : Type) [Group G] : SimpActData (constF PUnit) G where
  act _ := { act := fun x _ => x, act_one := fun _ => rfl, act_mul := fun _ _ _ => rfl }
  equivariant _ _ _ := rfl

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The normalizer group of the complement of the support. -/
abbrev compGroup : Type := ∀ t : {t : Fin n // t ∉ S}, Normalizer (J t.1) Fˣ

/-- The per-coordinate sphere actions over the support. -/
abbrev piSphData := piSimpAct fun k : Fin S.card => sphData F (J (sEnum S k))

/-- Splitting `G^J` into the support coordinates and the complement. -/
def eSplit (g : ∀ t, Normalizer (J t) Fˣ) : (∀ k : Fin S.card, Normalizer (J (sEnum S k)) Fˣ) × compGroup F J S :=
  (fun k => g (sEnum S k), fun t => g t.1)

lemma cast_idx {k k' : Fin S.card} (hk : k' = k) (a : ∀ k : Fin S.card, Normalizer (J (sEnum S k)) Fˣ)
    (h : sEnum S k' = sEnum S k) :
    cast (congrArg (fun t => Normalizer (J t) Fˣ) h) (a k') = a k := by
  subst hk; rfl

lemma eSplit_bijective : Function.Bijective (eSplit F J S) := by
  refine ⟨fun g g' h => funext fun t => ?_, fun p => ?_⟩
  · by_cases ht : t ∈ S
    · have key : ∀ t' (e : t' = t), g t' = g' t' → g t = g' t := by rintro _ rfl h; exact h
      exact key _ (sEnum_idx ht) (congrFun (congrArg Prod.fst h) (idx ht))
    · exact congrFun (congrArg Prod.snd h) ⟨t, ht⟩
  · refine ⟨fun t => if ht : t ∈ S then cast (congrArg (fun t => Normalizer (J t) Fˣ) (sEnum_idx ht)) (p.1 (idx ht))
      else p.2 ⟨t, ht⟩, Prod.ext (funext fun k => ?_) (funext fun t => ?_)⟩
    · change (if ht : sEnum S k ∈ S then _ else _) = p.1 k
      rw [dite_eq_left_of_eq_true (eq_true (Finset.orderEmbOfFin_mem S rfl k))]
      exact cast_idx F J S (idx_sEnum S k) p.1 (sEnum_idx _)
    · change (if ht : t.1 ∈ S then _ else _) = p.2 t
      rw [dite_eq_right_of_eq_false (eq_false t.2)]

/-- **The splitting coordinate functor** of the sphere factor. -/
def sphSplitCoord : SimpCoord (sphSimpData F J S) (prodSimpAct (piSphData F J S) (trivData (compGroup F J S))) where
  Φ _ :=
    { F := fun v => (v, PUnit.unit)
      L := fun _ g => eSplit F J S g
      tgt := fun _ _ => rfl
      one := fun _ => rfl
      mul := fun _ _ _ => rfl }
  F_natural _ _ := rfl
  L_natural _ _ _ := rfl

theorem isIso_sphSplitCoord : IsIso (sphSplitCoord F J S).ptDiagHom :=
  isIso_ptDiagHom_of_bijective _ (eSplit F J S) (eSplit_bijective F J S)
    (fun _ => ⟨fun _ _ h => congrArg Prod.fst h, fun p => ⟨p.1, rfl⟩⟩) (fun _ _ _ => rfl)

/-- **The sphere factor splits** as the product of the per-coordinate sphere homotopy-orbit nerves over the
support and the bar construction of the complementary normalizer group. -/
def sphSplitIso : ptDiag (sphSimpData F J S) ≅
    StableAdams.ArithmeticFractureSquare.Bar.prodSSet (StableAdams.ArithmeticFractureSquare.Bar.piSSet fun k : Fin S.card => ptDiag (sphData F (J (sEnum S k))))
      (ptDiag (trivData (compGroup F J S))) :=
  have := isIso_sphSplitCoord F J S
  asIso (sphSplitCoord F J S).ptDiagHom ≪≫ ptDiagProdIso _ _ ≪≫ prodIsoOf (ptDiagPiIso _) (Iso.refl _)

end sphere

/-! ### Teichmüller maps of the factors -/

section teich

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- The Teichmüller map of one sphere homotopy-orbit nerve. -/
def sphDataTeich (i : ℕ) : SimpCoord (sphData (Fqbar q) i) (sphData ℂ i) where
  Φ s :=
    { F := mIota E i s
      L := fun _ x => normalizerMap E.teich x
      tgt := fun v x => mIota_mAct E i s v x
      one := fun _ => map_one _
      mul := fun _ _ _ => map_mul _ _ _ }
  F_natural α v := by
    change (((sphereModel _).map (iota E)).app _ ≫ ((sphereModel _).obj CDisc).map α) v =
      (((sphereModel _).obj (FqDisc q)).map α ≫ ((sphereModel _).map (iota E)).app _) v
    rw [NatTrans.naturality]
  L_natural _ _ _ := rfl

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The Teichmüller map of the complementary bar construction. -/
def compTeich : SimpCoord (trivData (compGroup (Fqbar q) J S)) (trivData (compGroup ℂ J S)) where
  Φ _ :=
    { F := fun x => x
      L := fun _ g t => normalizerMap E.teich (g t)
      tgt := fun _ _ => rfl
      one := fun _ => funext fun _ => map_one _
      mul := fun _ _ _ => funext fun _ => map_mul _ _ _ }
  F_natural _ _ := rfl
  L_natural _ _ _ := rfl

variable (R : Type) [CommRing R]

end teich

end StableAdams.ArithmeticFractureSquare.PointNerve
