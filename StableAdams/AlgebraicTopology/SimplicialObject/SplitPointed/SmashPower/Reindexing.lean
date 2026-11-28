module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.ConcatenationCoordinates
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate reindexing of smash powers, and associativity and symmetry of their products

The smash-power products, in particular the products `τ` of `S` and `ε` of `E`, are associative
and symmetric under the canonical coordinate identifications.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}
  {K : SplitSimplicial B} {s : SimplexCategory} {T : C} {m n : ℕ}

/-- Reindexing of a complement point of `K^{∧(n+1)}` along `e : Fin (m+1) → Fin (n+1)`: the
`k`-th coordinate is the `e k`-th input coordinate. -/
noncomputable def reC (e : Fin (m + 1) → Fin (n + 1)) (x : T ⟶ (K.smashPow n).obj' s) :
    T ⟶ (K.smashPow m).obj' s :=
  liftN (x ≫ (K.smashPow n).p s) m (fun k => x ≫ K.prj s n (e k))
    (fun k => by rw [Category.assoc, prj_p])

@[reassoc] lemma reC_prj (e : Fin (m + 1) → Fin (n + 1)) (x : T ⟶ (K.smashPow n).obj' s) (k : Fin (m + 1)) :
    reC e x ≫ K.prj s m k = x ≫ K.prj s n (e k) := liftN_prj _ _ _ _

lemma reC_p (e : Fin (m + 1) → Fin (n + 1)) (x : T ⟶ (K.smashPow n).obj' s) :
    reC e x ≫ (K.smashPow m).p s = x ≫ (K.smashPow n).p s := liftN_p _ _ _

lemma reC_comp {P : C} (q : P ⟶ T) (e : Fin (m + 1) → Fin (n + 1))
    (x : T ⟶ (K.smashPow n).obj' s) : q ≫ reC e x = reC e (q ≫ x) :=
  prjN_ext m fun k => by rw [Category.assoc, reC_prj, reC_prj, Category.assoc]

lemma reC_liftN {b : T ⟶ B} (e : Fin (m + 1) → Fin (n + 1)) (x : Fin (n + 1) → (T ⟶ K.obj' s))
    (h : ∀ j, x j ≫ K.p s = b) :
    reC e (liftN b n x h) = liftN b m (x ∘ e) (fun j => h _) :=
  prjN_ext m fun k => by rw [reC_prj, liftN_prj, liftN_prj]; rfl

variable (K s) in
/-- The reindexing map `(K^{∧(n+1)})_s ⟶ (K^{∧(m+1)})_s`, fixing the basepoint summand. -/
noncomputable def powRe (e : Fin (m + 1) → Fin (n + 1)) :
    B ⨿ (K.smashPow n).obj' s ⟶ B ⨿ (K.smashPow m).obj' s :=
  coprod.map (𝟙 B) (reC e (𝟙 _))

@[reassoc] lemma inl_powRe (e : Fin (m + 1) → Fin (n + 1)) :
    coprod.inl ≫ powRe K s e = coprod.inl := by
  rw [powRe, coprod.inl_map, Category.id_comp]

@[reassoc] lemma inr_powRe (e : Fin (m + 1) → Fin (n + 1)) (x : T ⟶ (K.smashPow n).obj' s) :
    x ≫ coprod.inr ≫ powRe K s e = reC e x ≫ coprod.inr := by
  rw [powRe, coprod.inr_map, ← Category.assoc, reC_comp, Category.comp_id]

section prodPts

variable {i j : ℕ}

@[reassoc] lemma prodApp_left (c : T ⟶ B ⨿ (K.smashPow i).obj' s) (d : T ⟶ B ⨿ (K.smashPow j).obj' s)
    (h : c ≫ splitStr ((K.smashPow i).p s) = d ≫ splitStr ((K.smashPow j).p s)) (b : T ⟶ B)
    (hb : c = b ≫ coprod.inl) : pullback.lift c d h ≫ prodApp i j s = b ≫ coprod.inl :=
  (lift_smashQ_of_left_assoc _ _ _ b hb ((K.powHom i j).app s).hom).trans
    (congrArg (b ≫ ·) ((K.powHom i j).app s).base)

@[reassoc] lemma prodApp_right (c : T ⟶ B ⨿ (K.smashPow i).obj' s) (d : T ⟶ B ⨿ (K.smashPow j).obj' s)
    (h : c ≫ splitStr ((K.smashPow i).p s) = d ≫ splitStr ((K.smashPow j).p s)) (b : T ⟶ B)
    (hb : d = b ≫ coprod.inl) : pullback.lift c d h ≫ prodApp i j s = b ≫ coprod.inl :=
  (lift_smashQ_of_right_assoc _ _ _ b hb ((K.powHom i j).app s).hom).trans
    (congrArg (b ≫ ·) ((K.powHom i j).app s).base)

@[reassoc] lemma prodApp_inr (c : T ⟶ B ⨿ (K.smashPow i).obj' s) (d : T ⟶ B ⨿ (K.smashPow j).obj' s)
    (h : c ≫ splitStr ((K.smashPow i).p s) = d ≫ splitStr ((K.smashPow j).p s))
    (x : T ⟶ (K.smashPow i).obj' s) (y : T ⟶ (K.smashPow j).obj' s) (hx : c = x ≫ coprod.inr)
    (hy : d = y ≫ coprod.inr) (hxy : x ≫ (K.smashPow i).p s = y ≫ (K.smashPow j).p s) :
    pullback.lift c d h ≫ prodApp i j s =
      liftN (x ≫ (K.smashPow i).p s) (i + j + 1) (catCoord i j x y) (catCoord_p x y hxy) ≫
        coprod.inr :=
  (lift_smashQ_of_inr_assoc _ _ _ x y hx hy ((K.powHom i j).app s).hom).trans (powHom_inr i j x y hxy)

end prodPts

/-- The canonical identification of coordinates for a triple concatenation. -/
lemma catIdx3 (i j k : ℕ) : i + (j + k + 1) + 1 + 1 = i + j + 1 + k + 1 + 1 := by omega

lemma catCoord_assoc {i j k : ℕ} (x : T ⟶ (K.smashPow i).obj' s) (y : T ⟶ (K.smashPow j).obj' s)
    (z : T ⟶ (K.smashPow k).obj' s) (hxy : x ≫ (K.smashPow i).p s = y ≫ (K.smashPow j).p s)
    (hyz : y ≫ (K.smashPow j).p s = z ≫ (K.smashPow k).p s) (r : Fin (i + (j + k + 1) + 1 + 1)) :
    catCoord (i + j + 1) k (liftN (x ≫ (K.smashPow i).p s) (i + j + 1) (catCoord i j x y)
        (catCoord_p x y hxy)) z (Fin.cast (catIdx3 i j k) r) =
      catCoord i (j + k + 1) x (liftN (y ≫ (K.smashPow j).p s) (j + k + 1) (catCoord j k y z)
        (catCoord_p y z hyz)) r := by
  have hv : (Fin.cast (catIdx3 i j k) r).val = r.val := rfl
  by_cases h1 : r.val < i + 1
  · rw [catCoord_lt _ _ _ (by rw [hv]; omega), liftN_prj, catCoord_lt _ _ _ (by simpa using h1),
      catCoord_lt _ _ _ h1]
    rfl
  by_cases h2 : r.val < i + j + 1 + 1
  · rw [catCoord_lt _ _ _ (by rw [hv]; omega), liftN_prj, catCoord_ge _ _ _ (by simpa using h1),
      catCoord_ge _ _ _ h1, liftN_prj, catCoord_lt _ _ _ (by simp; omega)]
    rfl
  · rw [catCoord_ge _ _ _ (by rw [hv]; omega), catCoord_ge _ _ _ h1, liftN_prj,
      catCoord_ge _ _ _ (by simp; omega)]
    congr 2
    ext
    simp
    omega

/-- Associativity of `τ` and `ε`: the two
parenthesizations of the smash-power product `K^{∧(i+1)} ×_B K^{∧(j+1)} ×_B K^{∧(k+1)}` agree
after the canonical coordinate identification `Fin (i+(j+k+1)+2) = Fin ((i+j+1)+k+2)`. -/
theorem prodApp_assoc {i j k : ℕ} (c : T ⟶ B ⨿ (K.smashPow i).obj' s)
    (d : T ⟶ B ⨿ (K.smashPow j).obj' s) (e : T ⟶ B ⨿ (K.smashPow k).obj' s)
    (hcd : c ≫ splitStr ((K.smashPow i).p s) = d ≫ splitStr ((K.smashPow j).p s))
    (hde : d ≫ splitStr ((K.smashPow j).p s) = e ≫ splitStr ((K.smashPow k).p s)) :
    pullback.lift (pullback.lift c d hcd ≫ prodApp i j s) e (by rw [prodApp_str, hcd, hde]) ≫
        prodApp (i + j + 1) k s ≫ powRe K s (Fin.cast (catIdx3 i j k)) =
      pullback.lift c (pullback.lift d e hde ≫ prodApp j k s) (by rw [prodApp_str, hcd]) ≫
        prodApp i (j + k + 1) s := by
  apply split_ext3 c d e
  intro P q hc hd he
  have L : ∀ {a b : ℕ} (u₁ : T ⟶ B ⨿ (K.smashPow a).obj' s) (u₂ : T ⟶ B ⨿ (K.smashPow b).obj' s)
      hu, q ≫ pullback.lift u₁ u₂ hu ≫ prodApp a b s =
        pullback.lift (q ≫ u₁) (q ≫ u₂) (by rw [Category.assoc, hu, Category.assoc]) ≫
          prodApp a b s := fun _ _ _ => by rw [← Category.assoc, comp_pullbackLift]
  conv_lhs => rw [← Category.assoc, ← Category.assoc, comp_pullbackLift, Category.assoc,
    liftEqG (L c d hcd) rfl]
  conv_rhs => rw [L, liftEqG rfl (L d e hde)]
  rcases hc with ⟨b, hb⟩ | ⟨x, hx⟩
  · rw [liftEqG (prodApp_left _ _ _ b hb) rfl, prodApp_left_assoc _ _ _ b rfl, inl_powRe,
      prodApp_left _ _ _ b hb]
  rcases hd with ⟨b, hb⟩ | ⟨y, hy⟩
  · rw [liftEqG (prodApp_right _ _ _ b hb) rfl, prodApp_left_assoc _ _ _ b rfl, inl_powRe,
      liftEqG rfl (prodApp_left _ _ _ b hb), prodApp_right _ _ _ b rfl]
  rcases he with ⟨b, hb⟩ | ⟨z, hz⟩
  · rw [prodApp_right_assoc _ _ _ b hb, inl_powRe, liftEqG rfl (prodApp_right _ _ _ b hb),
      prodApp_right _ _ _ b rfl]
  have hxy : x ≫ (K.smashPow i).p s = y ≫ (K.smashPow j).p s := by
    have := q ≫= hcd
    rw [reassoc_of% hx, reassoc_of% hy, inr_splitStr, inr_splitStr] at this
    exact this
  have hyz : y ≫ (K.smashPow j).p s = z ≫ (K.smashPow k).p s := by
    have := q ≫= hde
    rw [reassoc_of% hy, reassoc_of% hz, inr_splitStr, inr_splitStr] at this
    exact this
  rw [liftEqG (prodApp_inr _ _ _ x y hx hy hxy) rfl,
    prodApp_inr_assoc _ _ _ _ z rfl hz (by rw [liftN_p, hxy, hyz]), inr_powRe, reC_liftN,
    liftEqG rfl (prodApp_inr _ _ _ y z hy hz hyz), prodApp_inr _ _ _ x _ hx rfl (by
      rw [liftN_p, hxy])]
  congr 1
  apply prjN_ext
  intro r
  rw [liftN_prj, liftN_prj]
  exact catCoord_assoc x y z hxy hyz r

/-- The block swap of coordinate intervals `Fin (j+i+2) ⟶ Fin (i+j+2)`: the first `j+1`
coordinates go to the last block and the last `i+1` to the first. -/
def swapIdx (i j : ℕ) (k : Fin (j + i + 1 + 1)) : Fin (i + j + 1 + 1) :=
  ⟨if k.val < j + 1 then i + 1 + k.val else k.val - (j + 1), by split_ifs <;> omega⟩

lemma catCoord_swap {i j : ℕ} (x : T ⟶ (K.smashPow i).obj' s) (y : T ⟶ (K.smashPow j).obj' s)
    (k : Fin (j + i + 1 + 1)) : catCoord j i y x k = catCoord i j x y (swapIdx i j k) := by
  by_cases hk : k.val < j + 1
  · have hv : (swapIdx i j k).val = i + 1 + k.val := by simp [swapIdx, hk]
    rw [catCoord_lt _ _ _ hk, catCoord_ge _ _ _ (by omega)]
    congr 2
    ext
    simp only [hv]
    omega
  · have hv : (swapIdx i j k).val = k.val - (j + 1) := by simp [swapIdx, hk]
    rw [catCoord_ge _ _ _ hk, catCoord_lt _ _ _ (by omega)]
    congr 2
    ext
    simp only [hv]

/-- Symmetry of `τ` and `ε`: swapping the two
factors of the smash-power product is realized by the block swap of coordinates. -/
theorem prodApp_comm {i j : ℕ} (c : T ⟶ B ⨿ (K.smashPow i).obj' s)
    (d : T ⟶ B ⨿ (K.smashPow j).obj' s)
    (hcd : c ≫ splitStr ((K.smashPow i).p s) = d ≫ splitStr ((K.smashPow j).p s)) :
    pullback.lift d c hcd.symm ≫ prodApp j i s =
      pullback.lift c d hcd ≫ prodApp i j s ≫ powRe K s (swapIdx i j) := by
  apply split_ext2 c d
  intro P q hc hd
  have L : ∀ {a b : ℕ} (u₁ : T ⟶ B ⨿ (K.smashPow a).obj' s) (u₂ : T ⟶ B ⨿ (K.smashPow b).obj' s)
      hu, q ≫ pullback.lift u₁ u₂ hu ≫ prodApp a b s =
        pullback.lift (q ≫ u₁) (q ≫ u₂) (by rw [Category.assoc, hu, Category.assoc]) ≫
          prodApp a b s := fun _ _ _ => by rw [← Category.assoc, comp_pullbackLift]
  conv_lhs => rw [L]
  conv_rhs => rw [← Category.assoc, ← Category.assoc, comp_pullbackLift, Category.assoc]
  rcases hc with ⟨b, hb⟩ | ⟨x, hx⟩
  · rw [prodApp_right _ _ _ b hb, prodApp_left_assoc _ _ _ b hb, inl_powRe]
  rcases hd with ⟨b, hb⟩ | ⟨y, hy⟩
  · rw [prodApp_left _ _ _ b hb, prodApp_right_assoc _ _ _ b hb, inl_powRe]
  have hxy : x ≫ (K.smashPow i).p s = y ≫ (K.smashPow j).p s := by
    have := q ≫= hcd
    rw [reassoc_of% hx, reassoc_of% hy, inr_splitStr, inr_splitStr] at this
    exact this
  rw [prodApp_inr _ _ _ y x hy hx hxy.symm, prodApp_inr_assoc _ _ _ x y hx hy hxy, inr_powRe,
    reC_liftN]
  congr 1
  apply prjN_ext
  intro r
  rw [liftN_prj, liftN_prj]
  exact catCoord_swap x y r

section packaged

variable (K)

lemma powProduct_app (i j : ℕ) (s' : SimplexCategoryᵒᵖ) :
    (powProduct K i j).app s' = prodApp i j s'.unop := rfl

lemma powProduct_str (i j : ℕ) (s' : SimplexCategoryᵒᵖ) :
    (powProduct K i j).app s' ≫ splitStr ((K.smashPow (i + j + 1)).p s'.unop) =
      prodToBase ((K.smashPow i).p s'.unop) ((K.smashPow j).p s'.unop) :=
  (Category.assoc _ _ _).trans ((congrArg (smashQ _ _ ≫ ·) ((K.powHom i j).app s'.unop).comm).trans
    (smashQ_str ((K.smashPow i).p s'.unop) ((K.smashPow j).p s'.unop)))

end packaged

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
