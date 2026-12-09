module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.NormalWord
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Adjunction

@[expose] public section

/-!
# Letter calculus for `𝔖E` along right-mapping simplices

Generic facts on the generators of `𝔖K` (`RigidificationAdjunction.Rig`) used to compare the comparison map
`RigidifiedRightCone.cmpR` with the unit `η`:

* `homS_eqToHom_app`: an `eqToHom` between hom simplicial sets of `𝔖K` along equalities of
  endpoints acts on `q`-simplices by conjugation with level `eqToHom`s;
* `eqToHom_gen`, `gen_eqToHom'`: such level `eqToHom`s are absorbed into a generator;
* `gen_split`: a letter whose chain passes through `j` at every level splits at `j`;
* `gen_initial`: a letter of a right-mapping simplex `σ ∈ Map^R_E(x, y)_n` that avoids the tip is
  an identity (the initial face of `σ` is constant at `x`).
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

universe u

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm

variable {K : SSet.{u}}

/-! ### Transport of hom simplices -/

/-- **`eqToHom` between hom simplicial sets of `𝔖K`** acts by conjugation with level `eqToHom`s. -/
lemma homS_eqToHom_app {a a' b b' : K _⦋0⦌} (ha : a = a') (hb : b = b')
    (h : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk a : Rig K) (Rig.mk b) : SSet.{u}) =
      EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk a' : Rig K) (Rig.mk b')) (q : ℕ)
    (f : mkO K q a ⟶ mkO K q b) :
    ((eqToHom h).app (op ⦋q⦌) f : mkO K q a' ⟶ mkO K q b') =
      eqToHom (congrArg (mkO K q) ha.symm) ≫ f ≫ eqToHom (congrArg (mkO K q) hb) := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma eqToHom_gen {q : ℕ} {x x' y : K _⦋0⦌} (l : Letter K q) (h : l.src = x ∧ l.tgt = y)
    (e : x' = x) :
    eqToHom (congrArg (mkO K q) e) ≫ gen (⟨l, h⟩ : @Quiver.Hom (Q K q) _ x y) =
      gen (⟨l, h.1.trans e.symm, h.2⟩ : @Quiver.Hom (Q K q) _ x' y) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

lemma gen_eqToHom' {q : ℕ} {x y y' : K _⦋0⦌} (l : Letter K q) (h : l.src = x ∧ l.tgt = y)
    (e : y = y') :
    gen (⟨l, h⟩ : @Quiver.Hom (Q K q) _ x y) ≫ eqToHom (congrArg (mkO K q) e) =
      gen (⟨l, h.1, h.2.trans e⟩ : @Quiver.Hom (Q K q) _ x y') := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

lemma eqToHom_gen_eqToHom {q : ℕ} {x x' y y' : K _⦋0⦌} (l : Letter K q)
    (h : l.src = x ∧ l.tgt = y) (e1 : x' = x) (e2 : y = y') (h' : l.src = x' ∧ l.tgt = y') :
    eqToHom (congrArg (mkO K q) e1) ≫ gen (⟨l, h⟩ : @Quiver.Hom (Q K q) _ x y) ≫
      eqToHom (congrArg (mkO K q) e2) = gen (⟨l, h'⟩ : @Quiver.Hom (Q K q) _ x' y') := by
  subst e1 e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-! ### Splitting a letter -/

section Split

variable {N q : ℕ}

/-- The part of a chain below `j`. -/
noncomputable def chL {a b : T.{u} N} (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (j : Fin (N + 1)) (hj : j ∈ sv p 0) :
    (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} N a.as.down) (tO.{u} N j)).obj (op ⦋q⦌) :=
  mkCh a.as.down j (fun i => (sv p i).filter (· ≤ j))
    (fun i i' hii' t ht => Finset.mem_filter.2 ⟨sv_mono p hii' (Finset.mem_filter.1 ht).1,
      (Finset.mem_filter.1 ht).2⟩)
    (fun i => Finset.mem_filter.2 ⟨a_mem_sv p i, (le_of_mem_sv p (sv_mono p (Fin.zero_le i) hj)).1⟩)
    (fun i => Finset.mem_filter.2 ⟨sv_mono p (Fin.zero_le i) hj, le_rfl⟩)
    (fun i t ht => ⟨(le_of_mem_sv p (Finset.mem_filter.1 ht).1).1, (Finset.mem_filter.1 ht).2⟩)

/-- The part of a chain above `j`. -/
noncomputable def chR {a b : T.{u} N} (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (j : Fin (N + 1)) (hj : j ∈ sv p 0) :
    (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} N j) (tO.{u} N b.as.down)).obj (op ⦋q⦌) :=
  mkCh j b.as.down (fun i => (sv p i).filter (j ≤ ·))
    (fun i i' hii' t ht => Finset.mem_filter.2 ⟨sv_mono p hii' (Finset.mem_filter.1 ht).1,
      (Finset.mem_filter.1 ht).2⟩)
    (fun i => Finset.mem_filter.2 ⟨sv_mono p (Fin.zero_le i) hj, le_rfl⟩)
    (fun i => Finset.mem_filter.2 ⟨b_mem_sv p i, (le_of_mem_sv p (sv_mono p (Fin.zero_le i) hj)).2⟩)
    (fun i t ht => ⟨(Finset.mem_filter.1 ht).2, (le_of_mem_sv p (Finset.mem_filter.1 ht).1).2⟩)

lemma sv_chL {a b : T.{u} N} (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (j : Fin (N + 1)) (hj : j ∈ sv p 0) (i : Fin (q + 1)) :
    sv (chL p j hj) i = (sv p i).filter (· ≤ j) := by
  ext t
  exact (mem_sv _ _ _).trans Iff.rfl

lemma sv_chR {a b : T.{u} N} (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (j : Fin (N + 1)) (hj : j ∈ sv p 0) (i : Fin (q + 1)) :
    sv (chR p j hj) i = (sv p i).filter (j ≤ ·) := by
  ext t
  exact (mem_sv _ _ _).trans Iff.rfl

/-- **Splitting a letter at a vertex visited at every level.** -/
lemma gen_split (σ : K _⦋N⦌) {a b : T.{u} N}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) (j : Fin (N + 1))
    (hj : j ∈ sv p 0) {x y : K _⦋0⦌} (h : vtx K σ a = x ∧ vtx K σ b = y) :
    gen (⟨⟨N, σ, a, b, p⟩, h⟩ : @Quiver.Hom (Q K q) _ x y) =
      gen (⟨⟨N, σ, tO N a.as.down, tO N j, chL p j hj⟩, h.1, rfl⟩ :
          @Quiver.Hom (Q K q) _ x (vtx K σ (tO N j))) ≫
        gen (⟨⟨N, σ, tO N j, tO N b.as.down, chR p j hj⟩, rfl, h.2⟩ :
          @Quiver.Hom (Q K q) _ (vtx K σ (tO N j)) y) := by
  rw [gen_comp σ _ _ _ _ _ h.1 rfl h.2]
  refine gen_eq_of_sv rfl rfl (fun i => ?_) _ _
  rw [sv_lcomp, sv_chL, sv_chR]
  ext t
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro ht
    rcases le_total t j with h' | h'
    · exact Or.inl ⟨ht, h'⟩
    · exact Or.inr ⟨ht, h'⟩
  · rintro (⟨ht, -⟩ | ⟨ht, -⟩) <;> exact ht

end Split

/-! ### Letters in the initial face of a right-mapping simplex -/

section Initial

open StableAdams.SectionedFibrationClassification.MappingSpace (RMap cst ini)

variable {E : SSet.{u}} {x y : E _⦋0⦌} {n q : ℕ}

/-- The chain pulled back along `[n] ⊆ [n + 1]`. -/
noncomputable def chIni {a b : T.{u} (n + 1)} (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (a' b' : Fin (n + 1)) (ha : a'.castSucc = a.as.down) (hb : b'.castSucc = b.as.down) :
    (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} n a') (tO.{u} n b')).obj (op ⦋q⦌) :=
  mkCh a' b' (fun i => Finset.univ.filter fun t => t.castSucc ∈ sv p i)
    (fun i i' hii' t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      sv_mono p hii' (Finset.mem_filter.1 ht).2⟩)
    (fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, ha ▸ a_mem_sv p i⟩)
    (fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, hb ▸ b_mem_sv p i⟩)
    (fun i t ht => by
      have := le_of_mem_sv p (Finset.mem_filter.1 ht).2
      rw [← ha, ← hb] at this
      exact ⟨Fin.castSucc_le_castSucc_iff.1 this.1, Fin.castSucc_le_castSucc_iff.1 this.2⟩)

lemma sv_chIni {a b : T.{u} (n + 1)} (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (a' b' : Fin (n + 1)) (ha : a'.castSucc = a.as.down) (hb : b'.castSucc = b.as.down)
    (i : Fin (q + 1)) :
    sv (chIni p a' b' ha hb) i = Finset.univ.filter fun t => t.castSucc ∈ sv p i := by
  ext t
  exact (mem_sv _ _ _).trans Iff.rfl

lemma ini_apply (t : Fin (n + 1)) : (ini n).toOrderHom t = t.castSucc :=
  congrFun Fin.succAbove_last t

/-- **A letter of a right-mapping simplex avoiding the tip is an identity.** -/
theorem gen_initial (σ : (RMap x y).obj (op ⦋n⦌)) (a b : T.{u} (n + 1))
    (hb : b.as.down ≠ Fin.last (n + 1))
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) {x₁ y₁ : E _⦋0⦌}
    (h : vtx E σ.1 a = x₁ ∧ vtx E σ.1 b = y₁) :
    ∃ hxy : x₁ = y₁, gen (⟨⟨n + 1, σ.1, a, b, p⟩, h⟩ : @Quiver.Hom (Q E q) _ x₁ y₁) =
      eqToHom (congrArg (mkO E q) hxy) := by
  have hab : a.as.down ≤ b.as.down := ab_le p
  have ha : a.as.down ≠ Fin.last (n + 1) := fun e =>
    hb (le_antisymm (Fin.le_last _) (e ▸ hab))
  obtain ⟨a', ha'⟩ := Fin.exists_castSucc_eq.2 ha
  obtain ⟨b', hb'⟩ := Fin.exists_castSucc_eq.2 hb
  set p' := chIni p a' b' ha' hb'
  have hA : (tf (ini n)).obj (tO.{u} n a') = a := by
    rw [tf_obj, ini_apply, ha']
  have hB : (tf (ini n)).obj (tO.{u} n b') = b := by
    rw [tf_obj, ini_apply, hb']
  -- replace the chain by the image of the pulled-back chain
  have h2 : vtx E σ.1 ((tf (ini n)).obj (tO.{u} n a')) = x₁ ∧
      vtx E σ.1 ((tf (ini n)).obj (tO.{u} n b')) = y₁ := by rw [hA, hB]; exact h
  have e1 : gen (⟨⟨n + 1, σ.1, a, b, p⟩, h⟩ : @Quiver.Hom (Q E q) _ x₁ y₁) =
      gen (⟨⟨n + 1, σ.1, (tf (ini n)).obj (tO.{u} n a'), (tf (ini n)).obj (tO.{u} n b'),
        ((tf (ini n)).map _ _).app _ p'⟩, h2⟩ : @Quiver.Hom (Q E q) _ x₁ y₁) := by
    refine gen_eq_of_sv hA.symm hB.symm (fun i => ?_) _ _
    rw [sv_tf, sv_chIni]
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ht
      have hne : t ≠ Fin.last (n + 1) := fun e =>
        hb (le_antisymm (Fin.le_last _) (e ▸ (le_of_mem_sv p ht).2))
      obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.2 hne
      exact ⟨t', ht, ini_apply t'⟩
    · rintro ⟨t', ht', rfl⟩
      rw [ini_apply]; exact ht'
  -- reindex along the initial face, where `σ` is constant
  have h3 : vtx E (E.map (ini n).op σ.1) (tO.{u} n a') = x₁ ∧
      vtx E (E.map (ini n).op σ.1) (tO.{u} n b') = y₁ := by
    rw [vtx_map, vtx_map]; exact h2
  rw [e1, ← gen_reidx (ini n) σ.1 _ _ p' h3]
  have hc : E.map (ini n).op σ.1 = E.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x := σ.2.1
  have h4 : vtx E (E.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) (tO.{u} n a') = x₁ ∧
      vtx E (E.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) (tO.{u} n b') = y₁ := by
    rw [← hc]; exact h3
  rw [gen_congrσ hc p' h3 h4]
  have h5 : vtx E x ((tf (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).obj (tO.{u} n a')) = x₁ ∧
      vtx E x ((tf (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).obj (tO.{u} n b')) = y₁ := by
    rw [← vtx_map, ← vtx_map]; exact h4
  rw [gen_reidx _ x _ _ p' h4 h5]
  exact gen_point x _ _ _ h5

end Initial

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
