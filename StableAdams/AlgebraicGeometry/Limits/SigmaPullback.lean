module

public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Fiber products of arbitrary coproducts of schemes

For any small
index, fiber products of schemes distribute over coproducts. For rank-preserving families
`f_n : A_n ⟶ D_n`, `g_n : C_n ⟶ D_n` the canonical map `∐ₙ Aₙ ×_{Dₙ} Cₙ ⟶ (∐ A) ×_{∐ D} (∐ C)`
is an isomorphism, and over a fixed base `∐_{(i,j)} Xᵢ ×_S Yⱼ ⟶ (∐ X) ×_S (∐ Y)` is an
isomorphism. Both are checked as open immersions with disjoint ranges which are surjective.
-/

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

open AlgebraicGeometry

section

variable {ι : Type} {A C D : ι → Scheme.{0}} (f : ∀ i, A i ⟶ D i) (g : ∀ i, C i ⟶ D i)

/-- The component maps `Aᵢ ×_{Dᵢ} Cᵢ ⟶ (∐ A) ×_{∐ D} (∐ C)`. -/
noncomputable def sigmaPbComp (i : ι) :
    pullback (f i) (g i) ⟶ pullback (Limits.Sigma.map f) (Limits.Sigma.map g) :=
  pullback.map (f i) (g i) (Limits.Sigma.map f) (Limits.Sigma.map g) (Sigma.ι A i) (Sigma.ι C i)
    (Sigma.ι D i) (Sigma.ι_map _ _).symm (Sigma.ι_map _ _).symm

lemma sigma_point_mem {X : ι → Scheme.{0}} (x : (∐ X : Scheme.{0})) :
    ∃ i, x ∈ Set.range (Sigma.ι X i) := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk X).surjective x
  exact ⟨i, y, (sigmaMk_mk X i y).symm⟩

lemma sigma_range_eq {X : ι → Scheme.{0}} {i j : ι} {x : (∐ X : Scheme.{0})}
    (hi : x ∈ Set.range (Sigma.ι X i)) (hj : x ∈ Set.range (Sigma.ι X j)) : i = j := by
  by_contra h
  have := disjoint_opensRange_sigmaι X i j h
  rw [← Scheme.Hom.coe_opensRange] at hi hj
  have h2 : Disjoint ((Sigma.ι X i).opensRange : Set (∐ X : Scheme.{0}))
      ((Sigma.ι X j).opensRange : Set (∐ X : Scheme.{0})) := by
    rw [Set.disjoint_iff]
    intro y ⟨h1, h2⟩
    have := this.le_bot ⟨h1, h2⟩
    exact this
  exact Set.disjoint_left.mp h2 hi hj

end

variable {ι : Type} {A C D : ι → Scheme.{0}} (f : ∀ i, A i ⟶ D i) (g : ∀ i, C i ⟶ D i)

instance (i : ι) : IsOpenImmersion (sigmaPbComp f g i) := by
  unfold sigmaPbComp; infer_instance

lemma range_sigmaPbComp (i : ι) :
    Set.range (sigmaPbComp f g i) =
      (pullback.fst (Limits.Sigma.map f) (Limits.Sigma.map g) : _ → _) ⁻¹' Set.range (Sigma.ι A i) ∩
        (pullback.snd (Limits.Sigma.map f) (Limits.Sigma.map g) : _ → _) ⁻¹' Set.range (Sigma.ι C i) :=
  Scheme.Pullback.range_map (f i) (g i) (Limits.Sigma.map f) (Limits.Sigma.map g) (Sigma.ι A i)
    (Sigma.ι C i) (Sigma.ι D i) (Sigma.ι_map _ _).symm (Sigma.ι_map _ _).symm

lemma map_range {i : ι} {x : (∐ A : Scheme.{0})} (hx : x ∈ Set.range (Sigma.ι A i)) :
    Limits.Sigma.map f x ∈ Set.range (Sigma.ι D i) := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨f i y, ?_⟩
  change (f i ≫ Sigma.ι D i) y = (Sigma.ι A i ≫ Limits.Sigma.map f) y
  rw [Sigma.ι_map]

theorem isIso_sigmaPb : IsIso (Sigma.desc (sigmaPbComp f g)) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨isOpenImmersion_sigmaDesc (α := sigmaPbComp f g) (hα := fun i j hij => ?_), ⟨fun p => ?_⟩⟩
  · change Disjoint (Set.range (sigmaPbComp f g i)) (Set.range (sigmaPbComp f g j))
    rw [range_sigmaPbComp, range_sigmaPbComp]
    refine Set.disjoint_left.mpr fun p hi hj => hij ?_
    exact sigma_range_eq hi.1 hj.1
  · obtain ⟨i, hi⟩ := sigma_point_mem ((pullback.fst (Limits.Sigma.map f) (Limits.Sigma.map g) : _ → _) p)
    obtain ⟨j, hj⟩ := sigma_point_mem ((pullback.snd (Limits.Sigma.map f) (Limits.Sigma.map g) : _ → _) p)
    have hij : i = j := by
      have e : Limits.Sigma.map f ((pullback.fst (Limits.Sigma.map f) (Limits.Sigma.map g) : _ → _) p) =
          Limits.Sigma.map g ((pullback.snd (Limits.Sigma.map f) (Limits.Sigma.map g) : _ → _) p) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
      exact sigma_range_eq (map_range f hi) (e ▸ map_range g hj)
    subst hij
    have hp : p ∈ Set.range (sigmaPbComp f g i) := by rw [range_sigmaPbComp]; exact ⟨hi, hj⟩
    obtain ⟨q, rfl⟩ := hp
    refine ⟨(Sigma.ι (fun i => pullback (f i) (g i)) i : _ ⟶ _) q, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]

section base

variable {ι ι' : Type} {S : Scheme.{0}} {X : ι → Scheme.{0}} {Y : ι' → Scheme.{0}}
  (p : ∀ i, X i ⟶ S) (q : ∀ j, Y j ⟶ S)

/-- The component maps `Xᵢ ×_S Yⱼ ⟶ (∐ X) ×_S (∐ Y)`. -/
noncomputable def sigmaPbBase (ij : ι × ι') :
    pullback (p ij.1) (q ij.2) ⟶ pullback (Sigma.desc p) (Sigma.desc q) :=
  pullback.map (p ij.1) (q ij.2) (Sigma.desc p) (Sigma.desc q) (Sigma.ι X ij.1) (Sigma.ι Y ij.2) (𝟙 S)
    (by rw [Category.comp_id, Sigma.ι_desc]) (by rw [Category.comp_id, Sigma.ι_desc])

instance (ij : ι × ι') : IsOpenImmersion (sigmaPbBase p q ij) := by
  unfold sigmaPbBase; infer_instance

lemma range_sigmaPbBase (ij : ι × ι') :
    Set.range (sigmaPbBase p q ij) =
      (pullback.fst (Sigma.desc p) (Sigma.desc q) : _ → _) ⁻¹' Set.range (Sigma.ι X ij.1) ∩
        (pullback.snd (Sigma.desc p) (Sigma.desc q) : _ → _) ⁻¹' Set.range (Sigma.ι Y ij.2) :=
  Scheme.Pullback.range_map (p ij.1) (q ij.2) (Sigma.desc p) (Sigma.desc q) (Sigma.ι X ij.1)
    (Sigma.ι Y ij.2) (𝟙 S) (by rw [Category.comp_id, Sigma.ι_desc]) (by rw [Category.comp_id, Sigma.ι_desc])

theorem isIso_sigmaPbBase : IsIso (Sigma.desc (sigmaPbBase p q)) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨isOpenImmersion_sigmaDesc (α := sigmaPbBase p q) (hα := fun ij kl hne => ?_), ⟨fun x => ?_⟩⟩
  · change Disjoint (Set.range (sigmaPbBase p q ij)) (Set.range (sigmaPbBase p q kl))
    rw [range_sigmaPbBase, range_sigmaPbBase]
    refine Set.disjoint_left.mpr fun x hi hj => hne ?_
    exact Prod.ext (sigma_range_eq hi.1 hj.1) (sigma_range_eq hi.2 hj.2)
  · obtain ⟨i, hi⟩ := sigma_point_mem ((pullback.fst (Sigma.desc p) (Sigma.desc q) : _ → _) x)
    obtain ⟨j, hj⟩ := sigma_point_mem ((pullback.snd (Sigma.desc p) (Sigma.desc q) : _ → _) x)
    have hx : x ∈ Set.range (sigmaPbBase p q (i, j)) := by rw [range_sigmaPbBase]; exact ⟨hi, hj⟩
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(Sigma.ι (fun ij : ι × ι' => pullback (p ij.1) (q ij.2)) (i, j) : _ ⟶ _) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]

end base

section ext

variable {ι ι' : Type} {S : Scheme.{0}} {X : ι → Scheme.{0}} {Y : ι' → Scheme.{0}}
  (p : ∀ i, X i ⟶ S) (q : ∀ j, Y j ⟶ S) {P Q : Scheme.{0}} {u : P ⟶ S} {v : Q ⟶ S}
  (α : ∐ X ⟶ P) (β : ∐ Y ⟶ Q) (hα : ∀ i, Sigma.ι X i ≫ α ≫ u = p i) (hβ : ∀ j, Sigma.ι Y j ≫ β ≫ v = q j)

/-- The component maps `Xᵢ ×_S Yⱼ ⟶ P ×_S Q` through decompositions `∐ X ≅ P`, `∐ Y ≅ Q`. -/
noncomputable def pbComp (i : ι) (j : ι') : pullback (p i) (q j) ⟶ pullback u v :=
  pullback.map (p i) (q j) u v (Sigma.ι X i ≫ α) (Sigma.ι Y j ≫ β) (𝟙 S)
    (by rw [Category.comp_id, Category.assoc, hα]) (by rw [Category.comp_id, Category.assoc, hβ])

include hα hβ in
/-- Maps out of `P ×_S Q` are determined on the components `Xᵢ ×_S Yⱼ`. -/
lemma pb_ext [IsIso α] [IsIso β] {W : Scheme.{0}} {f g : pullback u v ⟶ W}
    (h : ∀ i j, pbComp p q α β hα hβ i j ≫ f = pbComp p q α β hα hβ i j ≫ g) : f = g := by
  have h1 := isIso_sigmaPbBase p q
  have e1 : Sigma.desc p = α ≫ u := by ext i; rw [Sigma.ι_desc, hα]
  have e2 : Sigma.desc q = β ≫ v := by ext j; rw [Sigma.ι_desc, hβ]
  let Ψ := pullback.map (Sigma.desc p) (Sigma.desc q) u v α β (𝟙 S)
    (by rw [Category.comp_id, e1]) (by rw [Category.comp_id, e2])
  have e : ∀ i j, Sigma.ι _ (i, j) ≫ Sigma.desc (sigmaPbBase p q) ≫ Ψ = pbComp p q α β hα hβ i j := by
    intro i j
    rw [← Category.assoc, Sigma.ι_desc]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sigmaPbBase, pullback.lift_fst,
        Category.assoc, pbComp, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, sigmaPbBase, pullback.lift_snd,
        Category.assoc, pbComp, pullback.lift_snd]
  have e' : ∀ i j (k : pullback u v ⟶ W), Sigma.ι _ (i, j) ≫ Sigma.desc (sigmaPbBase p q) ≫ Ψ ≫ k =
      pbComp p q α β hα hβ i j ≫ k := by
    intro i j k; rw [← e i j]; simp only [Category.assoc]
  have : IsIso (Sigma.desc (sigmaPbBase p q) ≫ Ψ) := inferInstance
  rw [← cancel_epi (Sigma.desc (sigmaPbBase p q) ≫ Ψ)]
  apply Sigma.hom_ext
  rintro ⟨i, j⟩
  simp only [Category.assoc]
  rw [e', e', h]

@[reassoc] lemma pbComp_fst (i : ι) (j : ι') :
    pbComp p q α β hα hβ i j ≫ pullback.fst u v = pullback.fst _ _ ≫ Sigma.ι X i ≫ α :=
  pullback.lift_fst _ _ _

@[reassoc] lemma pbComp_snd (i : ι) (j : ι') :
    pbComp p q α β hα hβ i j ≫ pullback.snd u v = pullback.snd _ _ ≫ Sigma.ι Y j ≫ β :=
  pullback.lift_snd _ _ _

end ext

end StableAdams.AlgebraicPermutativeCategories
