module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Std.Internal.Order.Automation
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Inner-horn cell attachments as explicit data

A pushout of a coproduct of inner horn inclusions `f : A ⟶ B` is recorded as `CellData f`:
the cells `χᵢ : Δ[Nᵢ + 2] ⟶ B` with attaching maps `ψᵢ : Λ[Nᵢ + 2, kᵢ] ⟶ A`, `f` mono, every
simplex of `B` in the range of `f` or of some `χᵢ`, and the `χᵢ` jointly injective off the range
of `f`.

* `cellData_of_mem`: every map in `(coproducts innerHornInclusions).pushouts` has cell data.
-/

open CategoryTheory Limits MorphismProperty Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet

/-- **Cell data** of an inner-horn cell attachment `f : A ⟶ B`. -/
structure CellData {A B : SSet.{u}} (f : A ⟶ B) where
  /-- the cells -/
  I : Type u
  /-- dimension minus two -/
  N : I → ℕ
  /-- the missing face -/
  k : ∀ i, Fin (N i + 3)
  hk0 : ∀ i, 0 < k i
  hkm : ∀ i, k i < Fin.last (N i + 2)
  /-- the characteristic maps -/
  χ : ∀ i, (Δ[N i + 2] : SSet.{u}) ⟶ B
  /-- the attaching maps -/
  ψ : ∀ i, (Λ[N i + 2, k i] : SSet.{u}) ⟶ A
  w : ∀ i, Λ[N i + 2, k i].ι ≫ χ i = ψ i ≫ f
  mono : Mono f
  cover : ∀ (n : ℕ) (s : B _⦋n⦌), (∃ a, f.app _ a = s) ∨ ∃ i, ∃ z : (Δ[N i + 2] : SSet.{u}) _⦋n⦌,
    (χ i).app _ z = s
  inj : ∀ (n : ℕ) (i i' : I) (z : (Δ[N i + 2] : SSet.{u}) _⦋n⦌) (z' : (Δ[N i' + 2] : SSet.{u}) _⦋n⦌),
    (χ i).app _ z = (χ i').app _ z' → (∀ a, f.app _ a ≠ (χ i).app _ z) → i = i' ∧ HEq z z'
  disj : ∀ (n : ℕ) (i : I) (z : (Δ[N i + 2] : SSet.{u}) _⦋n⦌), z ∉ (Λ[N i + 2, k i]).obj _ →
    ∀ a, f.app _ a ≠ (χ i).app _ z

/-! ### Separating maps out of pushouts and coproducts of types -/

section Types

variable {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

open Classical in
/-- The map recording the points off the range of `l`. -/
noncomputable def offFun (x : X₃) : Option X₃ := if x ∈ Set.range l then none else some x

open Classical in
lemma offL_w : t ≫ (↾fun _ => (none : Option X₃) : X₂ ⟶ Option X₃) =
    l ≫ (↾(offFun (l := l)) : X₃ ⟶ Option X₃) := by
  apply ConcreteCategory.hom_ext
  intro s
  change none = if l s ∈ Set.range l then none else some (l s)
  exact (ite_eq_left_iff.2 (fun h => absurd ⟨s, rfl⟩ h)).symm

/-- The map `X₄ → Option X₃` recording the points off the range of `l`. -/
noncomputable def offL (h : IsPushout t l r b) : X₄ ⟶ Option X₃ :=
  h.desc _ _ offL_w

lemma offL_r (h : IsPushout t l r b) (x : X₂) : offL h (r x) = none :=
  ConcreteCategory.congr_hom (h.inl_desc _ _ offL_w) x

open Classical in
lemma offL_b (h : IsPushout t l r b) (x : X₃) (hx : x ∉ Set.range l) : offL h (b x) = some x := by
  have := ConcreteCategory.congr_hom (h.inr_desc _ _ offL_w) x
  refine this.trans ?_
  change (if x ∈ Set.range l then none else some x) = some x
  exact ite_eq_right_iff.2 (fun h => absurd h hx)

lemma po_inj (h : IsPushout t l r b) (x y : X₃) (hx : ∀ a, r a ≠ b x) (hxy : b x = b y) :
    x = y := by
  have hxl : x ∉ Set.range l := by
    rintro ⟨s, rfl⟩
    exact hx (t s) (ConcreteCategory.congr_hom h.w s)
  have hyl : y ∉ Set.range l := by
    rintro ⟨s, rfl⟩
    exact hx (t s) ((ConcreteCategory.congr_hom h.w s).trans hxy.symm)
  have := (offL_b h x hxl).symm.trans ((congrArg (offL h) hxy).trans (offL_b h y hyl))
  exact Option.some_injective _ this

variable {J : Type u} {F : Discrete J ⥤ Type u} {c : Cocone F}

/-- The cocone to the sigma type. -/
def sigCocone (F : Discrete J ⥤ Type u) : Cocone F where
  pt := Σ j : J, F.obj ⟨j⟩
  ι :=
    { app := fun j => ↾fun z => ⟨j.as, z⟩
      naturality := by
        intro i j hij
        rcases i with ⟨i⟩
        rcases j with ⟨j⟩
        obtain rfl : i = j := Discrete.eq_of_hom hij
        obtain rfl : hij = 𝟙 _ := Subsingleton.elim _ _
        apply ConcreteCategory.hom_ext
        intro z
        change (⟨i, F.map (𝟙 _) z⟩ : Σ j : J, F.obj ⟨j⟩) = ⟨i, z⟩
        rw [F.map_id]
        rfl }

/-- The map from a coproduct to the sigma type. -/
noncomputable def toSig (hc : IsColimit c) : c.pt ⟶ (Σ j : J, F.obj ⟨j⟩) :=
  hc.desc (sigCocone F)

lemma toSig_ι (hc : IsColimit c) (j : J) (z : F.obj ⟨j⟩) :
    toSig hc (c.ι.app ⟨j⟩ z) = ⟨j, z⟩ :=
  ConcreteCategory.congr_hom (hc.fac (sigCocone F) ⟨j⟩) z

lemma cop_inj (hc : IsColimit c) (j j' : J) (z : F.obj ⟨j⟩) (z' : F.obj ⟨j'⟩)
    (h : c.ι.app ⟨j⟩ z = c.ι.app ⟨j'⟩ z') : j = j' ∧ HEq z z' := by
  have := (toSig_ι hc j z).symm.trans ((congrArg (toSig hc) h).trans (toSig_ι hc j' z'))
  exact Sigma.mk.inj_iff.1 this

end Types

/-! ### Cell data of a pushout of a coproduct of inner horns -/

lemma innerHorn_arrow {P Q : SSet.{u}} {g : P ⟶ Q} (hg : innerHornInclusions g) :
    ∃ (n : ℕ) (i : Fin (n + 3)) (_ : 0 < i) (_ : i < Fin.last (n + 2)),
      CategoryTheory.Arrow.mk g = CategoryTheory.Arrow.mk Λ[n + 2, i].ι := by
  cases hg with
  | intro i h0 hn => exact ⟨_, i, h0, hn, rfl⟩

lemma pushouts_le_inner :
    (coproducts.{u} innerHornInclusions.{u}).pushouts ≤ innerAnodyneExtensions.{u} := by
  rw [pushouts_le_iff, coproducts_le_iff]
  intro _ _ g hg
  obtain @⟨n, i, h0, hn⟩ := hg
  exact innerAnodyneExtensions.horn_ι h0 hn

section Derive

variable {A B : SSet.{u}} {f : A ⟶ B}

/-- **Every pushout of a coproduct of inner horn inclusions has cell data.** -/
noncomputable def cellData_of_mem (hf : (coproducts.{u} innerHornInclusions.{u}).pushouts f) :
    CellData f := by
  choose X' Y' p t b hp sq using hf
  rw [coproducts_iff] at hp
  choose J hp using hp
  have key : ∃ (X₁ X₂ : Discrete J ⥤ SSet.{u}) (c₁ : Cocone X₁) (c₂ : Cocone X₂)
      (h₁ : IsColimit c₁) (_ : IsColimit c₂) (φ : X₁ ⟶ X₂)
      (_ : innerHornInclusions.functorCategory (Discrete J) φ) (e₁ : c₁.pt = X') (e₂ : c₂.pt = Y'),
      p = eqToHom e₁.symm ≫ h₁.desc (Cocone.mk _ (φ ≫ c₂.ι)) ≫ eqToHom e₂ := by
    cases hp with
    | mk X₁ X₂ c₁ c₂ h₁ h₂ φ hφ => exact ⟨X₁, X₂, c₁, c₂, h₁, h₂, φ, hφ, rfl, rfl, by simp⟩
  choose X₁ X₂ c₁ c₂ h₁ h₂ φ hφ e₁ e₂ hpd using key
  subst e₁ e₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hpd
  subst hpd
  have hcell := fun j : J => innerHorn_arrow (hφ ⟨j⟩)
  choose N k hk0 hkm hA using hcell
  have hA' := fun j => (CategoryTheory.Arrow.mk_eq_mk_iff _ _).1 (hA j)
  choose eX eY hφj using hA'
  have hmono : Mono f := by
    have := pushouts_le_inner f ⟨_, _, _, _, _,
      (coproducts_iff _ _).2 ⟨J, ⟨X₁, X₂, c₁, c₂, h₁, h₂, φ, hφ⟩⟩, sq⟩
    exact KanQuillen.anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ this)
  refine
    { I := J
      N := N
      k := k
      hk0 := hk0
      hkm := hkm
      χ := fun j => eqToHom (eY j).symm ≫ c₂.ι.app ⟨j⟩ ≫ b
      ψ := fun j => eqToHom (eX j).symm ≫ c₁.ι.app ⟨j⟩ ≫ t
      w := fun j => ?_
      mono := hmono
      cover := fun n s => ?_
      inj := fun n j j' z z' hzz' hz => ?_
      disj := fun n j z hz a ha => ?_ }
  · have e1 : Λ[N j + 2, k j].ι ≫ eqToHom (eY j).symm = eqToHom (eX j).symm ≫ φ.app ⟨j⟩ := by
      rw [hφj j]; simp
    have e2 : c₁.ι.app ⟨j⟩ ≫ h₁.desc (Cocone.mk _ (φ ≫ c₂.ι)) = φ.app ⟨j⟩ ≫ c₂.ι.app ⟨j⟩ :=
      h₁.fac _ _
    calc Λ[N j + 2, k j].ι ≫ eqToHom (eY j).symm ≫ c₂.ι.app ⟨j⟩ ≫ b
        = (Λ[N j + 2, k j].ι ≫ eqToHom (eY j).symm) ≫ c₂.ι.app ⟨j⟩ ≫ b := by
          simp only [Category.assoc]
      _ = eqToHom (eX j).symm ≫ (φ.app ⟨j⟩ ≫ c₂.ι.app ⟨j⟩) ≫ b := by
          rw [e1]; simp only [Category.assoc]
      _ = eqToHom (eX j).symm ≫ c₁.ι.app ⟨j⟩ ≫ h₁.desc (Cocone.mk _ (φ ≫ c₂.ι)) ≫ b := by
          rw [← e2]; simp only [Category.assoc]
      _ = (eqToHom (eX j).symm ≫ c₁.ι.app ⟨j⟩ ≫ t) ≫ f := by
          rw [← sq.w]; simp only [Category.assoc]
  · have hpo := sq.map ((evaluation _ _).obj (op ⦋n⦌))
    simp only [evaluation_obj_map] at hpo
    rcases Types.eq_or_eq_of_isPushout hpo s with ⟨a, ha⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨a, ha⟩
    · have hc := isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) h₂
      obtain ⟨⟨j⟩, z, hz⟩ := Types.jointly_surjective_of_isColimit hc y
      refine Or.inr ⟨j, (eqToHom (eY j)).app _ z, ?_⟩
      have e : (eqToHom (eY j).symm).app _ ((eqToHom (eY j)).app _ z) = z :=
        congrArg (fun g => g.app (op ⦋n⦌) z) ((eqToHom_trans (eY j) (eY j).symm).trans (eqToHom_refl _ _))
      change b.app _ ((c₂.ι.app ⟨j⟩).app _ ((eqToHom (eY j).symm).app _ ((eqToHom (eY j)).app _ z))) = s
      rw [e]
      exact (congrArg (b.app _) hz).trans hy
  · have hpo := sq.map ((evaluation _ _).obj (op ⦋n⦌))
    simp only [evaluation_obj_map] at hpo
    have hc := isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) h₂
    have h1 := po_inj hpo _ _ hz hzz'
    obtain ⟨rfl, h2⟩ := cop_inj hc j j' _ _ h1
    refine ⟨rfl, heq_of_eq ?_⟩
    have hinj : Function.Injective ((eqToHom (eY j).symm).app (op ⦋n⦌)) :=
      (mono_iff_injective _).1 inferInstance
    exact hinj (eq_of_heq h2)
  · have hpo := sq.map ((evaluation _ _).obj (op ⦋n⦌))
    simp only [evaluation_obj_map] at hpo
    have hc₁ := isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) h₁
    have hc := isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) h₂
    set x := (c₂.ι.app ⟨j⟩).app _ ((eqToHom (eY j).symm).app _ z) with hx
    have hxl : x ∉ Set.range ((h₁.desc (Cocone.mk _ (φ ≫ c₂.ι))).app (op ⦋n⦌)) := by
      rintro ⟨y, hy⟩
      obtain ⟨⟨j'⟩, w, rfl⟩ := Types.jointly_surjective_of_isColimit hc₁ y
      have e2 := congrArg (fun g => g.app (op ⦋n⦌) w) (h₁.fac (Cocone.mk _ (φ ≫ c₂.ι)) ⟨j'⟩)
      change (h₁.desc (Cocone.mk _ (φ ≫ c₂.ι))).app _ ((c₁.ι.app ⟨j'⟩).app _ w) =
        (c₂.ι.app ⟨j'⟩).app _ ((φ.app ⟨j'⟩).app _ w) at e2
      have hy' : (c₂.ι.app ⟨j'⟩).app _ ((φ.app ⟨j'⟩).app _ w) = x := e2.symm.trans hy
      obtain ⟨rfl, h3⟩ := cop_inj hc j' j _ _ hy'
      have h4 := eq_of_heq h3
      rw [hφj j'] at h4
      change (eqToHom (eY j').symm).app _ ((Λ[N j' + 2, k j'].ι).app _ ((eqToHom (eX j')).app _ w)) =
        (eqToHom (eY j').symm).app _ z at h4
      have hinj : Function.Injective ((eqToHom (eY j').symm).app (op ⦋n⦌)) :=
        (mono_iff_injective _).1 inferInstance
      have h5 := hinj h4
      apply hz
      rw [← h5]
      exact ((eqToHom (eX j')).app _ w).2
    have := (offL_r hpo a).symm.trans ((congrArg (offL hpo) ha).trans (offL_b hpo x hxl))
    exact absurd this (by simp)

end Derive

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
