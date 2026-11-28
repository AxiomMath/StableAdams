module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Čech terms over a separated base

For `f : U ⟶ X` write `cech f n = widePullback X (fun _ : Fin (n+1) => U) (fun _ => f)`. This is the
`n`-th term of the Čech nerve, with `n+1` factors.

* `cechSuccIso`: `cech f (n+1) ≅ pullback (base of cech f n) f`;
* **`isAffine_cech`**: if `U` is affine and `X` is separated, every Čech term is affine.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

variable {X U : Scheme.{u}} (f : U ⟶ X)

/-- The Čech term with `n + 1` factors. -/
abbrev cech (n : ℕ) : Scheme.{u} := widePullback X (fun _ : Fin (n + 1) => U) (fun _ => f)

/-- Its base map. -/
abbrev cechBase (n : ℕ) : cech f n ⟶ X := WidePullback.base (fun _ : Fin (n + 1) => f)

/-- Its projections. -/
abbrev cechπ (n : ℕ) (i : Fin (n + 1)) : cech f n ⟶ U := WidePullback.π (fun _ : Fin (n + 1) => f) i

lemma cechπ_f (n : ℕ) (i : Fin (n + 1)) : cechπ f n i ≫ f = cechBase f n :=
  WidePullback.π_arrow _ i

lemma cech_hom_ext {n : ℕ} {T : Scheme.{u}} {a b : T ⟶ cech f n}
    (h : ∀ i, a ≫ cechπ f n i = b ≫ cechπ f n i) : a = b := by
  apply WidePullback.hom_ext
  · exact h
  · change a ≫ cechBase f n = b ≫ cechBase f n
    rw [← cechπ_f f n 0, ← Category.assoc, ← Category.assoc, h 0]

/-- `cech f (n+1) ≅ pullback (cechBase f n) f`. -/
def cechSuccIso (n : ℕ) : cech f (n + 1) ≅ pullback (cechBase f n) f where
  hom := pullback.lift
    (WidePullback.lift (cechBase f (n + 1)) (fun i => cechπ f (n + 1) i.castSucc)
      (fun i => cechπ_f f _ _))
    (cechπ f (n + 1) (Fin.last _)) (by rw [WidePullback.lift_base, cechπ_f])
  inv := WidePullback.lift (pullback.fst _ _ ≫ cechBase f n)
    (Fin.lastCases (pullback.snd _ _) fun i => pullback.fst _ _ ≫ cechπ f n i)
    (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.lastCases_last, ← pullback.condition]
      · rw [Fin.lastCases_castSucc, Category.assoc, cechπ_f])
  hom_inv_id := by
    refine cech_hom_ext f fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Category.assoc, WidePullback.lift_π, Fin.lastCases_last, pullback.lift_snd,
        Category.id_comp]
    · rw [Category.assoc, WidePullback.lift_π, Fin.lastCases_castSucc, pullback.lift_fst_assoc,
        WidePullback.lift_π, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · refine cech_hom_ext f fun i => ?_
      rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, WidePullback.lift_π,
        WidePullback.lift_π, Fin.lastCases_castSucc, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, WidePullback.lift_π, Fin.lastCases_last,
        Category.id_comp]

/-- `cech f 0 ≅ U`. -/
def cechZeroIso : cech f 0 ≅ U where
  hom := cechπ f 0 0
  inv := WidePullback.lift f (fun _ => 𝟙 U) (fun _ => Category.id_comp _)
  hom_inv_id := by
    refine cech_hom_ext f fun i => ?_
    rw [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp,
      Fin.fin_one_eq_zero i]
  inv_hom_id := WidePullback.lift_π _ _ _ _ _

/-- A map from an affine scheme to a separated scheme is affine. -/
lemma isAffineHom_of_isAffine_of_isSeparated {T : Scheme.{u}} [IsAffine T] [X.IsSeparated]
    (g : T ⟶ X) : IsAffineHom g :=
  IsAffineHom.of_comp g (terminal.from X)

/-- **Čech terms of an affine scheme over a separated base are affine.** -/
theorem isAffine_cech [IsAffine U] [X.IsSeparated] : ∀ n, IsAffine (cech f n)
  | 0 => isAffine_of_isAffineHom (cechZeroIso f).hom
  | n + 1 => by
    haveI := isAffine_cech n
    haveI := isAffineHom_of_isAffine_of_isSeparated f
    exact isAffine_of_isAffineHom (cechSuccIso f n).hom

/-! ### Čech terms of a limit -/

section limit

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (t : D ⟶ (Functor.const I).obj X)
  {c : Cone D} (hc : IsLimit c) {τ : c.pt ⟶ X} (hτ : ∀ i, c.π.app i ≫ t.app i = τ) (n : ℕ)

/-- The Čech map along a map over `X`. -/
def cechMap {V W : Scheme.{u}} {g : V ⟶ X} {h : W ⟶ X} (u : V ⟶ W) (hu : u ≫ h = g) :
    cech g n ⟶ cech h n :=
  WidePullback.lift (cechBase g n) (fun k => cechπ g n k ≫ u)
    (fun k => by rw [Category.assoc, hu, cechπ_f])

@[reassoc (attr := simp)]
lemma cechMap_π {V W : Scheme.{u}} {g : V ⟶ X} {h : W ⟶ X} (u : V ⟶ W) (hu : u ≫ h = g)
    (k : Fin (n + 1)) : cechMap n u hu ≫ cechπ h n k = cechπ g n k ≫ u :=
  WidePullback.lift_π _ _ _ _ _

lemma cechMap_comp {V W Z : Scheme.{u}} {g : V ⟶ X} {h : W ⟶ X} {e : Z ⟶ X} (u : V ⟶ W)
    (hu : u ≫ h = g) (v : W ⟶ Z) (hv : v ≫ e = h) :
    cechMap n u hu ≫ cechMap n v hv = cechMap n (u ≫ v) (by rw [Category.assoc, hv, hu]) :=
  cech_hom_ext _ fun k => by simp

lemma cechMap_id {V : Scheme.{u}} {g : V ⟶ X} : cechMap n (𝟙 V) (Category.id_comp g) = 𝟙 _ :=
  cech_hom_ext _ fun k => by simp

/-- The diagram of Čech terms. -/
abbrev cechDiagram : I ⥤ Scheme.{u} where
  obj i := cech (t.app i) n
  map {i j} f := cechMap n (D.map f) (by simpa using t.naturality f)
  map_id i := by simp only [CategoryTheory.Functor.map_id]; exact cechMap_id n
  map_comp f g := by simp only [Functor.map_comp]; exact (cechMap_comp n _ _ _ _).symm

include hτ in
/-- The cone of Čech terms of the limit. -/
abbrev cechCone : Cone (cechDiagram t n) where
  pt := cech τ n
  π := { app := fun i => cechMap n (c.π.app i) (hτ i)
         naturality := fun i j f => by
           simp only [Functor.const_obj_map, Category.id_comp]
           change cechMap n (c.π.app j) (hτ j) =
             cechMap n (c.π.app i) (hτ i) ≫ cechMap n (D.map f) (by simpa using t.naturality f)
           rw [cechMap_comp]
           congr 1
           exact (c.w f).symm }

/-- The cone over `D` given by a component of a cone over the Čech diagram. -/
abbrev legCone (s : Cone (cechDiagram t n)) (k : Fin (n + 1)) : Cone D where
  pt := s.pt
  π := { app := fun i => s.π.app i ≫ cechπ (t.app i) n k
         naturality := fun i j f => by
           have hw : s.π.app i ≫ (cechDiagram t n).map f = s.π.app j := by
             simpa using s.w f
           exact (Category.id_comp _).trans ((congrArg (· ≫ cechπ (t.app j) n k) hw.symm).trans
             ((Category.assoc _ _ _).trans ((congrArg (s.π.app i ≫ ·)
               (cechMap_π n (D.map f) (by simpa using t.naturality f) k)).trans
                 (Category.assoc _ _ _).symm))) }

include hc hτ in
/-- **The Čech terms of a limit form a limit.** -/
def isLimitCechCone [Nonempty I] : IsLimit (cechCone t hτ n) where
  lift s :=
    WidePullback.lift (s.π.app (Classical.arbitrary I) ≫ cechBase (t.app _) n)
      (fun k => hc.lift (legCone t n s k))
      (fun k => by
        rw [← hτ (Classical.arbitrary I)]
        have := hc.fac (legCone t n s k) (Classical.arbitrary I)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.app _) this).trans ?_)
        exact (Category.assoc _ _ _).trans (congrArg (s.π.app _ ≫ ·) (cechπ_f (t.app _) n k)))
  fac s i := by
    refine cech_hom_ext _ fun k => ?_
    rw [Category.assoc]
    change _ ≫ cechMap n (c.π.app i) (hτ i) ≫ cechπ (t.app i) n k = _
    rw [cechMap_π, ← Category.assoc, WidePullback.lift_π]
    exact hc.fac _ i
  uniq s m hm := by
    refine cech_hom_ext _ fun k => hc.hom_ext fun i => ?_
    rw [Category.assoc, WidePullback.lift_π, hc.fac]
    change m ≫ cechπ τ n k ≫ c.π.app i = s.π.app i ≫ cechπ _ n k
    rw [← cechMap_π n (c.π.app i) (hτ i), ← Category.assoc, hm]

end limit

end StableAdams.EtaleHomotopyType
