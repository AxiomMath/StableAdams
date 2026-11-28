module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.Kernel
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.Algebra.Homology.ModuleCat.HomologyClass
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A functorial acyclic cone of simplicial modules (through Dold–Kan)

For a chain complex `C` of `R`-modules, `coneC C` has `Q₀ = C₀`, `Q_{n+1} = C_{n+1} × C_n` and
`d(a, b) = (d a + b, -d b)` (`d(a,b) = d a + b` into degree `0`). It receives the natural injection
`coneι C : C ⟶ coneC C`, `a ↦ (a, 0)`, and is acyclic (`h(a,b) = (0,a)` is a contraction;
`coneC_homology_subsingleton`).

Through the Dold–Kan equivalence `N ⊣⊢ Γ` (`CategoryTheory.Abelian.DoldKan.equivalence`, whose functor
is `normalizedMooreComplex`), for a simplicial module `K`:

* `coneS K = Γ (coneC (N K))`, **`mooreAcyclic_coneS`**: it is Moore-acyclic;
* `coneSι K : K ⟶ coneS K`, natural in `K` (`coneSι_naturality`), and **`coneSι_injective`**:
  levelwise injective.
-/

noncomputable section

universe u w

open CategoryTheory Opposite Simplicial AlgebraicTopology Limits

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology

variable {R : Type u} [Ring R]

section chain

variable (C : ChainComplex (ModuleCat.{w} R) ℕ)

lemma d_d_apply (i j k : ℕ) (x : C.X i) : (C.d j k).hom ((C.d i j).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.d_comp_d]; rfl

/-- The terms of the cone of the identity. -/
def coneX (n : ℕ) : ModuleCat.{w} R :=
  match n with
  | 0 => C.X 0
  | n + 1 => ModuleCat.of R (C.X (n + 1) × C.X n)

/-- The differentials of the cone of the identity. -/
def coneD (n : ℕ) : coneX C (n + 1) ⟶ coneX C n :=
  match n with
  | 0 => ModuleCat.ofHom (LinearMap.coprod (C.d 1 0).hom LinearMap.id)
  | n + 1 => ModuleCat.ofHom (LinearMap.prod
      (LinearMap.coprod (C.d (n + 2) (n + 1)).hom LinearMap.id)
      (-((C.d (n + 1) n).hom.comp (LinearMap.snd R (C.X (n + 2)) (C.X (n + 1))))))

lemma coneD_zero_apply (x : C.X 1 × C.X 0) :
    (coneD C 0).hom x = (C.d 1 0).hom x.1 + x.2 := rfl

lemma coneD_succ_apply (n : ℕ) (x : C.X (n + 2) × C.X (n + 1)) :
    (coneD C (n + 1)).hom x = ((C.d (n + 2) (n + 1)).hom x.1 + x.2, -(C.d (n + 1) n).hom x.2) := rfl

lemma coneD_sq (n : ℕ) : coneD C (n + 1) ≫ coneD C n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨a, b⟩ := x
  cases n with
  | zero =>
    change (C.d 1 0).hom ((C.d 2 1).hom a + b) + -(C.d 1 0).hom b = 0
    rw [map_add, d_d_apply, zero_add, add_neg_cancel]
  | succ n =>
    change ((C.d (n + 2) (n + 1)).hom ((C.d (n + 3) (n + 2)).hom a + b) + -(C.d (n + 2) (n + 1)).hom b,
      -(C.d (n + 1) n).hom (-(C.d (n + 2) (n + 1)).hom b)) = (0, 0)
    rw [map_add, d_d_apply, zero_add, add_neg_cancel, map_neg, d_d_apply, neg_zero, neg_zero]

/-- **The cone of the identity.** -/
def coneC : ChainComplex (ModuleCat.{w} R) ℕ := ChainComplex.of (coneX C) (coneD C) (coneD_sq C)

lemma coneC_d (i : ℕ) : (coneC C).d (i + 1) i = coneD C i := ChainComplex.of_d _ _ i

/-- **The cone of the identity is acyclic.** -/
theorem coneC_homology_subsingleton (n : ℕ) : Subsingleton ((coneC C).homology n) := by
  have key : ∀ (x : (coneC C).X n) (hx : ((coneC C).d n ((ComplexShape.down ℕ).next n)).hom x = 0),
      cls (coneC C) n x hx = cls (coneC C) n 0 (map_zero _) := by
    intro x hx
    rw [cls_eq_cls_iff (coneC C) n (ChainComplex.prev ℕ n), coneC_d]
    cases n with
    | zero =>
      refine ⟨((0 : C.X 1), (x : C.X 0)), ?_⟩
      change (C.d 1 0).hom 0 + (show C.X 0 from x) = (show C.X 0 from x) - 0
      rw [map_zero, zero_add, sub_zero]
    | succ n =>
      rw [ChainComplex.next_nat_succ, coneC_d] at hx
      obtain ⟨a, b⟩ := x
      have hb : b = -(C.d (n + 1) n).hom a := by
        cases n with
        | zero =>
          change (C.d 1 0).hom a + b = 0 at hx
          exact eq_neg_of_add_eq_zero_right hx
        | succ n =>
          change ((C.d (n + 2) (n + 1)).hom a + b, -(C.d (n + 1) n).hom b) = (0, 0) at hx
          exact eq_neg_of_add_eq_zero_right (congrArg Prod.fst hx)
      refine ⟨((0 : C.X (n + 2)), a), ?_⟩
      change ((C.d (n + 2) (n + 1)).hom 0 + a, -(C.d (n + 1) n).hom a) =
        ((a, b) : C.X (n + 1) × C.X n) - 0
      rw [map_zero, zero_add, hb, sub_zero]
  refine ⟨fun c c' => ?_⟩
  obtain ⟨x, hx, rfl⟩ := cls_surjective (coneC C) n c
  obtain ⟨x', hx', rfl⟩ := cls_surjective (coneC C) n c'
  rw [key x hx, key x' hx']

/-- The components of the natural injection. -/
def coneιf (n : ℕ) : C.X n ⟶ (coneC C).X n :=
  match n with
  | 0 => 𝟙 _
  | n + 1 => ModuleCat.ofHom (LinearMap.inl R (C.X (n + 1)) (C.X n))

/-- **The natural injection into the cone.** -/
def coneι : C ⟶ coneC C :=
  ChainComplex.ofHom (coneιf C) fun i => by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change ((coneC C).d (i + 1) i).hom ((coneιf C (i + 1)).hom a) =
      (coneιf C i).hom ((C.d (i + 1) i).hom a)
    rw [coneC_d]
    cases i with
    | zero =>
      change (C.d 1 0).hom a + 0 = (C.d 1 0).hom a
      rw [add_zero]
    | succ i =>
      change ((C.d (i + 2) (i + 1)).hom a + 0, -(C.d (i + 1) i).hom 0) = ((C.d (i + 2) (i + 1)).hom a, 0)
      rw [add_zero, map_zero, neg_zero]

lemma coneιf_injective (n : ℕ) : Function.Injective (coneιf C n).hom := by
  cases n with
  | zero => exact fun _ _ h => h
  | succ n => exact LinearMap.inl_injective

variable {C} {D : ChainComplex (ModuleCat.{w} R) ℕ}

lemma comm_apply (f : C ⟶ D) (i j : ℕ) (x : C.X i) :
    (D.d i j).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, f.comm]; rfl

/-- The components of the induced map of cones. -/
def coneMapf (f : C ⟶ D) (n : ℕ) : (coneC C).X n ⟶ (coneC D).X n :=
  match n with
  | 0 => f.f 0
  | n + 1 => ModuleCat.ofHom ((f.f (n + 1)).hom.prodMap (f.f n).hom)

/-- **Functoriality of the cone.** -/
def coneMap (f : C ⟶ D) : coneC C ⟶ coneC D :=
  ChainComplex.ofHom (coneMapf f) fun i => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change ((coneC D).d (i + 1) i).hom ((coneMapf f (i + 1)).hom x) =
      (coneMapf f i).hom (((coneC C).d (i + 1) i).hom x)
    rw [coneC_d, coneC_d]
    obtain ⟨a, b⟩ := x
    cases i with
    | zero =>
      change (D.d 1 0).hom ((f.f 1).hom a) + (f.f 0).hom b = (f.f 0).hom ((C.d 1 0).hom a + b)
      rw [map_add, comm_apply]
    | succ i =>
      change ((D.d (i + 2) (i + 1)).hom ((f.f (i + 2)).hom a) + (f.f (i + 1)).hom b,
          -(D.d (i + 1) i).hom ((f.f (i + 1)).hom b)) =
        ((f.f (i + 1)).hom ((C.d (i + 2) (i + 1)).hom a + b), (f.f i).hom (-(C.d (i + 1) i).hom b))
      rw [map_add, map_neg, comm_apply, comm_apply]

lemma coneMap_id : coneMap (𝟙 C) = 𝟙 _ := by
  ext n x : 3
  cases n with
  | zero => rfl
  | succ n => rfl

lemma coneMap_comp {E : ChainComplex (ModuleCat.{w} R) ℕ} (f : C ⟶ D) (g : D ⟶ E) :
    coneMap (f ≫ g) = coneMap f ≫ coneMap g := by
  ext n x : 3
  cases n with
  | zero => rfl
  | succ n => rfl

lemma coneι_naturality (f : C ⟶ D) : coneι C ≫ coneMap f = f ≫ coneι D := by
  ext n x : 3
  cases n with
  | zero => rfl
  | succ n =>
    change ((f.f (n + 1)).hom x, (f.f n).hom 0) = ((f.f (n + 1)).hom x, 0)
    rw [map_zero]

/-- The cone as a functor. -/
def coneF : ChainComplex (ModuleCat.{w} R) ℕ ⥤ ChainComplex (ModuleCat.{w} R) ℕ where
  obj := coneC
  map := coneMap
  map_id _ := coneMap_id
  map_comp := coneMap_comp

end chain

section simplicial

open CategoryTheory.Abelian.DoldKan

/-- The Dold–Kan equivalence for simplicial `R`-modules. -/
abbrev dkE : SimplicialObject (ModuleCat.{w} R) ≌ ChainComplex (ModuleCat.{w} R) ℕ := equivalence

/-- **The cone of a simplicial module**, `Γ (cone (N K))`. -/
def coneSF : SimplicialObject (ModuleCat.{w} R) ⥤ SimplicialObject (ModuleCat.{w} R) :=
  dkE.functor ⋙ coneF ⋙ dkE.inverse

/-- The natural injection into the chain-level cone. -/
def coneιNT : 𝟭 (ChainComplex (ModuleCat.{w} R) ℕ) ⟶ coneF where
  app C := coneι C
  naturality _ _ f := (coneι_naturality f).symm

/-- **The natural injection into the cone.** -/
def coneSι : 𝟭 (SimplicialObject (ModuleCat.{w} R)) ⟶ coneSF (R := R) :=
  dkE.unitIso.hom ≫ Functor.whiskerRight (Functor.whiskerLeft dkE.functor coneιNT) dkE.inverse

lemma coneSι_naturality {K L : SimplicialObject (ModuleCat.{w} R)} (f : K ⟶ L) :
    f ≫ coneSι.app L = coneSι.app K ≫ coneSF.map f :=
  coneSι.naturality f

/-- **The cone of a simplicial module is Moore-acyclic.** -/
theorem mooreAcyclic_coneS (K : SimplicialObject (ModuleCat.{w} R)) :
    MooreAcyclic (coneSF.obj K) := by
  rw [mooreAcyclic_iff_subsingleton]
  intro n
  let e := (HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.down ℕ) n).mapIso
    (dkE.counitIso.app (coneC (dkE.functor.obj K)))
  have h := coneC_homology_subsingleton (dkE.functor.obj K) n
  exact ⟨fun a b => e.toLinearEquiv.injective (h.elim _ _)⟩

lemma mono_coneι (C : ChainComplex (ModuleCat.{w} R) ℕ) : Mono (coneι C) := by
  refine HomologicalComplex.mono_of_mono_f _ fun n => ?_
  exact (ModuleCat.mono_iff_injective _).2 (coneιf_injective C n)

lemma mono_inverse_map {A B : ChainComplex (ModuleCat.{w} R) ℕ} (f : A ⟶ B) [Mono f] :
    Mono ((dkE (R := R)).inverse.map f) := by
  constructor
  intro Z a b h
  apply (dkE (R := R)).functor.map_injective
  have h1 := congrArg (fun φ => (dkE (R := R)).functor.map φ ≫ (dkE (R := R)).counitIso.hom.app B) h
  simp only [Functor.map_comp, Category.assoc, Equivalence.fun_inv_map, Iso.inv_hom_id_app,
    Functor.id_obj, Category.comp_id] at h1
  have h2 : ((dkE (R := R)).functor.map a ≫ (dkE (R := R)).counitIso.hom.app A) ≫ f =
      ((dkE (R := R)).functor.map b ≫ (dkE (R := R)).counitIso.hom.app A) ≫ f := by
    simpa only [Category.assoc] using h1
  exact (Iso.cancel_iso_hom_right _ _ ((dkE (R := R)).counitIso.app A)).1
    (Mono.right_cancellation (f := f) _ _ h2)

/-- **The injection into the cone is levelwise injective.** -/
theorem coneSι_injective (K : SimplicialObject (ModuleCat.{w} R)) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((coneSι.app K).app m).hom := by
  have h0 := mono_coneι ((dkE (R := R)).functor.obj K)
  have h1 : Mono ((dkE (R := R)).inverse.map (coneι ((dkE (R := R)).functor.obj K))) :=
    mono_inverse_map (R := R) _
  have hι : Function.Injective
      ((((dkE (R := R)).inverse.map (coneι ((dkE (R := R)).functor.obj K))).app m).hom) := by
    have : Mono (((dkE (R := R)).inverse.map (coneι ((dkE (R := R)).functor.obj K))).app m) :=
      (NatTrans.mono_iff_mono_app _).1 h1 m
    exact (ModuleCat.mono_iff_injective _).1 this
  have hu : Function.Injective ((((dkE (R := R)).unitIso.hom.app K).app m).hom) :=
    (((dkE (R := R)).unitIso.app K).app m).toLinearEquiv.injective
  exact hι.comp hu

end simplicial

end HolimTot

end StableAdams.EtaleHomotopyType
