module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.Morphisms.Etale.Rigidity
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid separated etale covers
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

section Components

variable {T : Scheme.{u}} [IsLocallyNoetherian T]

/-- The open subscheme on the connected component of a point of a locally Noetherian scheme. -/
def compOpens (z : T) : T.Opens :=
  ⟨connectedComponent z, (locally_noetherian_components_open.2 T z).1⟩

instance compOpens_connectedSpace (z : T) : ConnectedSpace (compOpens z) :=
  (locally_noetherian_components_open.2 T z).2

lemma range_subset_compOpens {W : Scheme.{u}} [PreconnectedSpace W] (g : W ⟶ T) (w : W) :
    Set.range g ⊆ Set.range (compOpens (g w)).ι := by
  rw [Scheme.Opens.range_ι]
  exact (isPreconnected_range g.continuous).subset_connectedComponent ⟨w, rfl⟩

/-- The unique factorization of a map from a preconnected scheme through the component of
the image of a point. -/
noncomputable def compLift {W : Scheme.{u}} [PreconnectedSpace W] (g : W ⟶ T) (w : W) :
    W ⟶ compOpens (g w) :=
  IsOpenImmersion.lift _ g (range_subset_compOpens g w)

@[reassoc (attr := simp)]
lemma compLift_fac {W : Scheme.{u}} [PreconnectedSpace W] (g : W ⟶ T) (w : W) :
    compLift g w ≫ (compOpens (g w)).ι = g :=
  IsOpenImmersion.lift_fac _ _ _

end Components

variable (Ω : Type u) [Field Ω]

/-- A pointed separated etale neighborhood of a geometric point `x : Spec Ω ⟶ X`. -/
structure SepEtaleNbhd {X : Scheme.{u}} (x : Spec (.of Ω) ⟶ X) where
  /-- The neighborhood. -/
  U : Scheme.{u}
  /-- Its structure map. -/
  p : U ⟶ X
  etale : Etale p
  separated : IsSeparated p
  connected : ConnectedSpace U
  /-- The chosen geometric lift. -/
  u : Spec (.of Ω) ⟶ U
  fac : u ≫ p = x

attribute [instance] SepEtaleNbhd.etale SepEtaleNbhd.separated SepEtaleNbhd.connected
attribute [reassoc (attr := simp)] SepEtaleNbhd.fac

/-- A rigid separated cover: one pointed separated etale neighborhood for every geometric point.
Its total space is `∐ x, (A.nbhd x).U`. -/
structure RigidCover (X : Scheme.{u}) where
  /-- The neighborhood of each geometric point. -/
  nbhd : ∀ x : Spec (.of Ω) ⟶ X, SepEtaleNbhd Ω x

namespace RigidCover

variable {Ω} {X Y : Scheme.{u}}

/-- The total space of a rigid cover. -/
noncomputable abbrev total (A : RigidCover Ω X) : Scheme.{u} := ∐ fun x => (A.nbhd x).U

/-- A map of rigid covers over a fixed `f : X ⟶ Y`. -/
structure HomOver (f : X ⟶ Y) (A : RigidCover Ω X) (B : RigidCover Ω Y) where
  /-- The componentwise maps. -/
  a : ∀ x, (A.nbhd x).U ⟶ (B.nbhd (x ≫ f)).U
  w : ∀ x, a x ≫ (B.nbhd (x ≫ f)).p = (A.nbhd x).p ≫ f
  pt : ∀ x, (A.nbhd x).u ≫ a x = (B.nbhd (x ≫ f)).u

/-- Morphisms in `RC(X)`: componentwise pointed maps over the identity. -/
@[ext]
structure Hom (A B : RigidCover Ω X) where
  /-- The componentwise maps. -/
  a : ∀ x, (A.nbhd x).U ⟶ (B.nbhd x).U
  w : ∀ x, a x ≫ (B.nbhd x).p = (A.nbhd x).p
  pt : ∀ x, (A.nbhd x).u ≫ a x = (B.nbhd x).u

attribute [reassoc (attr := simp)] Hom.w Hom.pt

instance : Category (RigidCover Ω X) where
  Hom := Hom
  id A := ⟨fun _ => 𝟙 _, fun _ => by simp, fun _ => by simp⟩
  comp f g := ⟨fun x => f.a x ≫ g.a x, fun x => by simp, fun x => by simp⟩

@[ext]
lemma hom_ext {A B : RigidCover Ω X} {f g : A ⟶ B} (h : ∀ x, f.a x = g.a x) : f = g :=
  Hom.ext (funext h)

@[simp] lemma id_a (A : RigidCover Ω X) (x) : (𝟙 A : A ⟶ A).a x = 𝟙 _ := rfl
@[simp] lemma comp_a {A B C : RigidCover Ω X} (f : A ⟶ B) (g : B ⟶ C) (x) :
    (f ≫ g).a x = f.a x ≫ g.a x := rfl

/-- Every rigid family is jointly surjective, provided `Ω` receives every residue field. -/
theorem jointly_surjective (hΩ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))
    (A : RigidCover Ω X) (z : X) : ∃ x y, (A.nbhd x).p y = z := by
  obtain ⟨φ⟩ := hΩ z
  let x := Spec.map φ ≫ X.fromSpecResidueField z
  refine ⟨x, (A.nbhd x).u default, ?_⟩
  rw [← Scheme.Hom.comp_apply, SepEtaleNbhd.fac]
  simp [x, Scheme.fromSpecResidueField_apply]

/-- `RC(X)` is thin. -/
instance (A B : RigidCover Ω X) : Subsingleton (A ⟶ B) := by
  constructor
  intro f g
  ext x
  exact separated_etale_pointed_rigidity (B.nbhd x).p _ _ (by simp) (Spec (.of Ω))
    (A.nbhd x).u (by simp)

section components

variable [IsLocallyNoetherian X]

lemma isLocallyNoetherian_of_etale {T : Scheme.{u}} (q : T ⟶ X) [Etale q] :
    IsLocallyNoetherian T :=
  LocallyOfFiniteType.isLocallyNoetherian q

/-- The pointed component neighborhood of a mark on a separated etale `q : T ⟶ X`. -/
noncomputable def compNbhd {T : Scheme.{u}} (q : T ⟶ X) [Etale q] [IsSeparated q]
    (t : Spec (.of Ω) ⟶ T) (x : Spec (.of Ω) ⟶ X) (hx : t ≫ q = x) : SepEtaleNbhd Ω x where
  U := @compOpens T (isLocallyNoetherian_of_etale q) (t default)
  p := (@compOpens T (isLocallyNoetherian_of_etale q) (t default)).ι ≫ q
  etale := inferInstance
  separated := inferInstance
  connected := @compOpens_connectedSpace T (isLocallyNoetherian_of_etale q) _
  u := @compLift T (isLocallyNoetherian_of_etale q) _ _ t default
  fac := by rw [@compLift_fac_assoc T (isLocallyNoetherian_of_etale q), hx]

/-- The inclusion of a component neighborhood. -/
noncomputable def compNbhdι {T : Scheme.{u}} (q : T ⟶ X) [Etale q] [IsSeparated q]
    (t : Spec (.of Ω) ⟶ T) (x : Spec (.of Ω) ⟶ X) (hx : t ≫ q = x) :
    (compNbhd q t x hx).U ⟶ T :=
  (@compOpens T (isLocallyNoetherian_of_etale q) (t default)).ι

instance {T : Scheme.{u}} (q : T ⟶ X) [Etale q] [IsSeparated q]
    (t : Spec (.of Ω) ⟶ T) (x : Spec (.of Ω) ⟶ X) (hx : t ≫ q = x) :
    IsOpenImmersion (compNbhdι q t x hx) :=
  Scheme.Opens.instIsOpenImmersionι _

@[reassoc (attr := simp)]
lemma compNbhdι_p {T : Scheme.{u}} (q : T ⟶ X) [Etale q] [IsSeparated q]
    (t : Spec (.of Ω) ⟶ T) (x : Spec (.of Ω) ⟶ X) (hx : t ≫ q = x) :
    compNbhdι q t x hx ≫ q = (compNbhd q t x hx).p := rfl

@[reassoc (attr := simp)]
lemma u_compNbhdι {T : Scheme.{u}} (q : T ⟶ X) [Etale q] [IsSeparated q]
    (t : Spec (.of Ω) ⟶ T) (x : Spec (.of Ω) ⟶ X) (hx : t ≫ q = x) :
    (compNbhd q t x hx).u ≫ compNbhdι q t x hx = t :=
  @compLift_fac T (isLocallyNoetherian_of_etale q) _ _ t default

/-- Maps from a preconnected pointed scheme into a component neighborhood. -/
noncomputable def compNbhdLift {T : Scheme.{u}} (q : T ⟶ X) [Etale q] [IsSeparated q]
    (t : Spec (.of Ω) ⟶ T) (x : Spec (.of Ω) ⟶ X) (hx : t ≫ q = x) {W : Scheme.{u}}
    [PreconnectedSpace W] (g : W ⟶ T) (s : Spec (.of Ω) ⟶ W) (hs : s ≫ g = t) :
    W ⟶ (compNbhd q t x hx).U :=
  IsOpenImmersion.lift (compNbhdι q t x hx) g (by
    have := @range_subset_compOpens T (isLocallyNoetherian_of_etale q) _ _ g (s default)
    rwa [← Scheme.Hom.comp_apply, hs] at this)

@[reassoc (attr := simp)]
lemma compNbhdLift_fac {T : Scheme.{u}} (q : T ⟶ X) [Etale q] [IsSeparated q]
    (t : Spec (.of Ω) ⟶ T) (x : Spec (.of Ω) ⟶ X) (hx : t ≫ q = x) {W : Scheme.{u}}
    [PreconnectedSpace W] (g : W ⟶ T) (s : Spec (.of Ω) ⟶ W) (hs : s ≫ g = t) :
    compNbhdLift q t x hx g s hs ≫ compNbhdι q t x hx = g :=
  IsOpenImmersion.lift_fac _ _ _

@[simp]
lemma pt_compNbhdLift {T : Scheme.{u}} (q : T ⟶ X) [Etale q] [IsSeparated q]
    (t : Spec (.of Ω) ⟶ T) (x : Spec (.of Ω) ⟶ X) (hx : t ≫ q = x) {W : Scheme.{u}}
    [PreconnectedSpace W] (g : W ⟶ T) (s : Spec (.of Ω) ⟶ W) (hs : s ≫ g = t) :
    s ≫ compNbhdLift q t x hx g s hs = (compNbhd q t x hx).u := by
  rw [← cancel_mono (compNbhdι q t x hx), Category.assoc, compNbhdLift_fac, hs, u_compNbhdι]

/-- The canonical rigid cover by connected components. -/
noncomputable abbrev canonical : RigidCover Ω X :=
  ⟨fun x => compNbhd (𝟙 X) x x (Category.comp_id x)⟩

instance : Nonempty (RigidCover Ω X) := ⟨canonical⟩

/-- The common refinement of two rigid covers. -/
noncomputable abbrev inter (A B : RigidCover Ω X) : RigidCover Ω X :=
  ⟨fun x => compNbhd (pullback.fst (A.nbhd x).p (B.nbhd x).p ≫ (A.nbhd x).p)
    (pullback.lift (A.nbhd x).u (B.nbhd x).u (by simp)) x
    (by rw [pullback.lift_fst_assoc, SepEtaleNbhd.fac])⟩

/-- The projection of the refinement to the first factor. -/
noncomputable abbrev interFst (A B : RigidCover Ω X) : inter A B ⟶ A :=
  ⟨fun x => compNbhdι _ _ _ (by rw [pullback.lift_fst_assoc, SepEtaleNbhd.fac]) ≫ pullback.fst _ _,
    fun x => by rw [Category.assoc, compNbhdι_p],
    fun x => by rw [u_compNbhdι_assoc, pullback.lift_fst]⟩

/-- The projection of the refinement to the second factor. -/
noncomputable abbrev interSnd (A B : RigidCover Ω X) : inter A B ⟶ B :=
  ⟨fun x => compNbhdι _ _ _ (by rw [pullback.lift_fst_assoc, SepEtaleNbhd.fac]) ≫ pullback.snd _ _,
    fun x => by rw [Category.assoc, ← pullback.condition, compNbhdι_p],
    fun x => by rw [u_compNbhdι_assoc, pullback.lift_snd]⟩

instance : IsCofiltered (RigidCover Ω X) where
  cone_objs A B := ⟨inter A B, interFst A B, interSnd A B, trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := inferInstance

end components

end RigidCover

end StableAdams.AlgebraicPermutativeCategories
