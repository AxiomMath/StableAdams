module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Product
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration.RelativeProduct

variable {ι : Type} {B : SSet.{u}} {A C : ι → SSet.{u}}
  (p : ∀ i, A i ⟶ C i) (a : ∀ i, B ⟶ C i)

def obj : SSet.{u} where
  obj K := {z : B.obj K × (∀ i, (A i).obj K) // ∀ i, (p i).app K (z.2 i) = (a i).app K z.1}
  map {K L} θ := ↾fun z ↦ ⟨(B.map θ z.val.1, fun i ↦ (A i).map θ (z.val.2 i)), fun i ↦ by
    have hp := ConcreteCategory.congr_hom ((p i).naturality θ) (z.val.2 i)
    have ha := ConcreteCategory.congr_hom ((a i).naturality θ) z.val.1
    exact hp.trans ((congrArg ((C i).map θ) (z.property i)).trans ha.symm)⟩
  map_id K := by ext z <;> simp
  map_comp f g := by ext z <;> simp

def base : obj p a ⟶ B where
  app _ := ↾fun z ↦ z.val.1
  naturality _ _ _ := rfl

def coord (i : ι) : obj p a ⟶ A i where
  app _ := ↾fun z ↦ z.val.2 i
  naturality _ _ _ := rfl

def tuple : obj p a ⟶ SSetPi A := slift (coord p a)

@[reassoc]
theorem coord_base (i : ι) : coord p a i ≫ p i = base p a ≫ a i := by
  ext K z
  exact z.property i

def lift {X : SSet.{u}} (b : X ⟶ B) (f : ∀ i, X ⟶ A i)
    (h : ∀ i, f i ≫ p i = b ≫ a i) : X ⟶ obj p a where
  app K := ↾fun x ↦ ⟨(b.app K x, fun i ↦ (f i).app K x),
    fun i ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (h i) K) x⟩
  naturality K L θ := by
    ext x
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · exact ConcreteCategory.congr_hom (b.naturality θ) x
    · exact ConcreteCategory.congr_hom ((f i).naturality θ) x

@[reassoc (attr := simp)]
theorem lift_base {X : SSet.{u}} (b : X ⟶ B) (f : ∀ i, X ⟶ A i)
    (h : ∀ i, f i ≫ p i = b ≫ a i) : lift p a b f h ≫ base p a = b := rfl

@[reassoc (attr := simp)]
theorem lift_coord {X : SSet.{u}} (b : X ⟶ B) (f : ∀ i, X ⟶ A i)
    (h : ∀ i, f i ≫ p i = b ≫ a i) (i : ι) :
    lift p a b f h ≫ coord p a i = f i := rfl

theorem hom_ext {X : SSet.{u}} {f g : X ⟶ obj p a}
    (hb : f ≫ base p a = g ≫ base p a)
    (hc : ∀ i, f ≫ coord p a i = g ≫ coord p a i) : f = g := by
  ext K x
  exact Subtype.ext (Prod.ext
    (congrArg (fun h : X ⟶ B ↦ h.app K x) hb)
    (funext fun i ↦ congrArg (fun h : X ⟶ A i ↦ h.app K x) (hc i)))

theorem pullback_square :
    IsPullback (tuple p a) (base p a) (spiMap p) (slift a) := by
  have w : tuple p a ≫ spiMap p = base p a ≫ slift a :=
    shom_ext fun i ↦ by simpa [tuple] using coord_base p a i
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ lift p a s.snd (fun i ↦ s.fst ≫ sπ i) (fun i ↦ ?_)) ?_ ?_ ?_)
  · have h := congrArg (· ≫ sπ i) s.condition
    simpa only [Category.assoc, spiMap_π, slift_π] using h
  · intro s
    exact shom_ext fun i ↦ by simp [tuple]
  · intro s
    simp
  · intro s m h₁ h₂
    apply hom_ext p a
    · simpa using h₂
    · intro i
      have h := congrArg (· ≫ sπ i) h₁
      simpa [tuple] using h

theorem base_kan (hp : ∀ i, SSet.modelCategoryQuillen.J.rlp (p i)) :
    SSet.modelCategoryQuillen.J.rlp (base p a) :=
  SSet.modelCategoryQuillen.J.rlp.of_isPullback (pullback_square p a)
    (rlp_spiMap _ p hp)

def product_isLimit :
    IsLimit (Fan.mk (SSetPi A) (fun i ↦ sπ i)) :=
  Fan.IsLimit.mk _ (fun s ↦ slift fun i ↦ s.proj i) (fun _ _ ↦ rfl)
    (fun _ _ hm ↦ shom_ext fun i ↦ (hm i).trans rfl)

end StableAdams.SectionedSmashFibration.RelativeProduct
