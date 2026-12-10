import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

open SimpleGraph
open scoped symmDiff

variable {V : Type*} [DecidableEq V]

/-- Selected endpoints have a shortest original-host path with no other selected vertex. -/
def MVMaxConn.Visible (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    ∃ p : H.Walk u v, p.length = H.dist u v ∧
      ∀ z ∈ p.support, z ∈ S → z = u ∨ z = v

/-- A single addition/removal or replacement along an actual host edge. -/
def MVMaxConn.MixedMove (H : SimpleGraph V) (S T : Finset V) : Prop :=
  S ≠ T ∧ ((S ∆ T).card = 1 ∨
    ∃ x y, S \ T = {x} ∧ T \ S = {y} ∧ H.Adj x y)

/-- All feasible subsets, including the empty set and all cardinalities. -/
abbrev MVMaxConn.Configuration (H : SimpleGraph V) := {S : Finset V // MVMaxConn.Visible H S}

private theorem MVMaxConn.mixedMove_symm {H : SimpleGraph V} {S T : Finset V}
    (h : MVMaxConn.MixedMove H S T) : MVMaxConn.MixedMove H T S := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with h | ⟨x, y, hxy, hyx, hxyH⟩
  · exact Or.inl (by simpa [symmDiff_comm] using h)
  · exact Or.inr ⟨y, x, hyx, hxy, hxyH.symm⟩

/-- The full mixed reconfiguration graph of the original host. -/
def MVMaxConn.reconfiguration (H : SimpleGraph V) : SimpleGraph (MVMaxConn.Configuration H) where
  Adj S T := MVMaxConn.MixedMove H S.val T.val
  symm := ⟨fun _ _ h => MVMaxConn.mixedMove_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance MVMaxConn.configurationDecidableEq (H : SimpleGraph V) :
    DecidableEq (MVMaxConn.Configuration H) := Classical.decEq _

noncomputable instance MVMaxConn.configurationFintype [Fintype V] (H : SimpleGraph V) :
    Fintype (MVMaxConn.Configuration H) := by
  classical
  unfold MVMaxConn.Configuration
  infer_instance

noncomputable instance MVMaxConn.reconfigurationDecidableAdj (H : SimpleGraph V) :
    DecidableRel (MVMaxConn.reconfiguration H).Adj := Classical.decRel _

/-- A separator leaves at most one vertex or disconnects the remaining induced graph. -/
def MVMaxConn.Separates {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (C : Finset W) : Prop :=
  (Finset.univ \ C).card ≤ 1 ∨ ¬ (G.induce {v | v ∉ C}).Preconnected

/-- Standard finite vertex connectivity, with the value q-1 on a complete graph of order q. -/
noncomputable def MVMaxConn.vertexConnectivity {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) : ℕ :=
  sInf {k | ∃ C : Finset W, C.card = k ∧ MVMaxConn.Separates G C}

def wishpool_target_prop : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (H : SimpleGraph V),
    H.Connected → MVMaxConn.vertexConnectivity (MVMaxConn.reconfiguration H) = (MVMaxConn.reconfiguration H).minDegree
