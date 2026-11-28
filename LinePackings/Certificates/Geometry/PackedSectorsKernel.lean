module

public import LinePackings.Certificates.Map.OrientKernel
import Init.Data.List.Perm

/-! # Finite successor-cycle checks on packed signed maps -/

@[expose] public section

namespace LinePackings.Certificates.Map

noncomputable def dartsAtList (t v : Nat) : List Nat :=
  ((List.range 24).map (fun b => 24*v+b)).filter (dartB t)

end LinePackings.Certificates.Map

namespace LinePackings.Certificates
open LinePackings.Certificates.Map

def packedLabel {N : Nat} (hN : 0 < N) (i : Nat) : Fin (2*N) :=
  ⟨i % (2*N), Nat.mod_lt _ (Nat.mul_pos (by decide) hN)⟩

namespace SectorCycles

noncomputable def visits (t a n : Nat) : List Nat :=
  List.ofFn fun i : Fin n => nxtK t i.val a

noncomputable def vertexCycle (t : Nat) : List Nat → Bool
  | [] => true
  | first :: rest =>
    let n := rest.length+1
    decide (3 ≤ n ∧ n ≤ 5) && (nxtK t n first == first) &&
      decide ((visits t first n).Perm (first :: rest))

end SectorCycles

/-- Trace one successor cycle per nonempty vertex and verify its closure,
degree, and exact list of signed darts. -/
noncomputable def sectorCyclesCheck (t : Nat) : Bool :=
  (List.range 12).all fun v => SectorCycles.vertexCycle t (dartsAtList t v)

end LinePackings.Certificates
