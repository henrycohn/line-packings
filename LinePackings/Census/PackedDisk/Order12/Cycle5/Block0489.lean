module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0489

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 1, 0, 3, 1, 0] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 3, 1, 0] 8 30 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x20194b890f54a060c46)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 3, 1, 0] 7 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0xbd58024e2a79c698d4cbd58024e2a79c698d4ebd58024e2a79c698d4bbd58024e2a79c698d4dbd58024e2a79c698d4abd18024e2a79c698c18bd18024e2a79c698c19bd18024e2a79c698c17)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 1, 1, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 1, 0, 3, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 3, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 1, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 1, 1, 0, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 1, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 1, 0, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 1, 0, 1, 1, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 1, 0, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 0, 3, 1, 0] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 1, 1, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0489
