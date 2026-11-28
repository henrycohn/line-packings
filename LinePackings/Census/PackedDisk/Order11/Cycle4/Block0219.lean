module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0219

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8760 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 4, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8761 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 6, 4, 2, 0, 2, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackHints 4 16 72 [
      (10, 0xa19932004b43a11f4d041447d66869c70a1d8090e200cd5ce816ac8008a408cf64a90a1c3d5ed5464540802276a19932004b43a11f4ea19d32004b43611ff88090e200cb65240aa6041447d66869c70a1a030c28ca8872ca0ab9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8762 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 4, 2, 0, 2, 3, 1, 1, 0] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8763 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8764 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 2, 0, 2, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (31, 0xabd2364a07510008e7abd2364a07510008f0abd2364a07510008ef828807d64662460951abd2364a07510008d8abd2364a07510008daabd2364a07510008db121d3200cb64680a8d828807d64662460c73828807d64662460c71abd2364a07510008c2abd2364a07510008d3828807d64662460c74828807d64662460c79828807d6466246094dabd2364a07510008bdabd2364a07510008c9121d3200cb64680ab383d2365247510008ee93d2364687510008fa83d2365247510008c383d2365247510008c483d2365247510008d693d23646875100091983d2365247510008d5122145100e3324095693d2364687510008f783d2365247510008c083d2365247510008c183d2365247510008d0928807c28662460c76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8765 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 2, 3, 1, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8766 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 2, 3, 1, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8767 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 3, 1, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8768 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8769 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 1, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8770 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 1, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8771 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 1, 2, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8772 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 2, 3, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8773 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 2, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8774 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8775 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8776 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8777 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8778 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8779 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8780 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8781 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8782 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 0, 1, 2, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8783 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 0, 1, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8784 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 2, 3, 1, 1, 0] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8785 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 3, 1, 1, 0] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8786 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8787 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 1, 2, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8788 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 2, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8789 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8790 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8791 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8792 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8793 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8794 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8795 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 2, 3, 1, 1, 0] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8796 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8797 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8798 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 1, 2, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8799 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0219
