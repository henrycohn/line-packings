module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2446

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 9, 8, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 9, 8, 6, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨unpackHints 5 15 76 [
      (31, 0x33ad52004b6c112948a01154408cf8d99386090115271854bc10d1ef433ab72004b6c11294c21221271817a288c9ef733ab72004b6c11294c11221271817a288c9efa33ab72004b6c11294971221271817a288c9ef933ab72004b6c1129496a28807de4c309109527a28807de4c30910959f01156408cf8cd95866301154408cfbc59385db0115271854bc10d1ef2b41026ce84019cb930333ad52004b6c112940d01154408cf8d993860b0115271854bc10d1ef3121d6200cb8d192058f121d3200cb8d99405c233ad52004b6c112948401196408d15cdd5a06b01196408d15cdd58d9233ad52004b6c112947b01154408cf8d993860a9da8c1a6260114f937233ab72004b6c11294bead9cc1a666011519b9333ab72004b6c11294bd920407de8661151193d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 9, 8, 6, 3, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 6, 3, 0, 6, 6, 4, 1] 9 191 w = true :=
  ⟨unpackHints 5 15 76 [
      (22, 0x12216510159b8cc077c0115282057a30ce87120115282057a30ce86840115482052b30ce86b80115482052b30ce86b612216510159b8cc07311221651013a38cc070f0115282057a30ce871b0115282057a30ce871a0115282057a30ce86911221651013a38cc068012216510159b8cc077d0115282057a30ce87130115282057a30ce86851221651013a38cc074b12216510159b8cc0b0712216510159b8cc08ce12216510159b8cc0ae712216510159b8cc077e0115282057a30ce87100115282057a30ce86820115482052b30ce86b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 6, 6, 4, 1] 10 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 6, 4, 1] 9 30 w = true :=
  ⟨unpackHints 5 15 76 [
      (2, 0x33ab72004b6c1129495122b0718179288c9e68)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 6, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 6, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 6, 6, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2446
