module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0004

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g160 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 5, 5, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g161 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 5, 5, 3, 1, 0] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x48e369b1f4510062099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g162 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 5, 3, 1, 0] 3 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x6de477d04022a292099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g163 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 5, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g164 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 0, 6, 5, 3, 1, 0] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xaae7671a081008ca099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g165 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 6, 5, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g166 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 5, 3, 1, 0] 5 23 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xaacceb4c698b0802099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g167 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 6, 5, 3, 1, 0] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (7, 0x79d54bc8ad8204020b86c2f240aae3008a209979d54bc8ad820402099596176c8efa2040f68d8dcefa298400912f5b42ae4dbc13571802768d795126dc6bac0c0768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g168 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 6, 5, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g169 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 7, 6, 5, 3, 1, 0] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x789126dcabac0c0768d2a24dbc17571802768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g170 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 6, 5, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g171 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 5, 3, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g172 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 3, 1, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g173 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g174 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g175 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g176 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 1, 0, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g177 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 2, 1, 0, 0, 0, 1] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x95da8808abab8c0209965a6ea98ab82040a099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g178 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 2, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g179 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 2, 1, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0xb4dd5598ad82040a0b883512b89f451006a099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g180 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 1, 0, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g181 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g182 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g183 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g184 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g185 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g186 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g187 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 1, 0, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g188 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g189 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g190 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g191 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g192 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 0, 1] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g193 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g194 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g195 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g196 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 3, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g197 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 1, 0, 3, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g198 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 3, 1, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g199 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 3, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0004
