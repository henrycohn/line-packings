module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0005

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g200 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g201 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g202 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 3, 1, 0, 0, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g203 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g204 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g205 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g206 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 4, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g207 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g208 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g209 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g210 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 5, 4, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g211 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g212 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 5, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g213 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 4, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g214 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g215 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g216 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 6, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xb4dd5598ad82040a099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g217 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 6, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g218 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 4, 1, 0, 0, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g219 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g220 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g221 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g222 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 1, 0, 0, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g223 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 0, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g224 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g225 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g226 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g227 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 0, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g228 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 0, 1, 0, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g229 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g230 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 3, 1, 0, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g231 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 0, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g232 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 3, 1, 0, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g233 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 3, 1, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g234 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 3, 1, 0, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g235 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 3, 1, 0, 0, 1, 0, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g236 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 1, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g237 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g238 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g239 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0005
