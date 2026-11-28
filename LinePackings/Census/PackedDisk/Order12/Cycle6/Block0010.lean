module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0010

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g400 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g401 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g402 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g403 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 0, 7, 5, 2, 0, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g404 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 7, 5, 2, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g405 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 8, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g406 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 8, 7, 5, 2, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g407 : ∃ w, groupOk (mkPar 12 6) tab12 300 [8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g408 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 9, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g409 : ∃ w, groupOk (mkPar 12 6) tab12 300 [9, 9, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xb3aab818ad92040a099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g410 : ∃ w, groupOk (mkPar 12 6) tab12 300 [9, 7, 5, 2, 0, 1] 11 1534 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g411 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 5, 2, 0, 1] 10 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g412 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 2, 0, 1] 8 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g413 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g414 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g415 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 1, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g416 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 1, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g417 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g418 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 1, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g419 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 1, 2, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g420 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g421 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g422 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 1, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (5, 0x79e9792a081008c2099a3d126897781804768dbc68f3a8ad9204075b42adb7849c600914768d7964dba2b03004a768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g423 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g424 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g425 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x7a24d1520601156768d2c9b743cc012a91768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g426 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g427 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x4b26e25a0600954f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g428 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 0, 3, 1] 5 14 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xb3264544c01228ff68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g429 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g430 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 3, 1, 0, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g431 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g432 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 3, 1, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x79e34ba8699b080f5b4b452c9917571802f68d48eb3732f03008af68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g433 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 3, 1, 0, 0, 3, 1] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x8ccf67a8ada2040768e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g434 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 3, 1, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g435 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 3, 1, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g436 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 3, 1, 0, 0, 3, 1] 7 126 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x7a24db897581804768d2c9b7822ae3004a768daaece34d0201191a099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g437 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g438 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 3, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g439 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0010
