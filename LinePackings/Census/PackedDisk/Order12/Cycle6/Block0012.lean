module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0012

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g480 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g481 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g482 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 5, 4, 1, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g483 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 4, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g484 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g485 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g486 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 7, 6, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (4, 0x4d5937117781802f68d441b2b140675563f5b489ecfa28ad92040768eb25937117581802f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g487 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g488 : ∃ w, groupOk (mkPar 12 6) tab12 300 [8, 6, 4, 1, 0, 3, 1] 10 1023 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x449b78097571804768dacece332081008aa099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g489 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 4, 1, 0, 3, 1] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g490 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 3, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g491 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g492 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g493 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g494 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g495 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g496 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 1, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g497 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g498 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g499 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g500 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g501 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g502 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 1, 0, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (4, 0x88d33b32ae3008af68d64e36228efa2040768ea5a2c5113371802f68d2d56eb41860091275b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g503 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g504 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x48e768b2ae3008aa099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g505 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g506 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 0, 4, 1] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (5, 0x2adb77ca0600914768d7964da22f03004a768d79e978aa481008c2099a3d12509b781804768dbc68f228ed9204075b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g507 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x7c9b740a0601154768d2b6f0920c012a8f768db3271228efa2040768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g508 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g509 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 1, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g510 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g511 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (4, 0x64dc4b28c012291f68d449f4128f1b3080f68d73276228f1a2040768d7c4f6a2a6c20048f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g512 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g513 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g514 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 0, 4, 1] 7 126 w = true :=
  ⟨unpackHints 6 15 76 [
      (4, 0x936f0409c601154768dad9c69b04022a29a0994d66e6120600956f68d7c6975113361802f5b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g515 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g516 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g517 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g518 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g519 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 0, 4, 1] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x4b2648d9c600954f68d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0012
