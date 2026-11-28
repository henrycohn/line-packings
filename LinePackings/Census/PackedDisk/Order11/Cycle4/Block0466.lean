module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0466

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18640 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 6, 4, 0, 5, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18641 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 8, 6, 4, 0, 5, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (30, 0x1220e3028a232722ec1220e3028a2327234a33aa40094d44254840121c40195464640a97332840094e44251f5e33a881020c22a4234a332840094e44251f6533a881020c22a422ec33a84009504365206433aa40094d442527691220e3028a232734a68cd246500b7185679a651e20110754a0269b122040198b74e81abc33aa40094d4425393f33a881020c22a434a60114e30ab043662769121c40195464640b260114e30a8d442620640114c30a9043a61f650114c30a9043a61f5e121c40195464a00a32121c40195464a00a25332840094e44251f5f121c4019935c68168d01148119d265230a3201148119d165270a9701148119d265230a2501148119d165270b2601148119d064a90a2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18642 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 8, 6, 4, 0, 5, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18643 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 6, 4, 0, 5, 6, 3, 1, 0, 1] 8 127 w = true :=
  ⟨unpackHints 4 16 72 [
      (33, 0x1220a2024e3328095c1220a2024e332809671220c2028b33a4179d651e20110754a026b31220a2024e33280d901220a2024e33280d121220c202ae32e625fa1220c202ae32e617071220a2024e33280da70115040a8c33a70e760115040a8c33a70e340114f40aac342712e41220a2024e332809931220a2024e332809b71220a2024e332809a51220a2024e332809aa0114f40aac342712ff0114f40aac342712fd1220a2024e3328097d1220a2024e332809820114f40aac342713310114f40aac342713120115040a8c33a70d491220a2024e33280f3a0115040a8c33a70fa21220a2024e33280ec00114f40aac3427132da41e454809618508bc0114f40aac342712e11220a2024e332809941220a2024e332809b80114f40aac342712f40114f40aac342712f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18644 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 5, 6, 3, 1, 0, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18645 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 3, 1, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18646 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 3, 1, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18647 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 5, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18648 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 5, 6, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18649 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 1, 5, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18650 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 5, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18651 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 5, 6, 3, 1, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18652 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 5, 6, 3, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18653 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 1, 5, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18654 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 1, 5, 6, 3, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18655 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 1, 5, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18656 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 1, 5, 6, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18657 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 5, 6, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18658 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 5, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18659 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 1, 5, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18660 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 1, 5, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18661 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 1, 5, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18662 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 1, 5, 6, 3, 1, 0, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18663 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 6, 3, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18664 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18665 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18666 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (18, 0x68a2e3026a226b48346194400a5043eb399e71a081024c22a8213469a081024e22a824ff1ca2fa312032ca09b804c468548d7a15132c331020120f54a82f1a53d1095445698057eb71a081024c22a8256670a2c3026a226b1ff7a89ec3022a22671f4c044466509372150b911388033111a2a415a8044466509372150b8904c467508d8215120370a2c3026a226b1fafa89ec3022a22671f3104c467508d82151202)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18667 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18668 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 6, 6, 3, 1, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18669 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 6, 6, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18670 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 0, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (14, 0x68a903026a239350ec6194400a90449f39d281a481028c229e237369a481028e22a2253804d8ea44833a9018fa04c468548d7a1512fc80a8e3026a23133d0798a8e3022a231339511388033111a2a415b6044466509372150a7e04c467508d82150f9d80a8e3026a23133a8a98a8e3022a231334be04c467508d82150f9b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18671 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 4, 3, 0, 0, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (15, 0x14080339499b286397340801218f92a92b4c81a481028c229e356c1388033111a2a415a9044466509372150b7904c467508d8215121e54404650537191652354404650537191651c044466509372150b8214c803310fa2a00f76044466509372150b7a04c467508d8215121f15480339498b245a7b54404650537191651d04c467508d8215121b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18672 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 3, 0, 0, 6, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨unpackHints 4 16 72 [
      (7, 0x544046505371916516331020120f54aa26aa6194400a9243e3413e81a481028c229e232069a481028e22a2252c04d8ea44833a90191804c468548d7a151330)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18673 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 3, 0, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18674 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 6, 6, 3, 1, 0, 1] 4 10 w = true :=
  ⟨unpackHints 4 16 72 [
      (4, 0x982b0309aa43ca4acf80a8e3026a23133b1c98a8e3022a2313379604c467508d82150e73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18675 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18676 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 6, 6, 3, 1, 0, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18677 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 6, 3, 1, 0, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18678 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18679 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 6, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0466
