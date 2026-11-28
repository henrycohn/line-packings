module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0864

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34560 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 0, 3, 5, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34561 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34562 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 3, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34563 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34564 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34565 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34566 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34567 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34568 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34569 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 0, 3, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34570 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 3, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34571 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 0, 0, 3, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x40a4c3009472a10a1440a4c3009472a10a15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34572 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 0, 0, 3, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x120a408d57b250a140120a408d57b250a15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34573 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34574 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34575 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34576 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34577 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34578 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34579 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34580 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34581 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34582 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34583 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 0, 3, 5, 5, 2, 1] 4 9 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x409cc3009482a50cec409cc3009482a50ceb409cc3009482a50ced)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34584 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34585 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34586 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34587 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34588 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34589 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34590 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34591 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (7, 0x105592906741b0f7f0081382086629e009c0128233a714adb0f9c012a24426f3b562a3b0128233a714adb2a9000220229e919da914a202a24426f3b560f32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34592 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] 5 29 w = true :=
  ⟨unpackHints 4 16 72 [
      (15, 0x2014e30912ac1a0f7c201503090ca49e43bbab26022a2919de4d090090c30090929f009ea326022a2919de4c0da326022a2919de4c0e0326022a2919de04d2012823426e4adb12fba484c200c883961a6595010408c463971b760105462906849f1599201503090ca49e159864dc34d604019625350004c200c88396912a202a24426f3b560e54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34593 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34594 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (24, 0x121c4019955ce215b1011c811a149adb1551011c811a149adb15ad012823322f4ae70a800128233a714adb0f9e74c1581844521a2e24a441371844521a279a74c1581844521a2e25a441371844521a27a000a603322b2a5e00419c41571844521a27a5a441371844521a279ea441371844521a279f0441371844521a028174c1581844521a2e33a441371844521a27cd20246122147b5612630001171844521a914740a4022a8d3be30cef40a4022a8d3be30f70202a24426f3b560edf202a24426f3b560f5e20206121d26d560b9f002461220a7b4a0166)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34595 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34596 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] 4 10 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x105592906741b0fa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34597 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (44, 0x409c6011536c2b0a73409c6011536c2b0a5320146121d06d660a7520206121536ba80a1540a06011556c9f0ae040a06011556c9f0a6920206121d26d560af020146122127d5a1a81848d44080e6114370e7b4f0ac94349011fa7121c4019935c6a0a6000906011506c9f004634188100949a9e2f0d33988100948aa4282d33988100948aa4282e121c4019955ce20b498384dac900228e26cd12284019935c5e0a6112a04019d26d52608133904009526d238411121c4019955ce20f1a12904019d06d665955650ca20050921f317a650ca20050921f31791020444aae5b4f15241390c30092a2a30bda650ca20050921f317b61a82011534c5e2afc121ca200d49b220f7861a82011534c5e2afa61a82011534c5e2af88384dac900228e26cc81aa01224b2b5f3a0f4404f95140230e82ca80a4033aad2ad23f0a1214e30092a32358f51390c30092a2a3117b8384dac900228e26cb8384dac900228e26ca01982011534c5e02c3040d24080e6114034c2014c30910aba60a8720148119927d230a87121ca200d48b240ce9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34598 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackHints 4 16 72 [
      (16, 0x40a0022a4d3be90f8540a0022a4d3be90f6b40a0022a4d3be90ee6121c4019935c6a0ced12244019915bea0a1540a4022a8d3be3124840aa022a4d3be30f7b40a4022a8d3be30fb440a4022a8d3be3122840a4022a8d3be310f720242442af3b560f0720242442af3b560f95011423328f4c670b227b4f0ac94349011f98121c4019935c6a0a7d1390c30092a2a30bd9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34599 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (50, 0x40a06011536beb0f5a40a06011536beb0edc20146122127b6a0f75121ca200d48b240ce740a46011556be310c340a46011556be30efc20246122147b56112840946011947c671d7840946011947c6743e6740cb9d180224720e901148119947c670b6800906011526be300c133988100948aa427dc33988100948aa427dd12204019d56ae61afb01288119927c570aee01188119d48cd711331290401a127b6a71c5650ca20050921f30841390c30092a2a30bc31290c200d0aba65a74121ca200d49b220f2650a86011927c5360a150a86011927c53606d8384dac900228e26dd50a86011927c5340f71214e30092a32358f21390c30092a2a31137030ca20050921f030700946011927c5304462014c30910aba60a7ca45834cdc40196351020188119d48cd72bc10090c30090929f003ca45834cdc401963502121ca200d49b220ea8a45834cdc40196350da45834cdc401963501009924114ea44e153f9c5834d5c4019635b501988100928a9e026c0384d9c100228e0247045834cdc401960349045834cdc401960348030ca20050921f0306a4a20229e919da294620190408d2a3970f4e2014e30912ac1a0fa12014e30912ac1a2a94000ca2004e821b9149)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0864
