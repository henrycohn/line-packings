module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0590

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23600 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 7, 8, 7, 4, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23601 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 8, 7, 4, 0, 5, 4, 1] 6 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (22, 0xd0990026bd0a968a684c80135e854fbf121c401a3262803c19d32004d8215294448938c08a88c8e9224408032e6e604f233a64009b042a528008c408d19add0efc04530c29c10e0be8684c80135e854b3a34264009af42a7dc19d32004d8215292448838c09288c8e5a8101f09308a386854080f8498451c344090e200d193140298ce990026c10a9516674d020458450ecc0118811973742285a0407c24c228e239c04520468c98e813b3730698808a3c907)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23602 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 8, 7, 4, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23603 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 7, 4, 0, 5, 4, 1] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23604 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 5, 4, 1] 9 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23605 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 4, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23606 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23607 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 3, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23608 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23609 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23610 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23611 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23612 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23613 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 3, 5, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23614 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 3, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23615 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23616 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23617 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 3, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23618 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23619 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 1, 0, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23620 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23621 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 3, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23622 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 3, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23623 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23624 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] 3 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (2, 0x20403308a6116000102019845308d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23625 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23626 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23627 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23628 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (9, 0x600910711935d49a01848229938bc06f80803090a8bdac474c01220e2326ba8fc03090453232780c7010061214f83588b100a408cc8ba7297c8052046645d395e84029023322e9c2ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23629 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 0, 3, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23630 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 2 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (6, 0xc0141d362565a90403088a9452f680c401002441e76ad887900a11a0e4cdb2dac80508d07266d8610000142019844b090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23631 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (7, 0x100a1220f3b6607b4805091079db314c2022846839336c30700082441e76ad8e6100a11a0e4cdb2db880508d07266d86140010468392b6f1df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23632 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (17, 0x40184a9452f69a286100a9c5233bce611804122505b5f68fc40219d383569139c4008cc8c9e95c9d1308104364f2aca4d000411a0e4adbc474023111282daf81be05104883ced98a606008e3411258cf00804622a506bd326f98403a6989c6bb8fe022846839336cb6c1008884dcb69e5f600c2232335a5e270cc203a0b934a90a5222010a7ca2768bf3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23633 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 5 14 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x40284883ced98a5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23634 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 3 2 w = true :=
  ⟨unpackHints 4 14 65 [
      (2, 0xd2c200cb611600006b610064308f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23635 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (6, 0xc0141d362565a8fc03088a9452f680c701002441e76ad88b100a119d14cdb2bd080508ce8a66d855c0000402312a3b08d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23636 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (8, 0x20142441e76cc152100a1220f3b660af4805091079db3160c022846745336c2a400082441e76ad8e8900a119d14cdb2c1880508ce8a66d857a0010467452b6f1d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23637 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (17, 0x40184a9452f69a2f6100a945233bce239804122135b5f68bc40219d383569139a4008cc8c9e95c9cd308104364f2aca3f0004119d14adbc45802311109adaf818e05104883ced98af76008e3411258ce3f004622a506bd3271d8403a6989c6bb8fc022846745336caf71008884dcb69e5f580c2232335a5e271cc203a0b934a90a5022010a7ca2768beb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23638 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 5 14 w = true :=
  ⟨unpackHints 4 14 65 [
      (2, 0x805091079db3055c40284883ced98af4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23639 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] 3 2 w = true :=
  ⟨unpackHints 4 14 65 [
      (2, 0xd2c200cb611a00006b6100643090)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0590
