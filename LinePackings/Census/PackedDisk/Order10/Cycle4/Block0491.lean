module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0491

private def images : List Nat := [
  0x502010a719925400440a4c3380430a6e5220d2018a8c84879ccc1026e51110120c09b94464448301b0511d3010c28b9486cc483020e51193010c26394884c40820ce22a4d338029b208228ce1017061112010c28b14874d52011028b0ce12080929c66460f120809accc828482024e3314f01102930d0011025418674848201ea81992418406c9c454502301b0511d333991102692288071a6c1220b838482026b33142201f241991508808b10674c8c74c408acc8301029b88a8352f8cc043b5424c592010ef508c06126e12a297c84820170331c2821b20114733512009f15104d84c065a5c413d4801232619c964c043c5429a591010ef50813225cc38d700484a719a544013534c279510881447c84869e70120805b8cc028c2740a893152120806c0ce011cc1197382189944043bd420104a8199243d89944041adc6701844cc4a89d8974c041ae06038d050992415d3340806a04a540482026d3394c011029b8d07a80440a6c3422f548043b5027c0482026b3315012080938cc7a80440a4c340d0448026bd44544482026d33a6050a2d320af04c4a719a544053744065a5845300440a4e3422974c8c1acc05464d009e541804339426411214148011f261848740065cd8453c48202703320871a4c1008b53e13010ed40a0f548483b08093d50010ed40a4a011028b0ce928482020e33150120809b8cc648ce2020812a0a01102930ce82d933386920040719102326b7300481a6a12040511103324f0280440a0c33a6b644ce1a4800104a7199244040511e83325110144820cc93d44101f261910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19640 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (42, 0x126110749de220480844d12113307811d126058498151260604988612605c749b718267c549c01a265439c76182670549bf12badc39c6b12bae039c6c1763885498b15272c549c915272849864111ba039c7d11278439c7c0c251022eb50bc6fc2180008600422eb6066b0410b6c022bdc06f13)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19641 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (37, 0x5488d1522a06887d3d75dc5488c15229c06ece33a59c4aee633a5a0ea9731521ece6ea7365b38d0966152288548a01522845488515220c5488433a5a8cd36731bb382f1982ebadcb58160bc65c98be4262f7898bd4152238acaf428278c98bd125ba9c2f19a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19642 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19643 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (36, 0x473099101964730391cc14182228fcbd83f2fc5088da3f2e50fcba13f2ec12531847304d292da3f2e48fcb9f494c55088e0494c951cc25440644608a518221cfcbd63f2f80fcbdf3f2f78fcb933f2e90fcba03f2eb1088d340223cfcbdd3f2f5cfcbee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19644 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (36, 0xe72ac749db58699439ca96c901da9a9a0e72a86099b695b2d61a4a665a81918406305495694d5378b039cad51b39039cac5378ad35bce4d6f3580999182744609c95e5ba9714a65b5ad1254a45869915a39055a5314de390e72bd46ce34f5b9935bac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19645 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (29, 0x11cc1f472ff860889494c851cc1d7630c0608a4182218608a076308171322494c71d00241821fd1cc2d4730ad8c15718220d1cc29473001ce20615222dc14501521fc98be6262f81bcb6b281ba898bd2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19646 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19647 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 7, 4, 0, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (44, 0x47300d1cc103f2fc9088db3f2ec4fcbaf473035088d43f2fc1f18e10e72e5e9f754d6f0d8099a8ebb9839cb28dbd6535f751d26c8689948abb3839cb188bb985d8e186217c5498484bc1839cbd82be2606eb50e72f1faf064d7dcc5d8dd7c637439cc17a7dcd35ba43f2eb5088d53f2fbc39cbe796ad839cc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19648 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 4, 0, 6, 3, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19649 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19650 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 8, 4, 0, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (14, 0x952fb2749ce9a273a40b9198234654bf696224254bd3952fae40bd393224240bec902fae40bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19651 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 8, 8, 4, 0, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (39, 0x254baaad514a54bea9d226edc87a9d225edc8779d227e74882b721f2749b4b7260a8c523ad52c28c522b452aad10ecb341f2749c6b00312bc9bead4ffe54b9c952ea6a8e20262fb6a4a14952f4254be9a0148a99484a640b6907d3a314a6789bea014a2789c7a014aa789cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19652 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 8, 4, 0, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19653 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 4, 0, 6, 3, 0, 4, 1] 9 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19654 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 6, 3, 0, 4, 1] 9 46 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x2e0af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19655 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19656 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19657 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19658 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19659 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 3, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19660 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19661 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19662 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 6, 3, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19663 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19664 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19665 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19666 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 3, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19667 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19668 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19669 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 6, 3, 0, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19670 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19671 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19672 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19673 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19674 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 6, 3, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19675 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 5, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19676 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19677 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 5, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19678 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 5, 6, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19679 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0491
