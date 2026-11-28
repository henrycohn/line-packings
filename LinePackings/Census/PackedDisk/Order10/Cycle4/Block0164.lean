module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0164

private def images : List Nat := [
  0x7a46c940ea201e91ae323b08001148119ec8cde91b2323a8805100f848cc48c4883080719731220a201c66480453d0261a13011504098674c403490462a2f100d04118a93cef6aa502a0403cdaa838a8100f36a9f02a0403bdaa8c8a810186710025a2120288f9410d38c0a2459243ce363a60224e35c10253cc0612133ca2d7a924008ef8b64a490023c9ed82924009cc988044a8f10288e6491138e067284061133409503018474cc014d84429f13bda98c8aa101c6810025a1b20288c9410f38e50680ce2ac69018519310e594c01398442a5141a0a101c464e067204061152500881198e8cdb281dea408041180d4408e9ac0614d8e441651180b8388c9a4c01458442a4f60090309487cd80238c252213]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6560 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 5, 2, 0, 2, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (93, 0xf068c80346be1a09d0de8f06a27437ab91871b80de850de42621022cdda83a2916b5672c22143850988a08b394e16f245ae58d98c84c40005221e5a4c0148c7476b203c79b043c80ea2bc6695a3352b187d41dbc84c3a045ae270b7522f908eb204261b8029a4f2d2200a6b3a794903f8cd821c3ce9b0a4dc022cc85c780149b90459a0b8efc2938208b5930fc58809fc404f4202792c04e960264b01301c52c0a4dd8714ac293781c5290a4e1952f540149031736203c3901d30a97b600a70255d4103f6479d3c149bd005238c5dc82938800a6e171d08809d8404ea205290a4df0714a02938e08b3b0459e822d780149600a74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6561 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 2, 3, 2, 1, 0] 6 7 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (5, 0x1100dd8806f44037e10189080c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6562 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6563 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 5, 2, 0, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (34, 0x2800254001a9c09a4c0e9a70235303aa9401f4a012a8002338119981f0ca053a502fd242ee92177c70796485bb242de8e0e8c90bce485e91c1ed940304a0836486051c245940294a07ba48615243078e15ec70a92486111c2ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6564 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 5, 2, 0, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 21 [
      (20, 0xac001d6003ab000b58002ac0044e047a70277381289c09c4e0462702293810fa81ced600027022f381139c087540e72980f94c0b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6565 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 5, 2, 0, 2, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6566 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 2, 3, 2, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6567 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 2, 3, 2, 1, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6568 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 3, 2, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6569 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6570 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 1, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6571 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 2, 3, 2, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6572 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6573 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 2, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6574 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 1, 2, 3, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6575 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 2, 3, 2, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6576 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6577 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6578 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 1, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6579 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 1, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6580 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 2, 3, 2, 1, 0] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6581 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 3, 2, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6582 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6583 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 1, 2, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6584 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6585 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6586 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6587 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6588 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6589 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 2, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6590 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 2, 3, 2, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6591 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6592 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6593 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 2, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6594 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 2, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6595 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 3, 2, 1, 0] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6596 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 3, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6597 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6598 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6599 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0164
