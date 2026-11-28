module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2217

private def images : List Nat := [
  0x1046646eb4beb2acaef51011618480008a646834cdc695aaf5101161848100ce442c56d64a1008a442c76ce8e04aaf5101161848956ef5101161848a4aef5101161848bcaaf5101161848b4aaf51011618480026f5101161848008c4552f17b6480090465ab19adc600082342ad5a66e1011033ac55ce8c0088674ea95b6f020154646c34cdc698d358b2c0229e700d338b280229e7100d044ae56be8a100c8856e56be4a1008885ea76ae6e20194546e33be48a5df1510136184801142449f769e343080874ee55c68c1180c74ec55d6080100a646834cdc6100c4442adbae6e3081075ea55a66c3080eb56655a62c1180e856e55b648000824522d79e6a008c455a6f8a6acb3e9151013618486101674ea34ae0603e915101361848a3ef1510136184800082449eb69e34008c45522d7a6761100885ea76ae6e01046652e98be4a00004646634adc60104854ae77c68c0024f51011618480088675aab9b6080104aa5e277a66c0114233a77aa62c008c454aafbb6081008885a6daadc6051f15101361848b51f151013618480008233a6baa62cbd1f15101361848001f151013618480000f5101161848]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] 6 55 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 0, 6, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 3, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 3, 0, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 1, 0, 3, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 0, 3, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 8 222 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 3, 0, 6, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (1, 0xf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (70, 0x7e3555f8cf47e3569e12067617c9c80f86c18ada1a7d4a75f529d7a4a75e529d7b644ac129d594a7561889e64a75f929d7c4a756959db4202f0959e60526cb1780bc5a2f0159e56526cad381694a6c4929b164a6c5129b134a6c5d29b15460269086643c1e5ce133c324cdce076c2e0030d8005321d9cb80050a75d829d740a75e0a92470a75cc29d77264ac8818331279785816b1c490c618dc1605a049db21276cc49e5f0a75d429d560a755429d5712795429b0f0a6c44300930a6c4018010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (53, 0x29d880a761c29d8c12768049da212768449db91276ea796b60a759029d630a759829b1e0a6c7429b23126cec49b3ca465ae893400a765a78ae80a6caa09d8582762e09d8982758609d6582761a09d8a82758849db81276de68f8312798c5816d0a758049e589602be09b1f826c6e09b22826c8249983826c7209b2116051239207884d8609d9482765611ada826ca209b29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (26, 0xa760829d800a761029d5e0a75fc29d830a75708182e1279845816cb0661eb99721605a849db51276d849e620a760429d5d0a756c29d5f12795c29b180a6c6aa00b90a6c6418011)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (34, 0xbe5a5b096c8c25b1f0970b9e5baef9671e0491b0935cc24d6f796a09e2c2379331d65a5359692d659bf59693ca046b68077d64cab59329d248f331245ca03631969ec65a7f1932ec64cbf19330be5a56e9691c25c2af9670ba4ca2d8004)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2217
