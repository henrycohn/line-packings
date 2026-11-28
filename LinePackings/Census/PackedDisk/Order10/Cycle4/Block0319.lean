module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0319

private def images : List Nat := [
  0x12204029c664993880867a848122060394464ccc9080e51110011461320874ccb9880e611103326203944440045184c821d211810734899acc01309142a4f118088348e92c0613a0b449a5011934c5633bc40240d24b96d8b2602096e32040240d36392b100cc229c99c5ea14d910112770906049446444032888732719b8d162c0448e2404d8933963490126444a79e081494f011873004e2414c9a440328926262f231ca90228119a241813511d16c0d372c0448d8404951121e77a0525440461dc0218535220d9900c5444879e602184e5220d3004e24d4c8a5c0218505224d9b220219ea12040238d04b26b7090604d4464440328887325161013724d058d06708106115201182519f2440403209062a4f100883498e82c403289173269710136244a89c025190f64a25009060394464440238d3532299998203944440403308a72632689060414474dc021850521b388086139486cd4c880829b8c87198204144448403288873232809060394464e067080861152549e8808ad30004609469410e441ae988ab300c20410e22a4d600861394884da68080871152409460418474d667081061112880861314874d92880825b8c863a60209703218404649129e701a0a136482bdc0240d25090d838d362c0448e240494f121a7780881498682de24100a819937326021a2a12192880867a84800950338a8931c68100c4095350904049c66440613a044498b509040320674c10708ca6490550088149c6836024100a719925008814186749136ba222acc0500881418674de24100a81992]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12760 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12761 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 7, 3, 0, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (12, 0x2f94209d2002f681c891002f8c107da002f640c88803229800bf4002fd400bf3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12762 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (11, 0x69a3f1a6a9861a12165b9c55cb012274c489cb105bac394a70d5bac2d4a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12763 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (14, 0x12228870c210e4c8c3931d12228c70c270e4c98488851f30c4841932106482d3231f308470c31)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12764 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (16, 0x2da564aed021572b8a5a12275b9c91cae2472c04889d1c30583931a122264393171571fc489b5236194394a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12765 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12766 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 3, 0, 5, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (8, 0x2f98209d10322880c885002f900c9cb08274c0c9d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12767 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 3, 0, 5, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12768 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 7, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12769 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12770 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12771 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 7, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (68, 0x3015153d4865203750c9bb49a9053d4003a22681087a3a226cc042e301451426943ea5753d3924f4fe8d2168339df526a483a2278e889f30109cfa9563ea578ce7733485941087c4c3c1d28e2149a92d0ca1349a958e88960421dce889746094d111614475ad0cbb240735cfa9633a2204e88823c681cc0523381f48d94813640acc05263651f4e87f4041f64e87f5301104c051e30147ce0827382124d9486362ed0d902f3485b4ce7833014acb89bc3014b0b89bb3014a4b89c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12772 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 7, 7, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0x87a6293d3b94f510cd213c339e2e118ed4f4ec4ce75234870a1064e8295be053496464a8c044230148069a957f9fc53d3ae4f50d8d216e339e2469a373010e869a943485acc04381a77d1b9a203484e4d21c166ad1d9191c3010d069df366ad5cce77b3484dd6eb96339d35f4f067d3d75e95953010d9f4f587d3d79e95967a565de1088704839e107e774569d10eb744399d10c573a5956e9fa4f4ed0ce761704840ce759348724d21c64f50edb9a446e690c69a3e4609c469aa340736d182686d198869e074070ddac9bc460379a1b896b26e591a184609e9a0fc6686e2d0cc45105b6cce9f166ad1991a4d62787d802a25f6a8571a395ba8110cc4433a991625d657c751542b8),
      (6, 0x87a6220534c6464a0c043f30147069df5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12773 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 7, 7, 3, 0, 5, 2, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (64, 0x9ba968d21cd348732797fa9d9b266ea59406dca64fc73487456e9f9406dbe65b8c5ba819fe820814d15919253010bcc0515969b85fe8214f4e7d3d4253485a4ce781949e65fe84764646cc04287fa121fe849339dd8d2166814d553d3c24f514e526d9235f5a4c991235f55182549046f48d7d9432f388d7d7235f623d7758f5dd23d7738b9df59a1687d4e49f53ff7d4fe9f540021285084a1349a58e31cd7212eca2e773668595e8f0788388220e21)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12774 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 7, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12775 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 7, 3, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (19, 0xc054f4f5205480df43270e948a2362eb4ce75ca77d04d9022a51fe8c05374f51f6949cb362fbe8e3efa016ed480de4326f0d8bf4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12776 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 7, 3, 0, 5, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12777 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12778 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 8, 7, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (16, 0xac0f1ecc6b5aa0372cc9a2b4688ab03beae1ad6b862bac0f02cc6b9b00266b89a2ac0f1aa06b3aa036ea099e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12779 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 8, 7, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12780 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 7, 3, 0, 5, 2, 0, 1] 8 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (4, 0xb62a3ad8a72b62c1ed8a8d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12781 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 5, 2, 0, 1] 9 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12782 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 2, 0, 1] 8 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12783 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12784 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 3, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12785 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12786 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12787 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12788 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12789 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 3, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12790 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 3, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12791 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12792 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 5, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12793 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12794 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 1, 3, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12795 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 1, 3, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12796 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 3, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12797 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 3, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12798 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 1, 3, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12799 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 1, 3, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0319
