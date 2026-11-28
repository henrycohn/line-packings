module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2279

private def images : List Nat := [
  0x3004483acc9a6ab30044752ec8a66b0184c22a548a5f7100c48224aa3eed5100c1225489df71008652250ab6ef9a6a3bc5877a8800100a1221279db5100c4742c8936ab1008654ac8836af61140b3a668552310086442ce9aead1594801a12795b50288c11a0e9a6b770086b42a8935630184c22a969a62f11808552f2695f11181044af5595af3004e85aac9a5651100a44af489ded50082a4ae8835e703a043090ab4e8d510161225489ded0100a1225489ded8008674ae8a3563100ca44aeca45e522ac063a668552350082652e893e27b4eb17180c228480094623ad0ab6690008254aa8835e7100c884aeaa3da5008c4652ea93e2912004952ea89ded20154119cc8a67701048652ea79e3302563acdc78b0800080652292695f10008a119cc8a67530048232ceaae710114263ac685669100ce22a88936f11008a33ac8836b30080654aa8695f103080a3a6682d230004622a8c9a62f40a540118a79e374d563bcdc78b08050804452ec99e2f65880a3a6682d239d523bc5877a88073080b42a692d2301046552ec9a62f010c2732caa4669acd23bc5877a88001046532ceaa671000041224a89ded0104a33acc8a6750008063a6682d2301882742c8936ab1014623ad0ab66900886442ce9aead0104c552ee9a6272028a119cc8a6771200a952ec89de50104a652f279e290118271a0895eab3008e12250aaeed3004e232d0aae69011c262a8895e27100c822a50ab6ef1008833ad0ab66b0114063a6685523000462328e9ae290014411a0e9a6ad0400674aa86956350916011cc89e755090c0120e99eb723a0062ac2452675080c452ee99e250184483acc9a6ab201cc1228a99e3701844752ec8a66b2018a1225489df701a0412accaa66f0088652250ab6ef010cc12a969a62f008c48224aa3eed00904819ccb4eab2014c11a0e9a6b7011c062a8244a270104c33ad48a66b0004433a8c8a66b0104642a4ca46ef000805322674d23010483328a93ef13004443acca466b1180c2220e9aeb7100c463ac88566b5008264ae8855e71100a32212bbead100c8742aa95da5008c464aea855e91100833ad0ab66b008865220eb4ead008c47220a95ead10088619d0b566b201cc3090aa465723140b3a66855230184443acca466b010465328eb4e29231c0b2a8244a270104a33292bbe29000443328a93e29000035a5c78b080000002322672d230184463ac88566b1008642a4ca46ef200465220eb4ead008c47328a95e29008c443acca466b100883328a93ef1018447220a95ead3080e4114cb4e9111008619d0b566b0104662a48856ef010c242a4ca46ef40804542c674ead,
  0x88685aae9a56d201541221279db72018e342b348d7712ac801a12795b50114c11a0e9a6b700906232ceaae7195df44080a230d00118612250aaeef6100eb4d30aac67259c062a8244a270008a1225489ded0100e64d30aac678008e34af548d6d0184475a6ca452b7101065532bac6700944342ce9a6ad0008e342b348d6d100c8552f2695f11008884af479dab1008885ab279dab0118e11a50aa577a36f27a046011510094c0120e99d3503142242c693ea90188284ae8a3dab0088652292bb5f10104e65a70aad2720182342c893eab7120062ac2452675098801a54895f70104c75a7489d2b2018612250aaeef000c412a8c9a62f0090433acca466b0098a01a48895f50014223a8683669b4eac8a8440190f008c4532ceaa671611c0b2a8244a2701882742a895dab40a92019d0695772300ab522893ce310106232ceaae7100886442aeb4d6d2018e11a50aa577b4eae4b086009511008a32254bc5ed3009012292badaf0184483aacb4d2b100ca23292bbe29100c822a92bb5f10004623a70ab5690100a6522893ce3008c444aeaa45ed10088342b2bbdab000c22328a93e2900082342a893dab041c43090ab4e8d0004a23232abce96004a23a74bc4e9101065118eb5671008c48224aa5ded00904819cca5e6b001c43090aa464d0104c33a74bc52b0004433a6ca452b510141221279db7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x28634010635008bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xa12510992510886350792500698df051250040dfa0318df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xb0635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xd788b0c7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x17924d0f96890f96a716124f1518de144dc2134e1312c5c21145c210cdc20f8ad60e805e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x1f92271e86191d06331cc67b1b468108876e1a0d941985a0180741)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x22133e20930c22076e21000b208746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x2abbe929472729472b28199e27999d144dc7134d93134dc326cf2f10cdc42583ca24c6bd23836b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x444af226b2ad26b2c32ae403269db0269dbd41198f4364024298e141199b41198943691542934b4119974097a33f40253f402e268d5e3e996f3e99753e99633e996c10cd8739f5bd3d64ee3cc7283cc6062fcb4c10cdb73b45f63ae4ef3992393812383605593992093813073703c73603613404073583363404062e114a10cd782c0d0833dfe632e2932c0d5831dd623072452c1d9e2fd3e12c1da42b53ea2e39a32c1c852dc5eb2c1ca82b6980)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x483d3e26bd3f5d96f24830ec481d6a4b16f15e37535d8b11268d525c9af0506ef94c39a0506cc14c39a15b052d5301435a845959808e5845e257507c5692b15512ad54840053014252008d4f5f9f4c39a24f5f9c4c39a4480d5151b76b506faf4f5f984e1aec4d376b4c39a34b0b0f4accc6493a84144dc1484e4f47000246c6fa45002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x6bc6ab735f90728d466dbc067163b16fd3dd700aac6e8df86dbc076dbc046bc6e16fd39c6e8df76dbc056c505c6bc6fa64d4d167698164d4e96a5d67600f5766538f694f466802e16803d46769805f878266538b654e1464d4bc63759162538b61836b600e1c5f8da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x800b127f9a007fa9067fbc117d061a7e92557d05f5751ca17c27f47b31e6751c7c7aa7067b4e93751cab751c897acaa9792fad752fac78007a78008f770b0f76c5eb751ca8751c85748782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x863c02294a70294a7f85199684996d144dc426cd93134f2f26cdc310cdc78303ca82cb138183ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x9b4aa926afac9a2fad99ce93269c89269cab98191297948696b9a410cd9295f5d43d64e131dd679454e993e98192ce4f10cdc191e91b3ae4ec90a76c8c27448e83d28f048d8e83d48d14868c2d428c0f1f3703ce8b84d48a03ad87f245895d6288849c87f243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x863c1a9ccd94295040279a79144dc5134ee110cdc52583cb2963eb3703d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0xaa5adb26b24626b252a9f209269d9f269da5a864f1436405981971a3e3eba864ec43691b98276ca74b134097a5a6dd61a56290268d59a4e4e6a3d040a4e4e1a3ca7f10cd8f90f63b3d64e693d54193d3eb134e9c10cdbf91e4053ae4f19099718c3bf1a20570909912a1a7443703d28b848da0055135833e9f049c2e114b10cd7e2c0d0b33df9432e2902c0d5931dd639ef7b62c1d9f9d72092c1da52b53eb2e39a42c1c89134e932c1cab2b6981)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xae914bad77b6895d63ac8551ab7245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xba4d86bf5b85ba4d7ebf5f94be8d0bba4d8fbd763bba4d94ba4d92bcf5d4bbca70ba4dbfba4dc5ba4dc1ba4dc710cd8633db85b45d61b6dd6331dd65b9cd2dad77a3b6dd65b45d6392dadb2b5541b8033eb703cbb6dd62b5caa9b45d67b3d4e9b283cab1bc1ab1bc02b01a79af196d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x99ce9c2c32462c325299cee1aa4e4f2c2fac51afad99cf2f2c4d932c4dc3c29996c117a5c0cdc5c0cdc4)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2279
