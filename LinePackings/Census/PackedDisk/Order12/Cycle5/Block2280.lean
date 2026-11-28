module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2280

private def images : List Nat := [
  0x118254ae8855e72004c33a74bc52b11810449b6aacaf30808849b4bbcab1180e855769a4ad0184e65a75595311100e53276aa4f1100c442a8cb4e2f6100e55a7548cf1bada3aa6079b8801008644af0aadaf0118a1225489df7628560120e99d35009065118eb56713008284ae8a3dab1008652292bb5f10284c0120e99d3502da3aa6079b880000c412a8c9a62f100c484ae8a3dab10086552e8935f100906232ceaae710100e5327548cf10100c5523348cef3004483aacb4d2b3004475a6ca452b008c822a92bb5f1a1140b322674d23100c48224aa5ded30082742a895dab1008652250b55af01140a322674d230008271a08955ab0114063a668552301810121b2aacaf100c4742a895dab1008654ae8855af61140b3a668552310086442aeb4d6d0004433a6ca452b028941221279db70308e342b348d7760086b3a688556360086742a895d637100c8553699c6b6101674d3489c6b02ac411a0e9a6ad70086b42a893563152480118a79e37100ca44aeca45e58008674ae8a35630100c74d3489c6b00086742a8935630308e11a50aa5773081075572bb4a90184e23276aad3102052229f4bb4f11100a449f4bc4ed10088542aeb4da70008663a688556370086642a895d6322ac063a66855230094623ad0ab66940a540118a79e370104665a6eaad31201541221279db701048551f2bb4f10114c11a0e9a6b712ac801a12795b59de27aa5835b88050914011cc89e779d523bc5877a8805008c1225489df70008a1221279db57008c342b348d7700944342ce9a6ada2880b322674d230118e11a50aa577041c43090ab4e8d03563aa6079b8804b563bd6079b880010c2652ea93e292028a119cc8a67720154119cc8a67763880b42a692d2302563acdc78b08003080a3a6682d230014411a0e9a6ad038048552c99c6b65880a3a6682d2301142742c6936a9201cc1228a99e3773080b42a692d232018a1225489df7010c2732caa46692014c11a0e9a6b72014263ac6856690008063a6682d23010465522cb4d2f0104862a34bbcf353080b3a6685523100c822a92bb5f14d563bcdc78b080100ce22250aadb74dd63acdc78b0801008a32212bbdb501802849a8a3cab0008c11a0e9a5750094801a12795b50114263ac6856691008a342e893db51008833ab0bb573000462326eaad3155080b322674d23bb563aa6079b880040c27118aa5e695004823234bbcf300048229f2ab4f1508044522cb4cef62880b3a668552302880a322674d23010c27328a95e29acd23bc5877a880201cc3090aa4657010465326eb5531001639a5c78b0800104a33a6cb4535000805322674d23,
  0x12240819ccb55653008282254bbdab10086442b69adaf100c4532969a62f00900819cca4d650094041a0ea4da5000c412a548a5ed0008612250aadaf3004473274bc52b100c442a54bc5ed90900819ccb556500082619d0a4d690004433232abd2b008ca23292bbe29019c222a92bb6290118232212bbeab500829220eb55a78da744b0860094f000825220ea4da70104663a76aad3101048549f6ab4f11008a442b779db350acc0120e99d3500804532349a4ef0004a011cc89d330104653234bcd2f12004929f4bc4ed01802821b2abcab00046232349ad2fa46764b0860094f00804429f2ac4ed002324b0860094f0088683ab69a56d00906232969ae2f0118612250aaeef7101065532bac670184473274bc52b0008a1225489ded0100e64d30aac671008884af479dab0188282254bbdab0104e65a70aad272018232212bbeab5098801a54895f70104c75a7489d2b2018612250aaeef1214091a0eb55a5008c4532969a62f0188272212b55ab10106232969ae2f2018e11a50aa5773009012292badaf100ca23292bbe29008c442a54bc5ed0090433292bbe2b0100a6522893ce3000c222a50ab5e90008232212abdab040c07118aa4d2330044732d48a66b0184c22a548a5f70100a1221279db50288c11a0e9a6b71180854af5695f10184c22a969a62f1181044af5595af50082a2250bb5e7008c462a92bbe29510161225489ded0008252250ab5e7100c884aeaa3da501046532969a62f000041221279dab0188272212bb6ab301c222a92bb6290088643ad48ae6d0104c552ee9a6270104a732d489e690104a652f279e2901142619d0b56693008e12250aaeed3004e232d0aae690118252250b55e7008c442a12bbead1008833ad0ab66b00082321d0ab66b0114271a12bb6a91298041a50b55e501844732d48a66b019c412a969a62d20142619d0b56692018252250b55e7008c462a50b55e90104a33292bbe2900000119cc8a56501046652369ad2f12004549f4bc4ed01142442aeb4da73004465232bbd2b100c4442b2bbdab50082442aeb4da701882442b2bbdab2300ab522893ce3010c254af0ab5e90088675a748a56d2018e342b348d770114233ad0ab6696100eb4d30aac67008c454af48a5ed00904652f279e2b0008233a70ab569000035b6057a0c000000229e8834e3000001220a79da53004e85aac9a56500082442ae9ada7008c454af0ab5e92014233ad0ab669200cc12a548a5f73008e12250aadb722a80b322674d232004a33234bbd33200cc12a969a62f01186742a895d63610165523348cef]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x33c11032906031a001d12681b0d520e0b111cb7531b0d50195f20080d3c1ac6b41959cf1889bd175f90080d461646ab15045907008e14814313052d0f013d125050114be7080d3e1009260f0244080d5c0e0b770810e30d61040cd98f0bc02e080d5e0bc0250a813b094028080d5d07009006c94905115e044db7034b4c02003001cb4e000001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x21d99520b1f6209d9a2ec94c2d97a42b11482c8aeb208d542b1147195f282311431959e92311462a045c2900ae1250572311440f03b427845128833b278452195f27241149231149260c451959e5220d01220d5723114b221da3255f9f2439a223114a221ca121d12905117d044dbf20ce9c0200311f505c1e0002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x4090440e09d43e0b782210d622324c3f27f43f199e3e17733d9a790e0b123d999d175f93080cee175b843308dd3c8cee3b5f933af214175fe5080ced175d3f39d9e5080d01195af21959cd381044373d2a175f9435cd7e080d0b175b8535cd8636011b255f9c175fe635cd78080d0834d4d107007a080d54330aeb329148080d53080d570e0b780810d60d61050cd9902f6290080d59315d6130046e2f6293080d5807008f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x4ab9a14827a1490df8483c07490df9483c0347991546197546199843460643472845f5bb440363434605424f4541538d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x4a9146484aeb4e3bec4e3be752ca6253da8252ca6e52ca6053da8652ca6d50460151be985046004f917d4fba844d53eb4d55414e76ee4b04044d53ea424f4641538f4c83ac4b0370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x57178956cd945447275545e354504054472b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6416f657182c7c3d4c7c3c1a66a70666bbe97b8de87a0de464182c796fa55a1d9a5a31f67859956596c45a1d99659458776ccf5a1d6e53ecd15a31303c9d6e53eccf6a1af76be9545a1d6c6a2d6b75d129767386741d9c75ccc65a31e6741c7c5a1da35a324c73f3865a1d9c723d4c7172095a1da55a1d9f70dadb5a32525a324660011b6f846e5e033e6e05516d04046c0d516bd3e15a1da45a1d9e6a0f575e02e15e033b6904516803a66803ac5e02cf6803a9679d6a67b0ec6416f25a3d3f67bd3e4816e14816e365a0d8658e1c66968765a091658de564182b479afa5a1dbb6327ec6269175a1dad61a7a96264035a1dbd5a1db061caf25a32c35a32ad60011c5f049a5e03365d840758832d5c0ac55bc5f25a1dbc5a1daf598912588235),
      (2, 0x5a3d2a7dd990)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x8417738417a58417898645e38417a48417888049c9423e9885c60110127710149c8417728417a38392658392758269048163eb7fc6bd8049ee804a6e7fc6ae7ea7ef7e999b7e9999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x8abc0089805e8885cf870ac3871685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x8b7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x8df88b8cf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x9745c296ce1395c5c294924f93cdc2921689914dc290124d8f98de870ad68716a78e005e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x9b8ad69b88ae9b8ac39a924d7b8de68e00d99905cf9896899896a79208ae8980d9483c00989685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x9d124f9c18de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xa085bd9f96859f8ac39ef889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xb345f2209daf209dbcb0198db2c5f5b191ffb01999afc028208d5dae998cae9998ad198cacc605ab45f5aa998da911ffa81200a70552a64028220d5da5f243221dafa4c5f2221dbca34605a21998a19999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xc19268c0061bbf0090bacbe7be8d3e8abc01bacb30bdd38ebc0a8fbb8df98abc03bacb4eb989124e538db84f45b78235b783adb60de5b51687208d50b50ac5b40001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0xcc45eb209c85209ca8cb1209cab9a3ad1963c9e980c8e915aa9989c7134bc69307c583c7c48361c3036bc28406a2196ca19997)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xd453e1209d9e209da4d364efb2c5f6cb1239d246bdd16293208d58d0e4eecfc72bad196fc9d3eac8e402aa998fc718e1c69238c48559cec02e220d5ea5f245221db0cd6403221dbda34606a21975a1999b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xd44b4c2232ad2232c396cdc396cd93224f2fdc999e3e17a393cdc7914d783b5fe63c8d08914d87db75bddac727914db7914dc4cec025d95d62d8caf2a34728d70336d603cacd3be9d5199d32914ac28407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x2210e33e0b77e927ece919963e1772e8996d3b5fe53c8cede775c636011c329147e6e104e5049a209d99208d53220d5c221dbbe48030e31255e21af0e10400148142e000cfdff58ade0131dd803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xec9265544a70ec9275544a7f4a9144484ae7efbbe752ca61eec6b8ed46ae4f915ec6f5bbb7832d4c83a9ec92ad48279d490df7483c05ec925646196cebf58fea80d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0xfc9915ad190e85c600c69202839256aaa7efaacb13aaa7ab804a6d7ea7ed7e99977dd98f57182bf4a7a97c3c027b8de4f29afaf3494c659358fb69543c9d6cdb130bfac949f96917741dadf8813bf7849cf603636904526803a7f58370f496f14816e2f3207ef30da2f29af9f101315d8406f080d0)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2280
