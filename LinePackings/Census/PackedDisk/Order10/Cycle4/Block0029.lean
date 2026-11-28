module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0029

private def images : List Nat := [
  0x12080940ed5b848201523bdb001102928ef8b04a011126bcf19bda78a40458c40511066c26e01840838ab4b0023010a2be2c008c0820ad7a848019528bcad54804121af3c44a301122be2c03046229f14cd42202483bdb00308a11a704b848302122b5ea14006449ed2ac043098a4c5f202804121af3c480530469c12e01046531f14cc00010485b4ef01102548ef8b0001188a6bd31010c25492f6c0ce102132ad2c00880440ed5b848202133b56e01046549af4c480309524bdb001046629f282004509123be2c3004463973820403110e5ce2c50082448ef8b0062090e5ce2c010c2531319b802219c86c24a01142331317c802311486c26e100888196e93000208cc4c5ea000076a40458c0000d2c01147000020192b2b4c013a082b64a00082428ef8b0023114c4c66e20142331317c8c02384a9c52c10088332327a848801d22b4ea01182548f14b984049427a2062004c341737a0ce830029a8a830808839736104603a086c944008c8232335b8c020a0e5cd2c10086429f28b0c0112086c9ea0118a11a704b802401d02b4ea00940440af3b000310486c16e009480122e3b004031427a20600086129f14b0c0111d05cda8100c4441b35ba02401d22b4ea000826412f3a8060384a6c52400044339716a00a240469b92c50082848ef4b180219d31a62a71a006486b2a0023288e4cdb06101371970408067088c4cd7001182339734c450720069acad00904339736c002401503bcad03986012291ac50438049b0ea3081073133510061388a8c9a802050231f359844029106cdc69360f5088032000209503bd2c0104662a327a0480120e6cd660104853232719f269e2a009050008a11a2e4b080530489bcf1000cc009ea2a102838049b0ea018027317149002438048b0ea00046229f06a22d79e6a0090500804439b15980069dea009052300a9386981880628469c12e00886821b27a880540469b92c2018e30a488a84a920048b8ec0114c1226f3c4024188a7c9b001186129f14cd8403a6a3c50212140848af3b1c40418a3cd0271a0c00a6a2a006710486c9700090a01a2d2bc0e600d02ac69008c4521f26c040222065ba6c1220e0126c3a806730028a8a8,
  0x8c47412b6c840329102b66e51012119b04b804028466c12e100c8838ab9b004119488bdb200048019eb2b4022194c7c53310146231317c8022190a6be320104c520ef9c04802a062b66e0104a6192e9c004609d35a4f13008e129b14ccc01388a4c5b2011c264ce95c0403208c7c57310088331717c8002184a6bd315090c01a6f2c542031062be70018448216d7c806810487b572010cc121f25c004130c85c1f2100c874cab8b004128ce4cdb0000076a80241402311917a573011501226d3bdc2440069acad100cc222705b8460118e5ce0811006521b09b8c81020e2ae6c31002649315b84c3024e2ae087c9a78a40458d40230489bcf1300487426b2b444019106cd6e11006541f36a046011d05cda831002639335c04e302082b64a008cc22a6f4c4c2011cc5cd310008a1222d3bc440190e6cd7101046429f28b080120cc8c9ea01046429b07c80440a0a3be4c00806221b05b8043098a4be7012080540ed9b8480188a7c9b001046441b37aa0e120069acad12804321b07c8061010e2ae2c01048332327a8023018e2ae0850880648ef82048301d02b64a010c27313192848010ce5cdb0010c26492f82802710c86ca2a2018e50a2891802610d05cde834040448ad5b804730c29222a935e78a802415c2302502ada810184521f281848540069b4af01840440ad5b80c338048a46b121d00126c3aa6d79e2a00905408c0848ad7a8027188a8c9a8301028397361004128ce9c52c7184084cab4b040511106cdc601840744ab4b002301102b5ea008c0740ab6a0ce648028a8a80120e309a89a993338048a46b718809406b6a048548068b4af010c2731338a942202503bda801942239336c24d8bd42200c850880648f17a002201503bda8010c2649317a9f169e69011634095001a6d2bdf248e2c01147201cc30a488aa4f69e290116303da78a40458c4a440049b8ec8a5639b80461c06638028a8a8730d0012691ac041194c8cd2e00048011ec3a942011127c4ec4c5639b80461d02740049b0ea0114263933818c01208c8cd6e7c5239b00451c80128ce9c52c00046229f14b004119527c52c8bd239b00451c02019507b4a803d238b00451c0048dec01147,
  0x1048532337180f69e2a009050004622a2f6a0001208c7c5660104e628f192142620049c0ee0104c71970920806184a7c53330090129f34b0403288e4cdb0200cc121f25c0404188a8bdb21008a341b34b8c01408c4cdea100c8232335b840220ce5ce2c00046231317a8040298e1a6060004a2393169804130d05cde80100e628f140840321448b26e308087126c8a806130889c16e0100a11a2e4b052520048b8ec0288c1226f3c5c021a4c1a62a118085122c9b806130887c97011810411ea9b044029066c26e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1160 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1161 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (27, 0x3968d090fbe090fc209db7809db77091b8408cc3d08094707dd66051d0c07207406c2d8051d32062f0405da9b051d35051d3704d36c0424750396b8031a9e02f2500232ff0194a5010c3c0083a500329e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1162 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1163 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (26, 0x90565080116090fbf108be110088e0fcbd407207306c2d30f6ea40eb1b40083a40396ce00329d0e4b2f0e42e00902ec090b450db0b40d07c10d07cf0cb2fc0c317b0bb1be0b6ea70ab19a0a70d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1164 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1165 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x1a0944191c7c19c98d191c801403a918d9741854aa17dcbc175ab9169ab61643ac15ef0615326414f2a11407d313102d13852213148412c890120bd311eeb51171bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1166 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x26489126488f275a3126899f26489025d08a25dc5725d084251c3f24d08624cbe22416d71c48c71d503323948823453c1c48c61c9c6622ca86222b8806cb2d060a7821dc6a216baf208b4020719d1ff4241f33121eb37f1e33451df31b1d4a19130a14130eb81c85021c48c51bb19a1b72fd1af1bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1167 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1168 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1169 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (5, 0x29547f28f1152840c62782af278af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1170 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (1, 0x29f08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1171 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x2ab08e2a708c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1172 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0x2e1a2e09db7b2dda2e2d49cc07dd652c8af8051d652c09c82b8bed2782be278b072b3115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1173 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (13, 0x3042be3042a53042af2fc9c82345422b31d02f00c62ecaf82ecb072c82a528f1d013147f2ecaf5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1174 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x3089cc0fcbed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1175 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1176 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1177 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (44, 0x330eb6370ae23f82923f11993f05d33ec2923e5e483b23fc3dae9f3d1e483cb24236f3363c74513bf242391c5e33147c3b23df391c5d3adb863a63e139c27b391c603882dc38453733147d37852636f33737029d36f23835c2ad3602e835caf335709431c0d232022d32020734c2343470ed3380c633147f32b11532030e31c0d53100d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1178 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (44, 0x360fbb4c16730801114bd29b4b47b34add674a166a3d966849b28a0eb0f449206d41c7cc48e93741c7d141c7d741c7cd41c7ce4754d741c7d248329940f17a47d6ba4743793602e9360b3f46b09542419946629e45e93943c7ca4507ca43c7b444de3a445a2243c7cb431a0042f10941c7cf41c7d0424a1941c7d34132fc40f17b40709d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1179 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1180 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (35, 0x52167851e48e4da39b5156874dab753e5e473314803b23c250e9c23adb873a63e639c27850606b3882df38454f33148137852336f3354f85ca36f2364f1a003314833b23a44f19fb3adb794ee3dd3a63dd4e6ec14da3854dab6a4c85023314843785224d330e4c8222)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1181 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (52, 0x330eb733102b5d6a553850df5babae33102a3adb855ca5344f918f330eb833102d5c4bdc4c8a6f5babad3f10e93ecacd34ca7a521677521679548a125b5d645aeea25156865a4166548a1359aa4b3e5e443b2375576ea039c2775960643882db3cb1e436f33458b43458729236f2353e5e3a56da225787cb3b232d576ea156da5456148355a3a45519fb548a14540bd053b1be36f33353731452f109)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1182 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1183 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (16, 0x63050b5f4ecc5e8a8b62c0a66247d561dac05aeea36131c36082076070ed5f9ac85f9ac05f450b5e82445e42345d808b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1184 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0x66c24441c7d566ca8b40709c66022d65c08b63823465420765422d64b0ed6400a6638140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1185 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1186 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (34, 0x6e0c076e0abd6dc9a06d40946c966c6c4fba43c7b043c7af43c7b143c7ae43c7be6c5b7c43c7bd43c7bf43c7bc6c4fb343c7bb68c0966bd49667f0f567f0f36b022268c09443c7c16a9a0843c7c043c7c26a419969cae2694eb668c0976809df67f0f667008b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1187 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0x70c1127047c36d40956f809543c7c36f40d26e80d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1188 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1189 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1190 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1191 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1192 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (1, 0x7140d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1193 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (4, 0x72850b724b077242be71f08e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1194 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (27, 0x7c6a1d0e4b440e4b497a8be07baa1f7b4bf27a8be67a13740e42f079cbd779cbda792a5078da3b781a4877ea517749ba7689c076747275e5d70902e5752d0e090b3374e3c4090b3c7423ed739a9f735aba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1195 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x84949684009683b0f583206b82c2df2954808229c281e3c281027880c523295481801e477fc5ca7f23e67e9b877e32367e33357d854f0e4b3f0e42e97d03797cf095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1196 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1197 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (24, 0x3968c090fb7090fb909db7f08094607dd38051d0d07206c06c2da051d3305ef34051d34051d36051d380396d60424760396b774240302f25185b32885549d010c340083a300329c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1198 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (44, 0x8d2cc70e4b380e4b3e8daa537baa258a0c438c6a018d25d20e42e78cea4e8c5e03792a4e8be3ee8b6a2577ea5388cc438814ae1eb47e75e5d20902e78ab040090b3875ecc7090b3e7423ee739e0373aa0109db7c0d07bd0d07bf8a0c070d07ce792a4b89ab75892bae77ea5588d0df8810e987733487b43487733586f424739c80865c57)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1199 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (25, 0x90564080115090fb80809418fcc340f568e06c2d40f568f0eb1b30083a20b56cd00329b0e4b300e42e10902e4090b3a0a70b30d07be0d07cd8f72990c317a8eb1e40b56ce8e719d0a70b4)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0029
