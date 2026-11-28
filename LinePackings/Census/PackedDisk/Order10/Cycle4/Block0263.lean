module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0263

private def images : List Nat := [
  0x11804741335b4c2011107c9ab921af1408032e6c2022953ce3030808a54f38d8454c0e408d0029f11208033444019488c9ed8224f1348032c045440c408ce02046848ad7a8440198a4ce2f9918903942341c462410508d21cd6d8240471e645a40e608d071169041823480674e022b50a7100264e274ad00128869b1d03ca2963c02514734ba0b019a5991897017030a647240c8184a11006731699c446012124adaf30804522717b4046240e508d0000ce20a2c52004625c05c0c201169039823400684c447a14c01a127106962844019489c5ed7c64a61c0448c46012089adaf11804742695b4117a987011236080441a5072c12511f019da804dc44c0e35b4c40094c7c669048c26c1e55a410309b379569310025324f8a44e2026c5a627130809bd6989e40120868a98e6a2121388032cc40094c7ca29030c29bcab8a6245480c408ce11006521f283408119d02b64a110066293193c734add1011873004823a2a64c0c22a6e1a60691191029c6120061220e2ae6c920408b54779600120869298e1ce2c7240659600338829b1480308e9a8678a264645407a0460288c8c8677a0c2011107b64b118047412b9b58474c0a81848718046406b9208c9a5c05c0c23008c141ea4480464dc25c0c81008c3216e8480474d823c548009103126e6288e626005c8c21008e3216d848403408a4b992928408b527794046440a71848028408b52779444019488be4d3004823a4a644c01288e8a593100ce2222c549840095379e291008c3226b740c20110e9360b89193029c612046011c89ae0d0004821a2a63800128868a58e1180463a299ac040094c79e29310026464a7a660230ce50910138c09ad9149444019925a62f1100662a698bc704ba4b019a5110065492c8bd802384a81912118048492e5b410349c41a58a100ce4418454800230ce50910110065226c8bd6e9c183011277008c341424484401910929ed8808e129a6448ca1024d4c5e53100264dea8a4503026d725651100654a297b492645407a046008d0231e85494023852699103100263a299ad402305271910008ce23208548c40098e8aa69038c29b0ab8a4c40098e92a29138c082193594440190e92a0d,
  0x8508ec20000031062a840308109b969610023122a7a66c0000d1280641404509e869e32300448b12b9b846039702b648100c4921ab83800209e869e2a118106a0af92940209e869e32010468b12f92804121ea3c64c01882921ab8388c0393319e2a010c28a9e99b00221a6e5b6082018e819724080450a069a5cc6100e4cc678a8023124a7b608100889c1ab7188050a069a5cc00082819697318400a3379d2b009522192c7400674c828b148508048c9277b40464c467a9100095221a2963902011f289dab22a7103102338801214c3c66e618049b86b82040229066ca0e23251029c6121020120e3b66b510027cda78a402448868a98e2004a638e99c0047444a6991240804940ef6ae60238c26c10a3284092191794136113158cef9808c119ea4422a7c848200cd980ce20a2c52240128864b1d0138809c5ab49cf28b14f009053100263a334acf19b14f0090549193039423400e2313038d723080444a2f6acc20111093dab008ce441656c8735c1c9011879913103142338023410a2be4c00952418ad8380464dc61ae0823a698016d308699ba0b019a5730809a55138c0474d8a19e28044ec53c02415844cc0e508d05cdb070c0449e327a987011230113103142338734b991011477008c11a4a441ea94448200cd6a24f1408032e645440c408ce]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10520 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 3, 1, 0, 0, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10521 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 1, 0, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10522 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 3, 1, 0, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10523 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 3, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10524 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 1, 0, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10525 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 3, 1, 0, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x94484128910187320294b4052970063a70000ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10526 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 5, 3, 1, 0, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x1471802617684c2f008c0e80f5c7c1ace582c1e4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10527 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 3, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10528 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 3, 1, 0, 0, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x49dfc1fa52c38c53824eff0d9aa21957980a690858604)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10529 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 5, 3, 1, 0, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0xc6b6f18d6da323dd8635b88c6b6e18d6d82f43f04549708a92d08c11222a4585923984c2fe098600118228542670a341c12b1442674e84c8928958a011542c0b08a0400ec82c505)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10530 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 3, 1, 0, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x18d5d431aba47135b0da6b80b0c7a3490bc635740c6ae618d5ce1181ac2617284c2e708c0d80d66f81acde02c1dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10531 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 3, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10532 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 1, 0, 0, 2, 0, 1] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x1fa51c38c4086cd970e306e1fa5187e4058f28f10e30241b4284762728ec552)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10533 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 5, 3, 1, 0, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10534 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 2, 5, 3, 1, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10535 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 2, 5, 3, 1, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10536 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 2, 5, 3, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10537 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 5, 3, 1, 0, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10538 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 5, 3, 1, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10539 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 5, 3, 1, 0, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10540 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 4, 5, 3, 1, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x4a90d48b71352483ca2dc6145b8be9149b51a78023cf4045b8a88b7144eb29e9dcf87479e848b7130ee8141d653845b3b68d1560aabd622d9d73ac64c886d08aabd6944d8b432712513630f0627a14b8525bdf282103896f7c12def125bde0758c4d00eb01f95043bb67e7c731cf45921e0c5025bdd04b7b9c96f7792deee3bb7fa758c18a48cc198ae139b1f0659364e2e3e9c5c812ee6945dcd24dd5d49b6a5435a1ae60add8a48729a2a4c2ee6905dcd18a473b198a5d2f30c6659368bcc321798652ee6105acb88bcc2c97985831a5a060ac98a473497985f2ee60e5acb8ca29899453122c034c5724ccae74315571d291ca8513638a26c513c80c2613f23669f896f73125a7f23e3b045cafc860d4107206),
      (4, 0x4297068b715524e1e0198c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10541 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 5, 3, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10542 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 3, 1, 0, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0x5911284b75595a637ab4c7425bac2b0182d60c6492dd6056a20aad442960c6607189d5831961c62714265092dd4b25ba944b753096ea28718a15698e2ad441d5f4c587189f56a218aa541150a2c2a145c552a0aa8515d50a2da9ca1e0cab48a73b014e76129126d5110a6a449b94442aa84ca34f8fe69f1fc93e3f8a74a05030c169a17a9342f68186904c1408061cbc0c39725807a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10543 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (92, 0x4296f4e6a77dd0f61a01d4b759230e87ba1d08feb9a9c773538a9149b91a78123cf3373538ce6a711c96b0a20fab479e68e6a70d10a1eb92d5e71cb968d1568aabd3b82e2d6f5c5e886dbcaabd41c5e076eb86edbab511e76c214b7e6cd47282103da907835ee1b6a41d8cab4e900ea51f950566c994d3a858f4592a3ced968dcc8d1b9499d6219faa7866ca46cab590a48cb198adf60b744659568e2eff9c5e04636690c8d0c4d686a182b742921c468a97d91a1832342f291cea66297182dc699655b38bc007178158d983b1743331a59c60ac94a47339a2a606168c0c2d18582dc62f9cb05e06245739eca472893c80b2b99ec36776175384ae635023e3ac45caf96e2bf2d33d7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10544 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10545 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x8a27ab17b576289ef1557e27cd4b05561c9f351095589f8a53165239d0a4275198a5b60b707105ff620bffc416cc304642f9a4561595fc2b2c189e7fa634b3220bfe148e66882ffd0acafa159603df42060b705105b2ca47281484e3279010555e221f02595580b8651a90acaf61595dad340a42973700327600649ba1d1c801943003255d66a1400c738018e30031b5d089cc00c9f80192906a76a00651c00c97849bb503355a0064e400c92819ad306a7660b55ebf103c819ad0ff3e61f87c6400c707fa0b2f453b1fe82d3f103d7e1d84fb3704a42e9198ae060b726f44675e88ce3d0793304734f9a41dd98ec3b31d77be83c6b4365e88cd9490e37a2334ecc759d98eabcf40a780288ef33a4a42a83b31d9),
      (81, 0x214b9a9ace79359cee6b39d201d4c580d21359fea6b3fb284c739755232eaa325d5484cebf21b382aaa92cc6c8288d905a479ddad4873da90d5cc67aa6a432f319ea6548e73515a4974f5931a1b4f47b11e8f63479ddc7e92ce5d5374baa74974f572e9ea65b5edb2abf295239f2a4430ae681aea7655d4ecd2840056e89c2dd139938e5c82117644bb2c962228489030911fcaabcfc8976488311f06a43e2f6b195582788311c886d4caabd015582890a8b7105fee20c46c7a9cd7cd411105fea3b4fc9557e18dc538d48a1a2f69d2084bd8c4626d489c62f6b22084a98c460c5561c63117c45ed36)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10546 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10547 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 3, 1, 0, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (70, 0x100eab2c87f29d38aa807be55a8e3ab51cd97547a1c61aa8b5d587186850993b39a77e5d51cd0a73c9754781c61d15a8e4cfaa210e30e4ad473d00f7c0718200e303c1983c038c150718289d38a92ea8a6814ff4e69c697545140a7e4330e7a84c9c53a072a740f53e44a2c87f34c1706982e153e449a750004c1704982e127d5d50718054c1736982de9305bf260b9a4c16f0982df1305cc4f68d40e30169d4004762070ec4e01d89c43b103c762708ec4e31d88ba3b1518762a84e9c619b528939a71e6d4a2a84c9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10548 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 3, 1, 0, 0, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10549 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 3, 1, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10550 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 3, 1, 0, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x14b5f3a9349d518dcf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10551 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 3, 1, 0, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0x29a555591ce5aca14f543002cf4ec564c2da693e3647390e3500534b8cb3d3a54ba6bec8e719c6a06b3d37569a8829a589d349f4b239c2f9a461f348a534b8f7cd232f9a469f348bd91ce07cd44cf9a7cacf4ddbe6a3a7cd42f64678ec54c8d829317cd47162a68ac148bd34b15afaea95c326eb864f534aadad18955a31268c693550bfaad18915a311eb264f534aababb1bf502186a8601d4dc49a810ff4d27c8bcc30979862a6971a5e616cbcc2ea19377a79812864de29e606d34b14)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10552 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 3, 1, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10553 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 3, 1, 0, 0, 2, 0, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10554 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 1, 0, 0, 2, 0, 1] 6 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10555 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 2, 0, 1] 6 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10556 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10557 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10558 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0xc885e98f26f31a295dab1ddc501bd852d330a5a75d02f4c4e3bb87526f0a5a56089d3c097e97e68f6f94ffdeda3dbc93a777780ae85a65c9e02b813796e2fd2d85a75ab11c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10559 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x19bc24b33847e5949bc4e23995037ad85a564f08f)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0263
