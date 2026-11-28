module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0019

private def images : List Nat := [
  0x184e232295cc4c510067cd300284c23a693c404518487b670011c23416d9218e980893c54220146121b38b8041315279d314ac6d9c08033e2f3b6692004a0114811a136bc40311527c52c008c822a2f6c98402a4e48cf10100a639233c48a0498e48cf1008ca232297c84a410066ce2e800c4749634b08e04d8a89c690088833a6b6c080618487cd7000904019717b002238cc8a573000ed7a480128000288c48cef20146121ed9c000218487b57040a00229f2619025008c8cdc620142445ed919f16cd4201127931c4009513a4ce90804541a80114233233720ce8004a6cd240114233a336a002311538bda850900232337184e8180464d2b00900229f1618024008c7c5661290033db381004608ce9ae0893d516080449d9371002544e9341c2011526a00a208d09b5e850a4023229718122204682daf12146012136bc0e2184893570009402322971a6f6c5420112720146121d38b1c6800486c9442018233a6b822136adc6011237b4f28a4801284881006649ea84daf5080449c40311109b5ea7a4719308032c0670804541a8024717b08032e6d7ae06011231314401a134b84a4100674e2c10146449e56c0504180474d6d80a40335697124f6c54201127000c4741634b00f6c542011270088664a295b8806184884d6e000c20114f6a0003004a6bd24000697b08032c002204682daf201461220d9b800218488356e0000a69d24008000080451da80118a121e78ccc0209106be4a008c4441af928c013993495700114233a6d82080508ce9b608000823396d82000034e92004a000046246b300c0141d3595a801844545ed920040090f6ae06200c2545ed920c0209126be2a1008674d698b080119914ae6e30810434ab9b802311126be2a0288243db381980238d058d33008c4549e98b18403a691ae061008884da77a806111914be4a3080e82ca99b0440214f3b6702014243db381804508d09b5e80008243dab81880508d09b5e8000823416d7a0061208a8bdb201006121ed5c0c01220e9acad0184822a4f6c004018488356e2014811a136bc0001daa100890000d5080449c04119d35a62c000ef6a840224000114f38d2c0104884da77a8001008c7a566,
  0x2718046452b70a6032d3161002700cb4c58450980241337996d1cd30200cf0188254e2f6a08063a691ae067b4f19a48012804309126be2a71a60121b051004138d06ad3330202434af9a84041a0d2ae6e0088674d2b6c002240ce4adb222810931233bc80609513be48010ce849634b2123080453da8838c0129b3492516100253ce993220224ef50a06708044cdaa010cc741634cc045090f6ce066bcf28a480129ab1cd30200cf8a4737b08032d840424e48cea011823397382004608d05cde8008c464d317a8024114f3c66c4ac738b88033406700486c144034f07a4801280b1c52e200cd008ca231317c848810065cdec01146121b38b9440424c48cef51012639233c4040414c48cef03ced8a480128485008c8cdc60124243dab818807326919e2a12980239338184a600904cde674cc4009914ac8c500487ce061214023a33699c69808b4c582019c022d316080c1100682d2e2014e64ce34c0d04004a7cd84122003357371002311d35a62c2014c944e34b8ce800486c94400944644e99b88a6080684de82280c741233ccc88080464dea038c4009914ac0a20806835e8001c4624678a80e0308a89c6973204009533a5d0600893cd42]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g760 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] 6 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x82a340653982024603617a05c2a80611300709e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g761 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g762 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g763 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g764 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g765 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g766 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g767 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g768 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g769 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x1984782b090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g770 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g771 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x5549b0c01bc16c4702aa410480c408621e0f2d281e5b583c308)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g772 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g773 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x4417a088b4e1085e81ec7743a5a706f1dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g774 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xf9a3d16d3fe3d68f4744e98e49d31b29361bc4706a06f0c8b4c183c042f26f05af01084b4c1597e82826f04c295890bf4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g775 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x88b4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g776 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x49c23c8f84911549b2101bc40c4703a5a502b08f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g777 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x220c1c44185088b6e2783da1ec77c9a53092f1cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g778 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0xf9a3f2bb9845568a0744e88e49ce1b29044bc43ca60620c8b6c1838fe2f270c5af0093ca601597e62826f8a2294890bec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g779 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x44184088b6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g780 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x5bc240b784791549a2101be40c4749a52f96308b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g781 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g782 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g783 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g784 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xf2db81e18383c30a30e3be5e07b4bc5309731cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g785 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x24807a488e9c8f29711e52d2366d8410f708b59b91002921976e410f728507e1043dd17313d4062ea7ec5f4fb6291c189438312c7aac88f07319c189a3b47fe706254ea9699c18973925b070624cdda199b32e835844a0f2d841e1811a01dc34149666c268cb85b98b09f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g786 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (79, 0xc701858e02c0882f76380a6220bf0441718882d6629ceac539cd848dfb018bc60317abf6171443d2aec07e510e1cbc1b01443c32ec07c5cadb0b704696812a2cd9e4410f8e8b59b5100301c17cd410f908b59c9667361e0e61599cd4705f38e0be7a087c95887e28b59c4ea967abf0e757e1caadc488fd8bfa887a3510f48a913d9520f52aa5dc510f08a21e15520f41c1855535c3094615128c2d2957d652afaa7517a144374a8874b50a8929f6768e0c2b1c18583d564c7839a4e0c2fa74b684dcbc2981684e0c2ba6116b3aa5a0706164e0c2f25f3073665c697c8792f90e25185c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g787 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g788 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1e5a703c2f430e3baca0bd1945a73231dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g789 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g790 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g791 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (32, 0x790230ca3f2194dc6bc5ac577598ce42ce5dab5cbac2de74c77ee42cd1cc13d390b3d646286e2c8ddc58eeb7af05703712de6861b51f83712aa6d47ded975c1aed6283cb480785ded40b99a859eb3f0b66962fad1091d9f85bb330a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g792 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0x22a3c645478e8a8ea0f745aa3f2684692ce510ed4a21db1ee8b447e4d28ed25f1a4b4a2edbf45db818c53e1176e2e314f8c5db838bb71aa55f454abe82958638a8ddd13a9822753144ea6488ddfee06e05ff4f81eab243c1ccafaa9893a5b526e5e54c0b3d0e9349308b41d52d286525e9875c1b2eb8b81b8385e8c309d1fe0d994c1733181b17cf45f65e8bec4018bd7a2fa2f45f4200c5f372f5e703716ffa7c5f9664b712ac7d54c8f85135eeeb93ddd707a30bcf4618db2eb9381b8d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g793 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x26a733cd4e6593a559322da6645b54c1d71983ae4a5617a5f592cbeb2496d992a21ea5443d5c685e77b8b40aa9779443c628878e7b8b3caa9796577174a2eff93debca55f654abec1d45e7510ddca21d4142a26c92e2e7036fc7aac94f0733beaa604e96d29b9779302d043a4d04c22d4754b3930eb942f4609168c320d10a0b994c0d8bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g794 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (93, 0x570b52ae16b55c2cda7416b56d6e1adada958974e74171a887aaa989daa21e35041ceae56d9ab0754a55f5cea2f32886ed510e9ea1512ea807622d6804400948b5a26950351e0e60a540e34a81d5041d022d6883aa59b47ca5a8f94751337e3f6245151e3e2a3a8d4ca46510ed73c043ea652222d693a89672aab31972b5cce82dea718814e31169c870c546ef9e02293a0bbe9a619d34c39a698893a0bad16b40a2003e45ad174a81a0f072f52a06fa540e4e40b6516b451d52d1a4e2db47ca60fd89051f290a3e52f47ca3e899be38b11a76adb13c046a845e750906ea12936ed5b66801d53b56db774ba0dc4aa1dd2eb4f894a7205cd3c04627417a4df2a49c61f137ca95c58a1b8b11c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g795 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g796 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (86, 0x294950a2d6a245ad88e03ed916b5861e5d370166c8b5a8516b61d292a645ad5f84b3269495622d6c245ad5d828fc61c8dfa887a845ad8ca21e2d16b592aa5d0a525508b5b1516b58e06a02bfad997d78161c8dea95865bd8d854a4a7516b52b80fc17016914a4a7d16b5222d6c8701f7a8b5ad2f150e380b4345ad468b5b1e9495222d6b3bbc7e14a4aaae8a4f5cd4a4b9a94f73430adc4a5b81449b8a944e03f11c05a55b894a70289aed5ba5c07e4380b4e702896ed5ba1dab76b80fc676add76c7809c05a654c1d9a983ad6a956ed52025aa3f1b40e2d675bb6cab9ca446ecaf3c015e6a76bcd1cd89738b02dd35e7816bcd50d79a3d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g797 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 7 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x18a0f371189462312a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g798 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g799 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x1a01d93403ac68076b1b89463712ac6e252082a380653902024703616e05c2a40611280709f)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0019
