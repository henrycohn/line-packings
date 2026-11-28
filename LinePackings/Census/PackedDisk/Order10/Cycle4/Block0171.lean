module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0171

private def images : List Nat := [
  0x12880339b38a5d38204061147835f2508c02244a6100683a69508c0231f14cc52019912a5ea5098401a6e4c404618489b971128c0231e98ccc8009522be2c7c8698b006595311ae6e019a57c4ed92802414408208a93ced03c698b00659402200ce6ad3140a060124e5b586200485c9f100880331714bd920115119de850880339b34c400408ce8acad010c2439b35c60e9b0c05112300184545e71a400309107b4ab0088884d6d3bc4a011913a66e330402292f9c0ce009102b64a69e4f8a564009b09204071147338801216d9c4809298e8246779db38a5640084a3008e8a66d2014c7424919c4e200cc5a6321380664ca98a853019912a5ea34002448ad7aa02718049312b71880129b28a40e2326958cf19b14400a0879cce1008c5a6327026c2291138c483008a6be33120c0231f19ac4a3008c7c53312080339ab9c40c51002821e7339020122a935930115119de803004544677a0005118e824679440453c676a0ce408049aa2d010c244a2f6ac04820469396d12004548ef8b04a011923c52e120c0229b27c4483008c7ca2b48e717b144018cc1008a4c5f21400674cab4b106508049b22f819020126a7b60892840711879ba081018451ccc200485c26f139860124a8a40e8204061147121c60124c8ac04408ce8cd6d12080339b35c60e920406114783802448ad3a80471848941ab019020122a7b4001a5ec01965008c0229af4c448200cc5c5f20110233a2b6cdb0549e71a480010c2439ab8ca0e408049a8ed120c0231f15cc061008a4bdb08bc699b00659448200cc5ce2f010466452b9b942011913a66e12880339b34c60d9284071127010c2439ab9c402019912a5ea0104884ced5b848019d32ae2c33802448ad8a806009102b5ea011023426b6bc04309107b573200c2441ed5cc000114f19da840804548ef8b004119924c56e200c2439b35c4023008c7c52b201c6122506ae5151002721a70104674d2b6c00051002721a72004884ced5b80072040611471214401a6c8bd023008a6be33200c244a2f6ad023008a6c9f1200c2441f36ac04408cc7c66b01102331f28ac806184883a6b009860120a7a48081848929ed409860120a93c489288071991,
  0x79d509b4a810227549ed2a04014880331697c1e364a292acc06194400a487c40363e292acc00440453c676a050200ce6ad330194400a086be06920406114f13880331734c40e009102b4ea0122e30a486ade29308081969009ec202065a4523008a6bd31121860120a93c50200ce6cd69930698b806594ce51002821b38b06b9b8064144a7180493131331020122a7cc4e510069b1318b0699b80659453200ce6ad3114880331714bd428b080919c9331020126a8bcd0200485c9af121860124a7c58e1a67001965129c60124c8a5d0019932ac6950a4c20206726710114f19da86386b9c006415d3009102b4ea0122c30a4872c04930c2821cb138c0229b28a45361804829e9149860120a7a448200ce6ae3201102331f15ccce1008a4c66d81802448ad7a9a78be4a4080479e336a902011c61008c5a63248df19ada6010807315389c692018a945e71a59351002821e712880341ed9a59251002821e79b004544677a1911a66e019656446b9b806415861008a4c5f2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6840 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 3, 3, 2, 1, 0] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6841 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 3, 2, 1, 0] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6842 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 2, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6843 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6844 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 2, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6845 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6846 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6847 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 3, 3, 2, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x1030c02061a0004f80609f00013f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6848 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 2, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6849 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 2, 3, 3, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6850 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 2, 3, 3, 2, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6851 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 2, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6852 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 3, 3, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6853 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x2c09f05813f0a8730150e24241cd0442320704100e08b81a07482c0a50401140802300f87701f0f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6854 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x1f0900424d687ca870ee1561dc2b03410b8630a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6855 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x22090044121088243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6856 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x240730480e24661cd11c08a0f8484456b1c80c00909e252030003e03a4798770e8a761c0a1a3015586e75687ca891ae37a333354605828b82bc1661582b04f8561158ac2050d045e2902904c067897140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6857 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 3, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x5808c8ae10415c22e2381181f090c84d64915ac121358255bad8a40528f30f028119238143c9e28793cecd0f95144cc704944648c0a8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6858 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0xb82432e61465804fc561190682080d045c2902944c04616f0f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6859 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6860 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6861 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x5a0322b20a3d64141ac828258015eb002b8ec6002ae9d853985a762a75575be29cc2f579800af2ffd5e54eabca9c56b80e78a76cec5ffaae9d7539858762a7150eb4a9cc2e4a185a9430b128617a50c2e5253b0a4a75d495be28dd6950856aa10a213e2e8a7d1974eb9ca9d737d3a8762750cf4b12f29a1500de0702671e0358a18963a10d2573a510a74a214c5ec6c52591da431da47135a602a1cd6286a30ead34960a6915591466aa24a763015125ec6f50e0cb21c1874382ae76300d0ae249c887f3b15488541d4e444020c0cc41815281141cfc3ea1f0aaa3e154e7a3af4f475e1e90343c53d6763008e94a99c887e3893304802f0de0751b319b358a1e6b3b34d254519850f321192632324c054517b1c1),
      (26, 0xec5ff325ab4539856c626658c4cb31498061ad20386830fc1d5b012fd3b17faaba7594e6152fc9ae4a1862bc159928618250c294a1850942e4178178aed6dc5dad9eb98f596c2ea2d0192)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6862 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0xde1479bc2823785066f0a10de14ba9d0a56025d6a742914e853a9d0a61ae362cfc7693391db331d34383e6722185960fd1b3194)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6863 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x374aa963132e38686dba5533a8882751102ef681d6414bb74aaa569d7aaf30095a81a3b69eb6e954ead3af1d443f3a2953508178c626616407538b19b508418e76381c80fd38b1947062808708d5ba555ab4ebb4181087c2aa15a81937eb8d6e9550dac3c192d61b149781c3434d6728db05c0ae63cf590508d67395ac876359cdf6b219e9f15018a4bcac80e04963c0300a8dab8e9a1c21268b1be8541f1a40563458e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6864 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0xc62669d44423a8885751106ef6825680c9bd00a2579806af2a91d443fba8880793892f241d54211f39d8df7920f8f00285d4430bc00a44181127c2aacf475dbc00a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6865 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6866 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (89, 0x581960b02ae16061c2c1090581f344842e8908bc2c10285822b0b046a8908b9121040582322c01985802a6263ea4805078f81591f033cb00449600848f8118480ad4901442691974d0ba2690a8cd215e12023e24041869090c70286314e841815ce290284e24ccc596dc8698530d30c6384d746cbfe8d97fb185a40e24cb4596cf8698510d30c21e2b3418c2b831855044bf5f0d5a4529d635b419130eae222ea43c2f14b13010a8f5a1a5c83e1ac37bb9466b68692c4bc42a3cf8497030642960c8524112eb813003026001f0d63bdde25389334fe6825f8441bf08857e1109002aa6005531ada1b38932efe681df8440bf08827c3582fabad9f0d64bddac1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6867 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 8 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x24e0c949c1919383272502be4a05748c0a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6868 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 3, 3, 2, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6869 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 0, 2, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6870 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6871 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 3, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6872 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 0, 2, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x27611d4ec23b9d847d384dde6e8624b98619ba18b34637e6483e4a80e19501c528028660604cb98629690c32a039e540744a00a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6873 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 0, 2, 3, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x518906a911a352234aa4469d488d5a911a9462386a24d553973ba72e794e5cea944b9cb488496910b2d220e9ad04d2899aa402a9480612900c9d18907a20a0942028a7c58a4f8f3f98181b303032709bc5012039730bb4047de5cc2dd012049f171b3e3fc25a43fcb48809938933241d67a601cf4aa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6874 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 2, 3, 3, 2, 1, 0] 5 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x57813c5801cb5c211ab58c95640bbab810f5702267c4f94f8eaf9f1557543aee54074ca00a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6875 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 0, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6876 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 0, 0, 2, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6877 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 0, 2, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6878 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 4, 0, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x17419aeec31add067aba0cf37419ed680ca5c807358016eb002ed6005d5c48465793a8af2fe95e54cd288d9b890309432892864f5bcc474a192d6f3122de8772842a9b798949d439e7605852892bb8903546349e8c6935bcc49b6e3256ac71ecf8e2528971b40a913b02c6cf8e2a0c0d1ac81ca9d154cf8556d90d2da513316203aa7605e58719b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6879 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 4, 0, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0171
