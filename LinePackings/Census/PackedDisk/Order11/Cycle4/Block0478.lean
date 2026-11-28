module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0478

private def images : List Nat := [
  0xa89c602e6c8a4a0942af228676a04a30092826ae6c8c8101b4545e5a3c489100b819829410d019757114f1224405606601c2341446c91403c489100b8199204544abd233b413119ca23608a00115124f48ced7188014d948a9351ba695c080336808a8927a4676d0c400a2c93d49544046205571a4a88914201b2338111198a255c8909060126ea458b04152780834b0c40558a838e34c8ce200536522959a04009cca4d2b48e155cdc6011824100692a9163c04408d584d6d790146455219de82018aa41c71a6467080482292534809aa8e61c69809060120e9d56d2022aa32671a5c204914341a55b8026115034d2ea89060126ea456d1508033912829b004eaf228676a1d564d2021e2a14aa243c805c0cca48487900b8198e040c29d5a55a540408d4934af8d40f6127138d2b88dd34d1860115403d849c4e34adc08b09599c695b0c400ab37c52b12080351538b1e251804822756be808b08e99c695b8c400aac8cd2b120c0255d19adb2a090f20170332637553161804538136121538d2b7188014d948a57211006a2a2963e4d8d1477808918282331449b910120c0241d49adaaa008c40a6e340cc1009574a08580861228c9add194154780834b0c002046941656bc6b9d5c98808c3880833a50595b475193480878a840239953406b9204071990aa4ab9494023102a38d01a67172ea0334a064a91228677a04051192a24ef840c201248a3d4d91840251117a9a6742ab009b2411e78cd4da00482d4f27a9b000905019d0a91834cd4a9090f202b0331e7a454d90048280f27a9b00090563a93480878a84020955819ed44848019f454e04651cc20133544e3818402564f6a16a6008e40ab03480483aa232db243a0caa4043cd4203993480878a84aa0911201b2339c061150a9c699024243c805c0cc102067224b2b694308049ba0d42e023009574d2b6bdb3a28f101123a28046205371a156c64a3bc0448c0c119ca25608901b1928ef01123028046205371a0a8524f0106961950955e020d2c34d71ab8690118771840256126a1620288c922277d5526522020d2e301719b86901187101045520f3b660118049ba295b44e200d04524a6bc73a31310196590215791433b50f3ca8a6c00241404408d492db07808e30a346ae69950488100b719868100273254524ce2005164a8a4cd71a38690118701102356135b9a2430807d17389c485100fa327138092409f582da7,
  0x1a79560f508044d1c664c408a88812080349517d1a24100653271a3e501228603d4460088119509b6af01102341d35d5a24100682a8f93404408d5745736d5c664c408a88848e919bd8601153a9991101ea22069ac58f9008a399c20110a8d64d4484aa1811611d202046ac1656be42200d45452f68df1a313301965acccc8880f51106608049222fa2e1533a620258454012511d519da879e556c542011313d1ed9a8402244e200c854ab068182338889d60a0484661111a39493ce2fab04022d92011461560873c748a64c3008a454ce9881161148819d51026c229d01224605144638c40098a8cea9754cc988115111499991101ea220480114e3466ca8906012ac7c66b330402410fac962a00cc411f254050019ca2266ca1900129c48cd9512006728938b28c31002aa9f19a44e200c8546b26a473aae2e3008c128c0241c99d5a25180443a33ab4483008e646755c4749a5ec3008a038468110dac954038c28cda55a4133322203d444000e30a336956934002430957aa6f6d64a3c40448e151224603d4464242450c07a88c3304023912ac162700cc41234548062004c549f148906011cca466b7b63451e602246e3100262a919a44082093abced58202448c07a88c12004538d58b26c310029aa8f8a542200d464d31780861228c9ae2f00880349514bda8118049b28f8ad237566b810066d60a93c041a586abc489100b819947808c40a6b340049b990a9c695c9eaa44041a5860120614eaf6ad20238c29d60d5a4f1a3d4d9004829df2a29b0009050126c53aa71a60e310028b25452615549e020d2c3404e3017564d25]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19120 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x1521860a90c4054861c2a43121523740a91ba82c9d4c164ea20d2db00696d784c6c84204f5c0e2be1059c9a034efd41a77e80b2754059c9b02c9d481a5b620b3935069dfb02c9d54126f2a070afd0109dd0109ba0082f00021386008a7400453f00429b4021434010b24808571c022a7a011582)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19121 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1] 7 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0xd05b90605a5c302d2c160a19)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19122 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 0, 0, 0, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19123 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3dac00170ba20b85cf47158233440d1170ba04b85cdc7958b33b31491d98a4ceae50e73108622273f0dce2bce2b0486c0e2137346e1b0384cb85cc46a5aaf3440d18dce2c4c64a4c5b251a2d928c96c94f8cd03a05c2e892e1748170b9ecca36d65b24892d924418c93a0b649146123a32f3317970ba08b85d145c2e6f2d914216c8a0c661d085901da2b314f1598a90acc54e4d6f95243c59951cb30a4f5565186141987440cc3a489c423e4d6fa021a9ac92ddf2c90d12e434e4924344c1181920889d04444e7921a7239000be45e07422620c21c2af10e1578c70abc83f45131310618f07e0870adc23b264e1c2b718e15b886e716034547a1a2a3c8cc3a3c600a302f039e1693be0ac9d98564ece2937b1149bd98a4dec84c418824421a11a5670840e103c1a921d0246)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19124 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19125 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19126 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x55a5648dce2d0b64a6ca916b9518c38970ba482a467c15233c2d920316c90142a467e15233d2d9203a9c7be14e3df261233b528b5c170b95d4630e05c2e8c2e1742170b9c50443ba5661bb50aa90a7960590ab0644d6f974eb451921e19532aec01a09b419874622428ed0ab0a6931efe42ac27a6c61709adf3a4d6fa34cab12121a1f52237ae48687c24343f2655d7d2e2e3e942e74429c5724c7bfd0a713e8538a4488dec11139c8889d06444e7a20017d0e1577870abc23855e047aabc214e2b50a7146444e741c2aefa3d55e5186f8c3738b34110ef0d151d468a8e88a54781a2a3b0d151dc34136a330e9044851e0e154d470aa6887171a429c5b8bc0e7d0443be2d277b1593b2824de94126f462937bc049bd20a4def8526f7a330e8611a568a003874fe4f907d027d),
      (19, 0x170b9f0b85cac5c2e832e17382c98f6564c7b48f567258172e2b8ba550a713c444e7f1b9c59170ba44b85d16ac5ca3222738170b98cd81c328f5673)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19127 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19128 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] 7 79 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0x1521ba0a90de05486ec2a437a1523a60a91d3b555091a6a94ed1554167aa14a7867a9285d1c942e7e4f1c35a14e2e90a71548a5480661c2722951fc70aa6ccc381c429c5c824df34126f32cb0ca1640d2420881442a436c1521b50a90dc05486dc2a43721523a40a91d2a088141868338c7532e41102921561518902c285585661a61625c9879824d0e8538b65f963fa087e310440a834547d4392c60d151f90440a634547b1a2a3e0e154dd0e4c32bc337e410fc6a088155766246b9254a049be606824f06634a018169c0c0b4d8605a756c11deb40a16)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19129 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19130 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19131 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (77, 0xf232b57918dfbc8c499f6c28af633aa7b19d4bd8c951be8df2dc4fda1b9b373d8ceb1e4642af232075931bb37140b1d85bfcec2e02711714388b89de4654cf232cf7918f33c8c6c5e4622c6c0e1a5931bc2c98de5f09a18f633ab7b19d6bd8c959ec64aadf46f46fa3723714031b89f8e3736707a25b5bc8c9b1e229ccee03257616fbbb0b889d62550e802f41c2aea0e1575c70abace73a736fa36637d1acdb89f4ee43b42721da08e15755c45c1c3856d31c2b6a384d255be8d3cdf468f6e27fab713ef86e6cde0937a7049bd30a4defc341e46330ddd6d85db08d2bac4695d8d90d093f93e11fc9f0cfe4f98d7027f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19132 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19133 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x85914ec2c8a7a1243a30715f77b1a2e3d8cea1ec64a6df46f36e27e341c76960a6934f634436fa34e3713ef60a69370327888193c4c04723a02393d011c9d808e48c047256023929011ca1808e513fc6939fe34a0fc0a17)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19134 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19135 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 0, 0, 0, 0, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0x4687021ec68890e2e8e0696da468ee90164eb51927868c93d70109a922c64e51526a4898decbd8d175ec675cf634456fa34ec44b87a1c267f0c125e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19136 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 0, 0, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19137 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19138 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19139 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19140 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19141 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19142 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19143 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19144 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19145 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19146 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19147 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19148 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 0, 0, 0, 0, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19149 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 0, 0, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19150 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19151 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x426991d0cef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19152 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19153 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19154 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xb595fc5a53db5f0a0d94b1155b308bcd9845eacc22eb661172b308b75902c1284007f63124aaa9a07d78ab42924d9d5a40f9243434554d03ac216c75e2f019b14125249b4ab815ab5a60a3acc2084d0440aacb2c955340daa9a05555127a765e23520d9f9d97894ecbc42924da33b2ae3a8c165d3d78629ab1b94b1156a493685249b3e52057d471551561712d109e8284008340028192969ccd8a09678aa9f252d359d9787cecbc3a72600f2e5618972b0bcb531ae682203252d3a911d21cfcbc2d5894a93c563b92969b488e8fe765e07392ff49c97facb95cf95894a72e573d9c99994b531b158a53b310b189b14134d02ef266053f310f0b972bbb2b129565caee12d4c689507674a40af4fa02cf270f7792969dc88e8a64014d07f27b63f93db9fc9ee4fe4f711e0041),
      (96, 0xc7c2054e4ccea5a98cd2d4c69b59475d982f55587a4d6b28e2561e92d9845cd587a48ac3d229c98042b0f48d587a43443953a21ca9510e5471a35baac4a5b929699488e8d64436b38a0bcbb913fcdaca35ad651b0ac4a5ab595eccb531bb102e12ac52a0b308aa598453ecc22a566114cb308a4e182d8b0c16bd860b5fc219ae2b1296564c663252d38911d172b1295e4a5a67223a369d97824e4bfda725fef3b2ad49c9692ce4b49b04bb0eac4a5856252b609761a7266672d4c6796a6352b14a7d58a53d7c20d1c00f9ddc49716d651d9660bd8b305eb5f0845efc40e37c211cbe108d5f881d2fc40e77c211ebf10395f08476f842377a0c78bc8770ddc2946bc5dff7125c9ad3037dd20706aa681755449cb913fddc4972ed651c96b28e7b62cacdc4972adcb1e96c595c),
      (31, 0x5acafeb2612c95e2efcacc24c494b4bee44ff56b28e6b62cac5b1656ed657ed2d4c6db308bc59845c2cc22d9640b02b20581d902bfabc559eb2633092969bd78bbfab30933252d309d9789ce4c0267655cb3b2ae49c9697609760f2106c5825d82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19155 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19156 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0x6982edf544059aa2029d20d9eea87dcb50207b640b00b20582e982d174c17739726a0cb92c468ccc9f2e4c13a41afcd20da8e702dfb3815bba33326d08d3a67c2d473e17379c0a85cd853266c2a03302509940bcaca05e6e502f3004276f9726e6020bbf0084db4042761940bcb008a756502f080229fc0214b20109f480851f8042ae6021529008ac300456b0042a9a0215a5010adc80456b4022aa20215b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19157 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 7 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x17a0a30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19158 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19159 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0478
