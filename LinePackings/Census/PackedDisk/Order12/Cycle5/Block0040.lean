module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0040

private def images : List Nat := [
  0x2380a9b2d489c69b566e5c0c0121a5801d511a57595a80088e41a16aadb201a0e1008c4ce8a00894419d69adb09d4715a6ec200ce2014e408d0addb20104c819d69a575000696ae6e200d0000715a66c200ce2014c408ce9d6f02280c952d148cef40a50200ce5d6cc100d051112bb5f49a4715d6cc200ce024715d66c200ce00948200d06d66e00910200ce5d66c100ca71194bc533100c861154bbe336100ea2ad348cf11008871a16ab5730100c92a9148cef00046611d49ad3110090619d6aad33201964095489df2008cea288c9a63703882ac0d2bb5691015481912795b775a004b08aa4ce390a90200ce5a6ec2280ea599348cf1500547119689d331011271a1769575000d0611d558d3300894719968a573201829b8d0b556920186a284895df1000829b8d0ab5692018a8184893ef52300ea2ad348cf12300a9bad489c692018e408d0aaef20008e408d0aadb2008c861154bbe330088871a16ab5730088692216aadaf059d511a0b2b648980828b154bbce905a55229e71a62c05e8f1224d2ae06a00828b152bbce905a932322919dea3004e92216aacad1181051112bb5f4000828b152abce9008c49b994bc52b0104c92154bc4ef0104a71994bc5330105533a6b4c6cc002607a88c8a46701055442ed3be4a001e08a88c9a467a3ee08a88c9a46795ea07a88c8a467a5de08a88c9a4671009533ad35a62c20057332914ae6e308178224d2aeae308167220d2ae7411817732692aeb00114f1224dbd6060009511a0b6be48008d72224d7c68a04aa07a88c8a46700093119d55b608008d5222176be4a30817442ad2ae6e11817652292ae6e100d122a8f6de48acac07a88c8a46761017a2a271a66e008d722a8f8a66c00915232d389dea51017a49e71a62cbcaa07a88c8a4670101562a271a66e01015549e71a62c30817742ab2a66c1181583aeb2b6481181375aab2b6087d2e08a88c9a46711011552ef3b648008d522a577a62cb51e08a88c9a46710093442d569dea051e08a88c9a4671181743a6b2b6b03081663a6b2a6341101742a4f3b6b012016819cb2b6b200897332295ce8e010565220d3beb2008d3232297de8a0008f1224d5d60622816a322919df2b56407a88c8a4679a476ac584019cb024749c584019cb51016a322919df2056407a88c8a4677de808a88c9a467a5e407a88c8a467bd6407a88c8a4672014f1224dbd60601153119d5bb60861015b3a6919e2a008d322ad17b688000911228f6ae4603e808a88c9a467b3e808a88c9a467bbe808a88c9a467010145322919df200897332914ae6e002407a88c8a467000132322919dea000007a88c8a467,
  0x122cf011519d5861215101193addc648e349d984019cbb2810611d548cf312ad1011934d5c602ad11228f2b64612993011d54de068d9409b08eaa46733a8c1008a95e08341cc1008aa5e4848e36acd84019cb011d511a175b648201965522919df233a8c1008a8de4803ad511a0b2b648322cf009519d58400a5722a8f3a62c01a1723aab1a66c1220e200ccaceca48e765d5c401a0d99d358d9840094f13148200d0bd66e98d365d5c401a0da8d335ddc401a0d12910200cebd66cb0e344cd84019cbb8e344cd84019cb98e364d584019cb3220e1008caceca1410a3008cb4eae9d5c04b08ab44e371a0c1008aacec871acc1008a9c68841acf009519d584a8e765a5c401a0da9d378cd840094f019cc1008a9c68800e745a5c401a0d01d358cd840094fb01d52326919e2a00d335d5c401a0d04dc04b08aa44e300e344cd84019cb00954711913a676201568399338d35342482004a7deac20154732d138d33a59c04b08a944e3008d0611d55a67613148200d27deb054a844080685daf2398a300488deb2040c271194bcd2b12a8c3008e4cef01228a3008c8ceee201d65326919e349d9c04b08aa44e3a2ad10090f2b646b01d45118919e32942eb01a8d2bd02702165118919e740088e91a154adb70468a7a040349a5b51c04b08a944e381ace1008c4ce8a058829b8d0ab5692400aab99699c6992ef06d0c0121e50408a91848a3db7a46ca7a040349a50304671216aad330188c409569c5f420152309106deae2018a309127deb040a8a3008c8ceee20154309127b6f00105262a9779d3112a88200d06de6e0114c408ce9d6f0aac696de6e200d0100c822a977c66c008cc411569c5f46100e552d348cf1008d6411548bdb25090c3008e9d6f081a4e1008c4d6ca01844941d6aa56d4ac736d6ce200d071010532d548cf39c4e97deac2004a50096309148bdb20090a3008c8ceae0100e5329348cf112250200ce5d6cc010d050912bb5f4008ce511969a634b4dc04b08aa44e3008d6511948a5f212912200d06deae02890408d2bb5f4800d223ad558d2c50acc3008e9a6b0b015430912795b0a3e362b50201a4b756004b08ab4ce3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0xc0cf40c0d55051d7c051d7e051d5a061e600a1b2c061db40b8bc2061e560a1b2b090bc00800bc070169051d75051d56051d55061e5f061db2061e55061db3051d570400f803876c02000c010005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x1516b6061da1061dba061da2051d8c051d66061db9061da0051d87051d88051d63051d641516eb0e16c70e170b0e16c80d16960d1671051d8a051d86051d621416930f1d921108d00f1d96110ae8061db8130f83051d60061e63061db7061e5807016d1200af0e17091109c50e16c50e16c60d169b0d16750d16a0110b0810011a0400770f1d910f1d930f1d690f1d95051d81051d5d051d5b061e62061db5061e57061db6051d5f0d169a0d16990d169d0d16740d16730d16770d169f0e170a0d1670)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x1a996b061b3c051b23061b3b051b1d051b1e0e135b0e135c199246051b21051b1c1892450f1b260f1b2a0701440e135a0e13591712520d13311000d80f1b250f1b270f1b29051b190d132c0d132b0d132d0d13300c0d5a051b15051b1716009a051b10020005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x231d89231d8b231d65231d85231d612e16922e16942e166f231d83231d7f231d5c2e1691231d8e231d90231d672d8ebc2a89c8231d942c9987201e610b982e2b19721e016c1e016a2916972916722a8ae92a88d22a8b0a29169e2880a6278078231d79231d7b231d7d231d7a2609e6231d59231d58259a7d2492b0231d77231d732212b2219243201e5e0b98331f98dc1e016b1e01681d92061c05f21b1337)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0xb8b8d3d1d843d1d803d1d823d1d5e3f1d8d3f1d8f3f1d682a96b72a96ec3e16953e16983e169c3e16763d1d783d1d743d1d763c12473b933c3a1983231b22231b20231b1f231b1b39123c2e13292e132a3889b3231b1a231b182e1328231b24370d3f231b282d9ada3680b9358a8d29132f29132e3400d7231b13231b16231b14231b12231b11231b0f33809332862b1b07673112073085f32780f92f0664)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x431340419361430770400011420004418797400010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x45199744996c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 4 12 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x4f9d5a4ec7324d93284c1d574bc6804a132d49bc05488df747836b468da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x5a4b1359ca7059ca7f5803ad574d93574dc3564dc755cf2f54cdc45383ca52bc0251196d509996)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x73166e7496197496617315ed722e726bcae6702e7c718a72702e7d6f02556e04c96d02526d02af6ce91c6a1c806ba79b6a1ca56927426800ff67048b660b0b6575f85f4e0964539d635adc5ed4ee6254ed6254bf5ed4c061d5d6603a305f4e365ed4d45d0f565c04e15b8786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 4 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x5a4b1259ca1b793a3278ce2f77ccbc76003a750028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x9f0ec89f0eeba0093da00a1f7314539f2d199eafae9d4db99cc6ed8fecec962d0a9b53368fef48865bc09a8a9880d6189a8a1e916f55961adf98d81f962cfd99695598dec8970d3480d0cd961ad7950a6794ddbd70314280d60694c4748fecee8e5e1c70314380d60a80d610936cf370372492dc89916f5b8e5d7f7037259039978feced8e5d3d7031448d82d080d0ca80d0cb7037238c0296865b77865bed8b0fde80d61a80d6168af5f6894fc788c80c8745b184545a845eb58643bf85c4a08453d8845458845eb480d0ce83db875f4d8580d605635ada823e957dd60e81f7087dd60981f7077dd60c80d60c80d61280d60e80d6097fcf237e76cc7dd6087cd4e07b05007ac67e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0xbde4b9bcde1bbbecd48b313461d5ca61d5cdbace80b86ed1bace9ab9c73bb9c73cb9c73d865ba6865c018b107a80d61b80d617a3f711b8755788c80d88c80ab77382b773938643df8644ceb6f6d0b57696b4f55080d0cfb3e7ceb2a960b14d2cb0c805af770f5f4f2a61d5cf635ae0ae473fac55d3adf822ac55d7a57822ac55d261d5d361d5d061d5d261d5d77fcf2aa3f70fac55cfabdae0aa8573a9c73fa870f65f4edd635adfa74aa8a6dde3a57825a57824a57823a45d8280d60d80d61380d60f7fcf27a3f710a271bfa171f97b051d88c808)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (92, 0xdf2130df2132e01e6fde2f09de28d7ddbe89df212cdf212ede2f0ade28d8b0c7a8ddbe8bdc143adc1431b0c7aedb2110dabcecd9f3cfd763b8d8c69cd763bad8c69db0c7bcd768d8b0c7b1d04b58d04bfdd60b2ad04d3dd04e9dd56ef8d56cbad4ef5888c7b488c7b2cd3960d3678cd367d5d02a76d031f7d268c0d268bfd1697480d0c4cf2cb5cf2cb3d02918cf2cb4ce2c9ece2c9dcc6edbcd36e9cc69b8cd309dcbaa5ecc6926cac840cbae80cba869cac83ec83eb5c83eb0c944dfc8420ba74aaaa6dde4c5efcec66d3cc5f04aa45d8380d5e680d5e380d5e580d5e47fcf28c5efd0c66d3ac7f505c67017c5f04bc402e3c30518c2852e88c7abbf837fbf837dc11b17c11b27c004e5bf8380be0291be0292)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0xe88d65e79163e79182e7915fe7917ee7ba8ce7ba85e62d30e62d31e4d183e2e08de2e09de55e13e2e09ae4b75ce3414ee34199e34150e3419be2f054e16681)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0040
