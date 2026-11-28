module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1667

private def images : List Nat := [
  0x200cc12217aae6e3008e12a978a66c10088332d38be8a2004a33ad3ab608200cc1224fbaeb00118675a634c68a610165090f956062004c342cbabe481181042a8fbcd843080883acbacd841180e8224dbd1441100e52291bb646100c444aef6aeb01008642a8f8ceccbada3abe40322250118a11a17aa66e0284c01a557962802da3abe40322250100e50911a36460100c5090f956063004484aeb6be88008c8232d19aeae000827526b49e2c0181012a8f9a58400044342ab6be4802894119d79a62c0308e309179468a60086b52234be4a6008675a634c68a7100c81a4bbd1026101671a0bac90215248019d7595b000086732634c68a0100c71a0bac9020308e1229789e6a30810732c99d1440184e22a91bb64802052232d1aadc61100a442cdacdc61008854ae77c68c00086652234be4a01048532d19d5c69de27abd40121a50008a119d59a62c03563abe403222501046552f17b6480104863ad3aae0600948011d599e2c0008c1225579e2a0004622a917b648bb563abe403222500048232919adc6001639b600321e500886532d19a6ae0104e62a878de485098801217a9e6e0104c71a0bade482018612a8f8a676000c41224f6aeb09d9958a84f41804008c4522917b6f21010622a917b6f22018e1229789e6a3009012acf9a6ac100ca23ac99b6b0100c8232d19aeae1008833acb9c68c00046232898be4a0100a63a634d6060004a23a899b6060104c342cbabe482300ab3a634d60620154119d79a62c2018e309179468a12ac8011d599e2c0114c1225779e340090622a917b6f26100eb2a878c9027101062ac79d1020184484aeb6be880008a11a0daa66e0100e62a878c902100c8511919d6ce10088819cbacecc0118e1229789e6a0094c01a5579628300448224b6bef40184c22217aae6e0100a119d59a62c15948011d599e2c0288c1225779e3470086b32634c68a11808511919d6ce0184c2224fbaeb0118104114fa4ecc3004e822456de8a1100a41a0dacece100ca442a56cece5101611a0daa66e0100a11a0daa66e100c883aa55cecc01046522917b6f20000411a0d5a66e008865328f8a67610146232898bef20088642a4d7c6f40104c522477d6d01200a91a056d6ce2014c1225779e340104a619c99d6d00118275a6b49e343008e12a8d8a6763004e22a898b6f2011c265a674aeb0100c82328f8ae76100883328b8bef20004622a497b6b05090c01a57796345080c41a457d6d0018448224b6bef42018a11a17aa66e01a041228f6aef2010cc1224fbaeb00104c3220babef2100c875a655c68c0104a33ac99b6b0000035b600321e5008c46522f4ae76,
  0x1180e44ae56c68a0309671a0bac9023100cb3a635d608038903090da4eca01850711899de8a51014b32234cdc6a100ab32234cdc6bac6daa60023a6702c6daa60023a674ac6dbd60023a676100ab3a634d6060100aa32234cdc6600825522f3a6761180e822456de8a3100c742a35de481100a922076d6ce031c411a575a6b0559820121549e6e000825322f3a6741100a442a76cece0088e3224dbc68a201965090f956063380285aa55a66c0088c342cbabe481200454ae77b6b00104892a877c6cc0104854ae77c68c01154119d79a62c4080684ae56be8a85a460119548d6eb308074d2b19e341008c5224fbd606a32d38a84f4180471006b32634c68a01006732634c68a0008c71a0bac90261006b52234be4a008ce22a91bb6483004883acbacd84011c612a978a66c1008a442cdacdc60115611a0daa66e730808552b19e762015663a634d6060184a23ac99b6b071804b42a35b6488180474ae35b6881280644ae57c68c01804742a35b6482028a119d79a62c0246bacdc02322703004a3a634ae06b3004a3a634ae06aa46bbcdc023227acc69bc580229e701046732c99c68a0006b9a5c0232270104a742c9ab6460104a63ac99d606000c2232714aeae01046652e98be4a63804b42a34ae46038808552b19e6c0000463a634ae061200684ae56be8a12004942e76aeae01048532878cece12a88011d799e2c0118612a577a634008cc2224fbaeb01008a41a0dacece0180283aa55a66c0080642a457c68c00806822456be8a122920119789dea6588074d2b19e34008ce22a898b6f2010483328b8bef2038c2232714aeb602846232898bef20088c3220babef20308074d2b19e3400804522477b6b000142011d349e2c00806442a56be4a0088a33ac99b6b000804442a76ae6e0104654ae97b6b01200485aa76ae6e50acc01a55796280104683aab4cecc201cc50911a5e460104675a6b4c68c0088684aeb6be88010ceb32634c68a010ce65a634c68a1228a01a17695f20118e309179468a6ac69bbe4035225b100ca2a233be480008e81a4b6d102bac69ab600349e50090a23ad3ab6060184475a695b6b0008c4552f17b6485100cb52233be48011d03090da4ecaa4aed7a05151006031420121549e6e0094c242c9abe462280cb52233be48008868224b6bef4010d0732a34cecaaac69bb600349e51008a41a4f6d6d06100eb2a633c68801844742a95b6f2aa473badc0341a51008891a0d5d6ce0100ca2a233be4802c69ab600349e50398411a575a6b0000d0711834ce8a008c4442af6ae760090433a715b6b6100c4442af6ae761010433a715b6b600886442ab6bef2,
  0x232c05522f38d335101663a634d6060090433ab35b6f0019c4122576aeb02004a619c99d6d02004e81a4b6de8840812819c55d6cc1180c742a55de481180cb3a655d6081100c54ae77d608100c4522917b6f2008c8511919d6ce62ac20121549e6e711808552b19e760008612a8f8a66c029820121549e6e100c4552f17b6481008684aeb6be88611c055a7138d3570082342ad5a6763080a442a56cece3080883aa55ceccb11805522f38d331100c522477d6d0100865328f8a6761008642a4d7c6f4011805522f38d330008612a4d7a634011c05327138d350080a41a056ce8e00808819c55ce8c3080875a655c68c008c82328f8ae760004433a695b6b0100c475a6d5a6343004475a695b6b0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x8634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x186ca00a5a9c0515ac01788b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x63900c273b60139dbd0a8cc785d90082d31c215199b0a201704e35782532de12997508b27704318181e8bec0ee4ef06c91c83048e0160ab20ae2930386ac025c9140e3b3c08d3e1038ed20194fa80a8e5604c6bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x53782228061a1380478997e404b1a8c20bc061231d888f4f74441558218df8105e0387d4170361eae1e538f0ea7a30700b843807a81b0e1c0d0eb504e3548341aa2190002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x1c674e01cc9180e64a438cee11b8bd28db3714649afc355f941a46858c9363c66ec76324d941926df8c9371462bac2315d63186d6d81955045e067c2e03cb16de0d0b069e45722962a8551)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x25790484e767c273b4a4964f10bb20290865c48dc7d648629009c6ac91f93988da0801164e62069f58ff90141dc9e23e99711e9df891415c015c520070d59223bdb01c767c86e412071da50329f581541000ac7d638ce9309ce4484e72ac84322441b9a408b270903a6047fd2360ee4ec1f53b60f49d107707a43c048d1dc1ea0ea12700a94fe39cb13)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0x710d61b85bc01cc9306e2ee6569a791aafc98d233b8abe42854011b15c8a41358414a608dc139d9a09c6aa01c355c0e3b464b0031290d00146dd4ca00a5a4f814327009e93584109902764b0030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0xcc2f1265cd943222f198d4100bb228c5b4aeb0f1df61872988c5b50461ca6e3048be879dbb8be08085e83ac2edcd096c9e84b81bf05b3c072d4c8a96465d4b1eb76570363)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x1fd178cf293927ec6013e893b9f249d4f6d2087a63eb3ca4f71e529b8f14fde78999b3becc819860b0ec7a98763c1a3ac6f41d1be94e6b32a6a96c43176678d275b86635ee72d12938b9c31c07670df08dc6e05512282021b41144d8074c6c03ac35de9f16c5b8cd541b06a8e1c2d4d7d1a41268d1080e67832d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x101244e84133e41c98620849450331be809250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x1223942911c7c0398f324472ad223912074e93484d0023da6051873408e6ef9461cd0a30e6891abf3e8c39a445e663228ea10867a7c8937534400a1a1c14b50c2294850407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x95dd634a7bdb218452d260aa292f245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (54, 0x1223b46911d9c5379c32447695223b3ea57209488ecd24475b948d99e911dbb488ed6a8da45d223b7a911db051b201a8a75a91ea7d6a1460150230325834053fb3ca960d0b4d2fca27b35f92c19dc9a5f934b06aba5835653ac520960d544608a1a397ca118228c8c11494e0622a397c9d0c22928c114b45e894a2845f517b32a8c11484dc228a5834f11cbe40960d464d2fc825835712c1abc99c02e4c64a4a2845792e7822960d52)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (37, 0xbf94585fcc892f852717b4e88bc5f201a469e0b7533177eb82ba0a975ca82bae00ed05e059e2f03d25bc246ada04f56a22bcb44a6159a35c2c9d6ed6395ce861144581df3abf1ab95c0752ad032d09cedd84e35700e1aa6071d995600182a0489d4e2618ab80cb5544572a403655024a0a718df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x731f603a74e3382bac6e2f4836cdbf656cf28d2340595b3d2cd845c17819db3202b995be4ec2914915c8a4b2e311595be50c2914364c8beb0a4521852296c859956148a3304114590a252139da309c6ab81c35500e3b34c7803109ce50b1b7e7c837344c5d05762e82e3120ed185228ec2914a61a4a630a45118208a4c08002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x6b1f4c3475505a58c02d1d3eb5a88bead12989aab504d0f6ee58e575a184519a177d8b44a6e5701d633e10116a7508b44a606aad433533d19a7a71ed2c60068e9f5342ef9d6894dacf8370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0x5fcb623a52bad6893dcebe4f15fccb8b439015d295d0b449e67525312916a097f35eebf935874a573ba29eadd1331ec318e16872012f849ddce77e2e6927772c90139648e13fb3d2e417884f66c7b8fd8edc5e428e149c97032732f17ca0572286df779c6f3b79b692ba16395d09fdf284308a1ab80e99ba0ae0dc83a65e377c8aee681b2a998db75c16d13cf368f019b2a7bad8e3b16b8c8735c65bd5c074eab8559)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x79f270bca5b8de394fef012757788a3bb98411db0934ec16a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x1e7c9ccfec9c979f2773c74101fb8bc6f1c72b7e6eb0bed6641f516f0f590d67cc575bd63551edc520f58d597ac6abbbc4521f1c20af7846e7ac6a9bdb8a4deb1ab0f4808f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x82091cc722a5e3915591b861a86e5373c78fae1b93dcf1e9048d23574691af623d9a3195adb8c5ea63d6c7d9eb6260f5b2467ad9293d6c931eb3b3511eccf7aceb71afc825eb3b3ef59da57aced1c5dce19eb3b38735129354d7bbe3ce18693b383316c4396ccac59b33ce03add0983ac84c1d345610120f08a2f785518a02370ee0cec77067cf4811b39a6631aab5acd51eaef5b1e61a4e3e0cc5161eb3b331369547aceb644d4f85eb3b3cf59da484c1d48ee0b3c7705c3128d518716b5c37298223b50d1064ec87b48dc389db1e54f3cf2a7a187106c43729b61896270c27ab8613f7a0925260726170be9171a4ed68cc4d6215929829e954380eb61140dc213074f08836383c22941812720a027700933e82103640e3651d8115cec0ad681406cc0418d20124a2ff8de9),
      (16, 0x870d7bc37298a23b5051064f187b202c3865c5e595d0f2caeb86e4f33fb27ba1c2d8904130b86e530bff1ae220c9deffc5f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0x24324ef20460191e4e4aef178e457d30fa97887d4bc4bea5e91f52f4afa977390ca4e030480a408c011f990e8e8c8ac7bbe95f530591d1afa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1667
