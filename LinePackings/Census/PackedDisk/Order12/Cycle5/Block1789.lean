module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1789

private def images : List Nat := [
  0x40489008fa298601102342ee5d5b2b455479012408cc12004519948da6e12804619d34d6f06be978a04a200d2818402228a7ddb2ab6577a04a200d0018402224a7d5b001102342ae5cdb79c55679014408cc010c243ab06dd730455479012408cc0110233a8c5c6f3b4152a900f618481208032a4c7d6d0bcdd48a04b61804ac152b900f618489d9d48a04b618041208032a8c8bef20110233aac9aef00110233a6c8aeb7ab6179a04b718041214404ae6646afbb64faa04b818040120815e6672eadab6169a04b71804abd52b901161848bb6159a04b7180454594b90137184893617aa04b71804120c02328a7c6f393d54b9011618487b657aa04b8180410248255ea89db71024825dea89db57c554b901361848036159a04b7180403d52a901161848609c404ea685d697198404ec255229046aa991871a6ee6500472856819128d0046285671912809c602ea465a691a5d66560401a4b90a06036e47552b809c605ea464d2b882ac24d2ebac67982cc2262aa3ce305e6a891871a6aea44046285671912aa5d6980878b142ba5d5980878b1427188015588b2a33702cc2266aa44e38cc0462856719147188014d88a2ad10127455e2919ded40a06036a475a6bbbd12aa84d818047020612ea895da57098604ec455229120803594eab2710110235e905c9af6594404682449e7659c40266685563338402424ab228d302f0ac9a91acaf010c2459d26c1750098455a6f3c5350104675a135a1b564d44046e2451e764d44046c2451e7120c025e0c9baab1288034d90bbaa9755840266255a273384025e0aa224d0126a65a2919df464c047285781914b026e2552c89c6bb55d3480878b1428024615da8a3cab0122a9d9e919db4bd5d3480878b142012ac9bae71a570009c685aad2ad3300a88959eb2b4f185dd5480879b1429b1c4026a685d639a5d5b900d8184a4b98404ec255227625d3a90178184a0588e989478b288a3004728568191203ad3491833c68ab3004728558191272615b900d9184a83804648d650914040469114fa22cc14806821557119604c8cb184fa291073204026a695d6301ab0b91cb1a66c038468309792154055d3480878b14215d1278091a2986bb64813e8022a27a3144046e2449e79368813ec022a270508a888d3b31c86394404ec2452279b144046c2451e71a61772e4401a8d0126aada2919ded75404640d6509120194245a8d2be3363804828579191474184026a255a677a28a146c0232676ca8813ec022a279b0047285781914ab9840266255a272026caaa2919df66cad032ea0239237d2ca1466023127ab6d032e602392364c047285681914,
  0x201934bac35d606011d5b9a0b6c90220154b890f6ca060018989012508ce1200671197ace2a01046922976be2a01046822575b5f40104891a0d5deae201568b2671a6aea3d4205a64624f158eed95606011c958eed92606011d52018a8da671a6ae12806811d7aa66c95d4205224624ef011cc4c2c35d6461280481a49bb5f4008c86c2c55d66e0114cb09117d246b4d8989014508ce50806811d74d66c500469228d2be3600948b11913ceae000468224b2b5f43004aa224f2b6f0011934bac35d606100ceaa20b2b6f27558999016508d03008c9baa91aef0acd8989016508ce1008c8aa893bef20398999014508d00008a8b2671a6ae01154b890f6ca06100ceac2eb2b6481008cb2a913be480494205224624ef04d8989014508ce0004891a0d2aeae0120e4cae35b686011d54c2e35b6467d24605d648246d58d3575e0401a4d018487aac58ceac008d26c2e55a6ae68d6985e4401a8f0388c9aac78d102040d2689057d2ca60806912175a6ae5008eab26919e36b4dc9590158184c75609590179184c7d14205a64624f1041d5491833ceca1280481a55bb5e848eb365dc401a0ba494205a24624ef0114cb09138be8601154b89117b64658ea975e0401a4d2018eada6919e2a01848a2acf8cd84bca06055647246dbc94205224624ef03a15b9a4b2b50201a12bbaab1a5840104891a176aeae01a12b91cb1a6ac00954b91913a66e2014c9da2919df400d697560401a4d0008c9aa2919df4200c2442b26dd6e200c243ab06dd73008c02326a7c535a5daf8a04a200d29d95179014408ccb548012a286bcf30015179012408ccbc55479012408cc120803328e9de2a1208032a8c8ddf22028a7da271a66c010467220b6d6f212006711938da8a3380241152bd22c010c243ad05d66c01046621d35d6f012006711959da2a01046822556ddea01046722155ddb212004619d3add70201547da271a66c48eb774d860115195d02051e4544ed10112bc2ad2adc6858489008fa2986bc0489008fa298694048a008fb29867b6978a04a200d2338402224aa5db08cd5679014408cc700c2442ad2ae761010454aef3b6b001048819d55cecc808c023aac4cd7764d5689014408ce10104542af3b67601048819d75d66c6555389016408ce0088892a8d3be36138c02326ab4535a36cf8a04a200d2100cc9baa92aef0acd5179016408ccab08012a28b3cf30368f8a04a200d2a4902059e4544edb4d5179014408ccbc902051e4544ed04d5179014408cc1008aa224f3b6f004902051e4544ed154c02322ab3d33158c02322aa3d33936977a04a200d01380661151bd24885c489008fa2986,
  0x201938aac77d102]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x8743403edb701f751809a67c03cd9200eea0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x1ae6d20d1a57c67c8ba3217a6189f6c8ad53f461de122e54e80435af0bf7c985fbe420c69cd0579aa07f9c3c5ca9b82e54dd0634e7021b18443cdf42d5e1616ae570ad53f0583bf42b544310f37a8aaea843fce160af3520ff3850a4c5240e572a0faf98144e77893ad7043cdf823c92513afe5899bc243fce2225cbc30f6cb188f29f449d65223ca64112f9307b69ec43cde221e6fe10264e87f9c4c32e6a805e9cd0cb9a907b656c3db2ba1b5dcc0eb910065cd3439bc2c1b44850d2584065cd5832e69e18595e0bc73e85810282b365e0fb5c00911fa05089a42447e41223f309d1230488fa02447ce1223e90911f30488f9423254210c24208611f03eae001c8a2e0d40e203771d817918c18d3940bede90634e302facd415e69a09f22004376381cd7600dd36405e462),
      (23, 0x100b0e87f5c583d670b1eb3898b9509c6d5f2236a3a31eb3888b950987d447e3d670f1eb3850f0cf7877b2bc3a2eb71cd43a0e279b4245f6e36af901bd7c38da8e8468d29633e45e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x46a8f02a67db12d675489a57a46a9862ae90f95319f4a71ee849b861291a85926e18c8fa08e4b5ab9252de50035328a3bb9850cee727658413d98c401a9ce00d4cf2764f013b23e4998d304dbc5926634b92d6bd891a24a4a5b42252dff926e25c01a50e48d0de23e39791aa3b48a686e4353f022694b10d4fd8841cfa4187f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (9, 0x586736006a730035338afd0c200d4da26634a95b0364998d2800d286)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 0, 2, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x3542e19ae193cd50b8869073732437e99219b8d20e6668066e32433999c3114cd0e6e66873330855e9941c50c60e3a63071c32838a9941c58c51cba5f88b82fc45b17e22d4bf15fe5f8afe2fc56e17e2b6cbf15fa5f8ada2fc3ba17e1dccbf0ee46487493243a41921c08bf0e1461080032834498c1a54c60d286486752fc33e98c1c5cbf11765f8b002fc56f17e1dd4c60d1c628ef82fc45e17e2b7cbf0eec61088a30836c1841d80c2159c610abc31473797e22e8bf15ba6107f62f061d97830fcbc18825e0c402f061f17830f4bc18785b8c2c2dc61516e30acb7185a5b8c292dc62516e3120b718925b8c1c2dc60d96e2fa4b717ce5b8be82dc5f516e2f98b7179c5b8bcc30436517e1c24bf0cf85e0c3a2dc60d16e2f2cba18105c0c002dc5e69680170b300b459804d),
      (10, 0xd80b6265072c3283941921c30c90e8e64870132437f1b0177cc90ce864866f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x1c01678e50b166f059c3803171c616d0e30c6071862e38c2cf9c61678e00b3e6f058a3782c59b41674dd0b3a6d058d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x47dbf2a246ebd1237288fb7e447dbf1a3a2955196fcc8d1deb465bf222e0bfd0e02948b82fc4380a9a2877ad103728891bae440dd7a206eb90a029487014943052aa14054d090ca484865141c3229e263c10533568299a7414cd31e263bcf131d68299af3c4c7420a66b905336e7898f4414cdb1eafe9cf57f4a7917283a8d249d468dcea34cc751a6c3a8d349eafe80f57f387abf9a3d5fcf1e466a0f22e4c751a543a8d289d46908ea34868108b83d5fc91eafe40f22e6c751a4a3a8d241d468d8ea34de751a673a8d329e26398ea34dc751a6a3a8d369d469acfd274c8095eb3fc08b9d46540fd2cfe7519533e8c661cc04b8f911d67abf863dd94c9eafe04f57f087919c93c4c729d4695cea34a4751a553a8d299dc036cea329c7692eb3a8ca89d04d88e6025873012f),
      (96, 0x4a9e5f9e4a0552d3fd475181c3a8bfc1d45fe505500e82a8044154019f4589cfa2c4c7d15c03e8af59f45994fa2cc8953ccc4b5292254f308f25064969fe53a8c0a9d45fa4ea2fd67517cb3a8c139d46084e6021673011739808a2601fbce6022c9706ef4a9e62a5a94992a79767928304a03419cc04411f6ffa8fb7f047dbf7a246f99123764891b9547dbfe23edfb91f6fda891bd6448dd523ee00d1237608fb80249207724903792481a08d1e18468f0323478211a3bda9240fd492075a4903d92481b09240cd468f0ea3478451a3c248fb7dd47dbe7a3edf391237ca891bb149208024903c92481f29240e449206a234785d1a3c0a8d1e07468ef624c29092481f69240e949207a24903592314948701544845b3a422d892116c8908b5b4845c2a422df921170e8fb7e6),
      (96, 0x3e8b339f4597d591ba27d16065586d19f457b9552a32a9151854430629c429d123798a71022448deaa9a3a05123796a58a345254cba3ee0391237bca2a99751cb14a8abf3d262c52a11bde500c7fa6874d53f2ba09cb55b4e5aaca6c4a11343a149a1ceb4d8a75a6874e5343a709a1d364d0e9ba6874d13d2bd89d98284ecc13a686a553435289a1a934d0d522686a8d3435429a1aa24d0d50272d539396a989cb54a4d8947268743d343a1a9a1d0b4d0e8626874253439d49a1a8f4d0d472686a353435349a1a994d0d4ba686a6134352c82a81a41540a20aa04cfa2c507d15c13e8ab91f457b0fa2ccc7d165e41540ca0aa0490550227d16053e8adda6488d8fa2b7e99222d4b529a9e4a05d2d3fd87518163a8bf51d45fb0ea2f987518283a8c111d460912a799296a533),
      (15, 0x2b82b695c116ab015d057872e9fa2000fd157aae07723b434a1da1c71561c347d15f0554a8b9f45951552a22ad93a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (9, 0xb70c375b03cc2d60245696cd0b3188e595b34248fb2d42311cb1000d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x7560a932783a5c8e2daed59b87631a130b51b9d6c10ceac1675f2c1f24c2e59d3b778e8816073b1f4391c4b1bb9612e6c9ae72e34fb91c4a51d154ce3e3e871318c3851a7dc00a82da047e70029fb7e0b6d8ec630de49ae6ed3e3b712c25b84f8edb047e6d023ea182a99b205b6c45f026b7ab73204615aac13ed2756f6ab03b3117bdd9bea8ac3112f6ab0433638779afb370c45efc6b7ab63204599aac11ed2756d6ab0333117bb1a9e402ba0d2169adde349d3f99c833ad158456720b3b4374c99c82a4ccf56e65b8b533dd3f99ccd10cdf54465b8b6b33d5b196e2ceca5d32652e9b32783ad83ea88c83a9863b1ab31987798aafb4c46ea7616f65b0ce63d85b07cc1f54560319c2ff61157fb08cbe5ecb5f2a372f442f97a637ebc72015de93f2e87519720a4cb80160),
      (48, 0x7d88c2becea61f622ccf3b1bf7d4897beae63df31a42f83e8e7238993b18c09ef7d1ca3978d7bd9fea4c5e35e2c604a0190c792f813d9c5b9ebc1d6f5e0e9792f7e3d3886de7217ca38b96792f7bbc58d0de4dd4ef16342792f763c58cfdc8e2dce4716a75b03b3b18d0dd8c670f0d7da77f10db91c59dd6c0ccec633f77293f3ab9a21a2b08cd0dd3675b04fbab0675c4c6aceb608f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x200984affc9fe7f6612bdf3d31fa93fcfc0033)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1789
