module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1668

private def images : List Nat := [
  0x12240229f13b6f43080883aa55cecc30044652295cece1180e44ae56c68a1180c742a55de481180cb3a655d608100c45224f6d6d0100868224d7de8a0004471a0b6d6480100a63a634d606100c4442ad5cece100c454aef6d60810086742ab6de483080a442a56cece3004463a695d6d06008233a6b4c6f41100c522477d6d0000823322b4beb201a00121af2aeb200044619c95ce90100c443a6d5c6f490900229f13b6f401850711899de8a51014b32234cdc650900232333bef4bac6daa60023a6700900229f13b6b26100ab3a634d606500824522f3cecc0100aa32234cdc61180e822456de8a50082449ed3c6f41100a922076d6ce956177a8896180200082429ed3c6b21100a442a76ceceacc69bc580229e701046732898de4a0006b9a5c0232272014233a754c6cc00004532234cdc60008a11a0daa66e00806722056d64abca157a8896180200804522076ce8e002137a889618020088e3224dbc68a201965090f9560612006742a56de4a0104664ae97d60a33802442a55cecc0088c342cbabe4840806742a56de4a2004a932898d9c61008c5224fbd6060180243a655c68c0008c71a0bac9023004883acb9d184008ce22a91bb6481008a442cdacdc600804542a76cdc812004542a76cece0180463a635d6082015663a634d6060184a23ac99b6b071804642a35de48010c25322f4cef4008867220b6d6d201142332334bef4008c45224f6d6d000904619d35d6d00100ca2a233be48000c2511914ce8e000d0711834ce8a010c2532714d6ce2280cb52233be48010c25522f4cecc00886742ab6de48010d0732a34ceca010ceb32634c68a010ce65a634c68a0118e309179468abac69ab600349e56ac69bbe40352250184463a695d6d06100eb2a633c6880008e81a4b6d1020114233a754c6cc1008a44aef6d606008c454aef6d6085100cb52233be48011d03090da4eca02840232293beb26284023a693c6f40104662a917de4801048532d19d5c601182552274cece2004c342cbabe4830044742ab6de480184e61151a5e480100c5090f95606008c8232d19aeae6008675a634c68a100ca442a56cece6101671a0bac90200086732634c68a0184e22a91bb64830810732c99d1441100a442cdacdc62300ab3a634d6062018a11a17aa66e008868224d7de8a2018e309179468a0118612a8f8a6766100eb2a878c9020008e3090d9468a100c8511919d6ce10088819cb9de8c2018233a6b4c6f42018612a8f8a6760008233a6b4c68c3004e822456de8a118104114fa4ecc00082532274ce8e008c463a695d6d00104c522477d6d00104a619c99d6d000000229e33b608,
  0x8ce822456de8a008062224f6aeb0010483328b8bef2008043220b6beb20104642a4d7c6f40088c522477d6d00088a619c99d6d00080622a497b6b00008062a233be48200483328b8bef20080433a695b6b00104642a8f8cecc2019671a0bac902a4848019d7595b001048332d38be8a0080622a917b648128043224d7c6f4201d062ac79d102b3a754b09150806340041228f6aef212806232898bef21200622a917b6f20088e62a878de480088c71a0bade4812004342ab6bef200804342ab6be480104644aed7c68a0180223a695b6b02018ab3a634d6063380265a7149575120c0849ab2bef434040449af2aeb6338408556d2a676010c26522b4bef212080551f13b6f22028ab32234cdc612080549f13b6b601102549ed3c6f434a1600955795a83010275a655c68c48eabbcdc02322798ea9bc580229e7a0144b32234cdc699ef1aa5802396348eebacdc02322760144b3a634d6060088a742c9ab64600144a32234cdc6a49f78a889618023010283aa55cecc55048011d799e2c101c6822456de8a30184742a35de4810144922076d6ce12804442b369df7028041221569df20104a33acd9a63410144442a76cece5088095de93b6b0550041221769df2530041225779e34a28041221769df273004342b758d3301046532d19a6ae201cc81a4bbd10201046552ef8a66c55880652233be4855080b49e33b6080088a33ad3ab60801206732a34ceca558041224d79e34011c665a634c68a0114c11a17aa66e011cc309179468abad23ab600349e514914019d7595b002d23ab600349e50104a33ad59a62c8180275aa9595b20094823ad3ab606000c283aab4cd8462880b52233be48a2880b49e33b60802880a49e33b60802880652233be48b32758a84f41804b388064d271aeb055848011d599e2c2018eb2a878c90201848232d19aeae010d012acf9a6ac010c283aab4cecc952ef408103308a0104a342cdaa66e8380434aed58d351200485aab69df212006552f1795b203804342ad58d33010c275a6b4c68c20154119d79a62c7400434aed58d350114263a674d6d001142a32274ceceaad23bb600349e51014441a4f6d6d000046511919a6ae0008a119d59a62c018482328f8ae76010ce12a8d8a6761215601a15695f20308a11a17aa66e74080655271aef21200484aeb69df4010465328f8a6760188c1224fbaeb00388064d271aeb0010c27326b4c6f41010a91a056d6ce028041224d79e3401142652274cece2004a33acd9a63401048652eb89df263880b4d271aeb00104654aed7a6340088a33ac99b6b000080549e33b60820048652eb89df22004654aed7a634,
  0x4080433a715b6b601046442ab6bef21208062a333bef401102929ed3c6f433804122576aeb030184b3a635d6084504a01a17695f210106742a56de4a408c0855ab2bef2600c275a654c68a13806222576aeb00204a01a15695f2008c0849ab2be881200433ab35b6f00088a63ac99d60601802232714aeae942f57a88961802408c0849ab2bef40104a41a0dacece808c0755692b6f2018022322f4ae740300411a155a66e008c0821ab2beb2000c2732654c68a71802232714aeb6000c2652254be4a12804342f56be4812804322156bef233802232714aeb650880652293bef26580411a155a66e95048019d7595b048eb3badc0341a558ea9bb600349e550880732693c6f47300411a575a6b01200433a715b6b6508043224d7c6f4952f07a889618020184a442a56cece30048511919d6ce]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x1af0140b1bee04836b01c6d1008665c0332d8007889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (13, 0x12cf2f08a6c9845370c21332c0fcdc4076538035371c1907940bbc02050cb68252c4c1194fe0703ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x7f1af43f8d5c1e99990eddf487037903607521a8de50ca3938651cac3077ce17ca6d0b01b8054f00c281bf2131998)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x42333c20999d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (36, 0x1a0ed20d076786ba7c2341d991a0eb60d7a550683b78341daf19e2f90ca5a1c62a7d430460017a30289434205abfcc2ecd781286768b57f944a1ab02c62931286a98a845105422942bc94c1508a38a611484a1a7c284be71286ae89d00a04c24d0250d50126eb1089c914460938227243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x1a0e540d072147b8bd63c925518b4c00ec4ab45473463a16f11ccd780e005086f0800360406)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x9f24724d45f628f2779351ae0a094c24f930b2708ff93517d499331a421238210901108480097eb7a2ecd87257ae312593b8900ab24783a72329c70a12cc08a780244198c2182a90fb1ca07d8c0c4275bb20c1b19033d147fa71a3ec605)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0xd72d301f9b6e5b915e2d24a496600c0b0969c57800127c9049084c1c9006c25603c72ac067953d63ca601a052803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0x60996f304c871826630c132ea6a1915304ccc19d0094d2b31e688b773248719923578ce805c648d5c33708219404ecc91aba63c028314048182658cc32dc460996c2f892b17bd628bb02625c1685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (48, 0x38cc709c0663ce4c80461cae73813d59f84d60fb23fe70198d3e62fa9ee2a3cf50c3670199b3813f79c06664f295e47927a9325961992cab4f14fd8649dbd0ef20199276c0c93b761de917324ed681c0cb4da080e77849a3b419b18a0470ea1224649dbc3a22f919276bc0e046a738ac538c9a59c06624e4d22a61a79d38d03f1c0665cde4fda6e00d03682031b204c4d60b7a5c0ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x1d893a8ec4994d12f466897721d892b1fc6be8d130567f1af9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (36, 0x47538323b2aa53816249ad4d14daeb3a6b53a5338d56986cc14bafce25a11652a00f485cdb74a7adea17361d278e5092dfe648868421735e121bac48f999d42e6e223aefa51a8e4e8c83ca45a579229009513066c88c67b43a340a1863790b9b8484924d41cb44a08002d0231be809251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (86, 0x13e7a98c0dadb5ff668afa9ea57d95e4bc17735e0bd2af05e25782f48bc17885e9f4c2f05dc9782f46bb92655d2aa0ae6fa61708e509859cd4c2d792dcf4a96d9b0cb55b855aadc22d2411163b320a15d614c2cf4a616795221a02b3045c44c19da61673d4d8d68b246ab58ecc7ac300955e08b2ae3d2a568b7b2b460b1580236ab033e55819dab8f4fd5a2de44516e1568c15ab0047156066c92db8542e6c3285759554ef46a9cd2d486eb2aa16e154e9b0ca15d6342e6dfa9bd8ed0b9b1ea5d541496fca244342d0b9afc90dd6347cd3ca1737153e783485cd944641e5a916b6d21bac289833e42e6e0a8dd7510b9b24a254e9486eb3a8575894132da85cdc74f9e0123529c13c07949d4aa9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x60a6dfb0a5e91829b6ec14dc5614bd2b053711829b82c496f261de9fb05371d852f46c14dc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (56, 0x6cb90a305363d9cec76cd59e9614bc4315d719829b0ed875bd66b660b053651852f12cbc72769edc23053619a7b70ad7daf26bece6b0ef4a9ad2088d588dd69efc9b4a33b9829afcd3df94694685b356795a51a02d47214496fc9a4433b9910236d3dd3f512a68b4f7f95a519dac14d7869eff334a3421a3bf38d0807a496e9fb0536499feba8ce46b466ace7b325b859794e0ca126564fae324b7f952219dac8811c633ad4b1d19ed8c2d12c575d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x37c37a1c37834e1bd4c702cc831260b1c77a54c496f67146f2274efa53a4e0cdf0de470de0122c9ea5c0b31ec4982b6f86f33784935be1bd2de12516e8d3cb125dcdba333adc8b126d8cb6b125dc9b531bcda98df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0xea0f577516b5bd33319cb1224f1149c75a9c7af53d197fb50cf3ca60795d423ad4e357a9e8aefd4d15aae9fbc00ed1e2124cf00244558170aac0b3dcd046aefd4e9772eb3bb5d7514e9b24a74dc173d3a23b1a6055607a8eb691b7513b63a593b1d1c9c2e4848d5581e9291393dcf1e3ee7ad427341d6b965219c909a8ab03ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0xf70002410000bee1e0a07a97902f59180a9c5bad4e2d7a9c2899c6e18069ce3fef011338df4fe008d7e8983bb1a601f906d6eb69157dc9a5be86625f332c6f803615581e3bdc00a9ec0e82f5805e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x85a82e42d415e0a7345065f9f832fce43b2d3a16a0a10539a45206a8a742b161b8df50c92b17522f142d41f21435d909b76b841bb5c1dbebe0cbf310539a3458587c121d19bc0c66de0635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (61, 0x12463b18be9eec42f01a47eb8317d4cc8853cf414e68245ddf322ecc18765984834e3a21780321f5859069fbc7c2ab23e152f1f0a8f885e03c5637e2214f430539a1885e01c5637e61b8d56ea46b46bece7c7826f5a7bf20d28d466bef9034a34f233027b1301438ec296c721165a1011d1b89268765f3b4a34fa35a0a119824486e370c5f4e72217808ea46488c7ac645f4ff9992562ce45e28b283e442f0162b1bef10a79d650956c52033e260285128400888046bf41b1e2178010f004b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (23, 0x3a83871d441b10c96e3521e9f4325b85b92de4e3bd3f52187629075a9d41bcaea20914e8b43bee3689f740fd0c96e2458b78c9e173e4f0c692637536e4588b8e3549c71aa1259af0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x1288bc5)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1668
