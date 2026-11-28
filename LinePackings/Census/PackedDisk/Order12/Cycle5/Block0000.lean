module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0000

private def images : List Nat := [
  0x100ca44aef2b6b022ac063a6919e3450082652f13a66e95e144080672cad0094623ad34c68c0008254aaf3a62c100c884aed2aeae008c4652f14ae6e12004952ef6ae0620154119d3bb60801048652f19adc602563acdc401a0d008065228f8cd840008a119d3ab60830048232d38be8a0114263ad349e34100ce22a978a66c1008a33ad59a62c0080654aaf8a58403080a3a6919e2a0004622a917b64840a5401191badc64d563bcdc401a0d50804452f17b64665880a3a6919e2a9d523bc584019cb73080b42a919e6a01046552f17b648010c2732d34aeb0acd23bc584019cb01046532d38be88000041224f6ae060104a33ad3ab6080008063a6919e2a01882742d55a66c1014623ad34c68c00886442d56be4a0104c552f13be482028a119d3bb6081200a952ef2b6060104a652f14cdc60118271a155a6763008e122576c68a3004e232d34c68a011c262a913a676100c822a577c68c1008833ad35c68c0114063a6919e3400046232914be4a0014411a156be480400674aab1a58450916011d3ab6065090c01215bbe4623a0062ad338d355080c452f12be460184483ad55b648201cc12291bae4601844752f35b6082018a1224fbd60601a0412ad37b68800886522577c68c010cc12a917de48008c4822576aeae00904819d55b6f22014c11a15bbe48011c062a9138d330104c33ad35d6080004433a935b6080104642a577b6b0000805322919df201048332978ae6e3004443ad35b6b01180c22215bbe4a100c463ad35a6345008264aef3a6341100a322156cece100c8742ad2ae76008c464aef4ae341100833ad35c68c00886522156bef2008c4722156ae7610088619d35c6f4201cc30912baeb023140b3a6919e340184443ad35b6b001046532914bef2231c0b2a9138d330104a332914cece00044332914ae6e000035a5c401a0d000002322919dea0184463ad35a6341008642a577b6b020046522156bef2008c4732914ae76008c443ad35b6b010088332978ae6e01844722156ae763080e411548b6f211008619d35c6f40104662a577a634010c242a577b6b040804542d569df201046442ad7de4a31002652295cece138c0855656de48100ce44aed2aeb03080475a6b4c68c1180475a6b6d60811006442ad5cece33840855654cecc010c2652297de4a12080549e76d6d05104095de74c68c1200485aad3be4a008c4652295cece3004475a6b6d6081180e44aed8d144100c475a6b4c68c0104654aef6d60801048652f15cdc600886442ad7de4a008c4442ad5cece1008833a6b8de8c00000339656a0400104654aef4c68c010c254aef6d6084080485aad3be4a,
  0x611c0b2a9138d3301882742ad5a67640a92019cbbc5842300ab52271a66e10106232d38be8a00886442ab6bef22018e11a4bbc688bca8f434ab818021008a3224f6d6d0300901228d7ceca0184483aa95b6f2100ca232914cece100c822a8f8cecc0004623a6b4c68c0100a652271a66e008c444aef6aeb010088342ad5cece000c2232914ae6e00082342ad5a66e041c4309146aef20004a232274ce8e6004a23a674d6d010106511938bef4008c48224f6aeb600904819d35b6b6001c4309126aeb00104c33a695d6d00004433a695b6b0510141220dbcdc63004483ad55b64830044752f35b6080184c22a4fbd608100c4822576aeae5100c1224fbd60610086522577c68c9a6a3bc584019cb0100a1220dacdc6100c4742d55a66c1008654ad57a62c61140b3a6919e3410086442d56be4a1594801a0dacdc40288c11a15bbe4870086b42ab1a66c0184c22a917de4811808552ef8cd841181044aed7d1443004e85aab2b6481100a44aef6d60650082a4aef3a62c03a04309146aef2510161224f6d6060100a1224f6d6068008674aeb1a6ac]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g0 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x28634010635008bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x3f888)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xb92500a8dfa0906350812510798df0692510512500418df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xc8635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x110dfa1012500f18df0ef5d10d98df029250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x179251168de9150de9141251138634120634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x1886351006340f0bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x1b86341a0635198bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x2312512292512186352092501f98df1e12501d0dfa1c18df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x240635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x26788b257889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x30924d2896892896a72f124f2e18de2d4dc22c4e132bc5c22a45c229cdc2288ad627805e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x38922737861936063335c67b34468121876e330d943285a0310741)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x3b133e39930c3b076e3a000b398746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x43bbe942472742472b41199e40999d2d4dc72c4d932c4dc33fcf2f29cdc43e83ca3dc6bd3c836b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x5d4af23fb2ad3fb2c343e4033f9db03f9dbd5a198f5c64025b98e15a199b5a19895c69155b934b5a19975997a358402558402e3f8d5e57996f57997557996357996c29cd8752f5bd5664ee55c72855c60648cb4c29cdb75445f653e4ef5292395112384f05595292095113075003c74f03614d04074e83364d040647114a29cd78450d084cdfe64be293450d584add62497245451d9e48d3e1451da44453ea4739a3451c8546c5eb451ca8446980)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x613d3e3fbd3f7696f26130ec611d6a6416f1773753768b113f8d52759af0696ef96539a0696cc16539a174052d6c014373845972808e7145e270507c6f92b16e12ad6d84006c01426b008d685f9f6539a2685f9c6539a4610d516ab76b696faf685f98671aec66376b6539a3640b0f63ccc6623a842d4dc1614e4f6000025fc6fa5e002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x84c6ab8c5f908b8d4686bc068a63b188d3dd890aac878df886bc0786bc0484c6e188d39c878df786bc0585505c84c6fa7dd4d18069817dd4e9835d67790f577f538f824f468102e18103d48069807887827f538b7e4e147dd4bc7cf5917b538b7a836b790e1c788da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x990b12989a0098a90698bc1196061a9792559605f58e1ca19527f49431e68e1c7c93a706944e938e1cab8e1c8993caa9922fad8e2fac91007a91008f900b0f8fc5eb8e1ca88e1c858d8782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x9f3c02424a70424a7f9e19969d996d2d4dc43fcd932c4f2f3fcdc329cdc79c03ca9bcb139a83ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0xb44aa93fafacb32fadb2ce933f9c893f9cabb11912b09486afb9a429cd92ae75d45664e14add67ad54e9ace981abce4f29cdc1aae91b53e4eca9a76ca52744a783d2a8048da783d4a61486a52d42a50f1f5003cea484d4a303ada0f245a25d62a1849ca0f243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x9f3c1ab5cd94425040409a792d4dc52c4ee129cdc53e83cb4263eb5003d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0000
