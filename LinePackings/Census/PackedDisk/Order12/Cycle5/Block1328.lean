module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1328

private def images : List Nat := [
  0xa30808d92674d638a880b51e2449a70288ca46e919df20288cb468919df2952ef42851610066008a30a0fa22573080442a4c8d2efbcaaf2280d82046100ce512514b297638809d92685563819d61011361154ada6b838c96100201848742cd2aeb330048611d48aad330048612d27aa916008a309d4922176c902bd1e022a2730048612d48aa6e532d323809ac0c2a99d31011661150b19d3008958214c30048611d48aa7675aab848c56a040819d5101166115230048612927aa376008a309d492216a4aed440455b8c0a5ded448455c0c0b51ed448455c0c071a15008979214c61002b2a28a3cf36a040a5a2454cef1a6ae9b2c60115192040bd1e4544ed92040a59e4544ed80912301d451196ba040951e4544ed999d5008978214c7d2ed448455c0c0b808a40a14619d35008c40a5571a175091220195819d690910201557199662880b5222449e75008c40a5671a159008a40a16619d55091220196819d495aad440455b8c05008c40a5471a16a808a40a12619d69091020156719949008a40a14619d6bc0d20088fa214cbd5d3010478b148bc0ce1011361154ab8d0008979214c43c4a3025461216825d523013b284643cd21015681194626d32380bac0c24184092ae46522f81840922e4551ed4484a30214611d6448d010156711949184042a8465a2f626752380bbc0c215156010d34b1d0808c0b3aa464d2b908c083ae46552b881849d52ebac67981848d92aa3ce3b01848d12a93ce3688c0942e47552bb88c083aa464d2b1deae4b2660115199802612c8a29f105e91229871a66ea9840822e4549ed1d6ce9b12601151940ce10116611548a6d32300bab8c28a6752300bbb8c271802612c8a2a33740d200897a214cac0ce10116611528be972280d920460114cb4e8919e2fa28041190cb3a121a66cb3aa401a0b85cd20088fa214c934d0101157115644697530537100674d9622811a204692ed5838c961002646972280f92046ab004309ca92217b3004309ca9221571802612c892a91bbe552280d82046408c07c9a485aab7180261268a2ad1aaed3838c961002408c0941a475aab858ce1011361154940ce101156115671840822a454aed93e974285161006b45942280f92046808c05baa465a69700c2ac16895da5808c0ab96465a69700c284968a5da5708c0b326455229808c0732a455a69588c083aa465a69a80c27416895da5a88c08396465a69a88c07326455a29355d6010538b148726d323011a284615d54010d34b1d0454d01015671192854ce101166115271880b3262552290484a3220f2b6b67300430a0aa225784848301d451196754d0008979214c,
  0x12215301d25119665a692380bac0c233ab71011161152a5e292300b9b8c28b0809dd267556312257301d15119492880ad9e2441a7a5e2f2280d9204665a712280fa20460115430a0f6a25601152309d56a216552f1230099b8c212217018959b98a01196119155ba12952ed440455b8c0a59ed448455c0c0342b70088f9214c33af5101116115233a75008978214c92040adde4544ed9b2a92380bbc0c24095430213611d6999d6101146115030048611d68aa756d6069d9602392330048612d47aa3371002b326aa44e91aef04baa60119341a17101537119412a97010d34b1d041a1510156711927c942bd220231274095230214611d67008a30a51a21b79091001895b398a100ce512934b2374b0809da22551e7819d610114611528b0809d926755638a880bd1e2449a79008c11914b397090914301d1511968da692300bab8c2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x9651f0667ba0527530863b606675f052d4f07cc2906674505275004e864036690022f1f022f1d01af5b01af5701af5900acce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x29426028a0c327214815bbf61a53591d123e1a535a1a523f022b6c1a524026c49e2127a5022b8815bd4114270115bbf71a535607d0d8225e762543c71a52201a522109651e24f0ee00bd3021198a23402a00b0e507cc2e2255d800bd292127a715bd45022b51022b50022b53022b4f022b44022b46022b6a022b85022b84022b87201fe6201fe51f1fcf15a77b15a77a1ea5051a680d1ce0c91ba6a21d130f1d130e1a680e1ce0ef1a66f719d4841ba92e01af6a1a66f819dee419d86e1830f4173a8015ad7c15ad7a1613df01af6915b0f415b0f215b0f1142d24142d2313900a1210cd120e87101102101101118f3510112a0f87fc0e8cc60e8cc30f87f70e8cc40d90c10d90730c101c0c0fb60c10640c10a10b8f160a8b9c0a8b9b0a8a6f),
      (96, 0x44d35b2fc5f344e80f022b9347f2df00b1e544d39309652045738800bdb40864ed46725a00b1ec07cc3445736d00bdad44e88f03668e022b5a022b58022b5e022b56022b8d022b8b022b91201fed201fec1f1fd444d2433ed28c2db5a72fc6b22ec73544e6fb4362d1421c3d01af5541e6f6406e513f6652052d512cb97c3ed4fb3dcc3b3bd1e230374a3cce543bd1e038c6083a63c23a63c00527520864413a644e052d4e39c6e539c6e405274f38c61a38c61837de5e37de4137de1a35abab36cec936cec836ce72022f13022f11022f1835abaa01af5a01af5601af5834a89b34a89a34a89933a19132143932143832145c30319931a49f30319a2fcfc22fd0582ed0b52ed04a2db5a500accf00accd2cb9592cb95a2b2d3b2a16df1ba696),
      (26, 0x1ea4c81ba6984bc4bf28a0c248b1d52fc9792ecb6c4a6fd61ce0fc1ea4ff1ba69f183179173aab49322c1f208600ac902cb95c2b2d5e138ffe1210d010112c0e8cc12db5832724772db58548b166)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (59, 0x57addf57ade1550aa04d09c9512ce4510ea34d091d53ac66538e3c52884b52884c52884e52884952884d5886b94d09c757b07557b076562cee560eb655095753ac72538e4654a25d510ea04d091354a253538e44528a51528a45528a53528a47528a49528a4d528a4b528a4f528a43528a4e512d14510ee44d091c512cf8510ebb4d09c4512ce3510ea24d091b5013dd4f8e304c87e84c87e54c87ea4c87e64c87e94e86874d09c64c8b0e4c8b0c4c8b0d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x5a970e6514e9631cd95a96cb591b4866156868274d5ca0b06e9b9b66155a6dd9f2682d496c206b6b9341629b33629b2f6a9b8b66154f69cc2668274b6620a867936e6615436517516514e7641c37631e4f631e50631cd861b547603ee862ad1c61b545603edb5fab425e1b7d5d1de75d1de65e1b815d1de95d1de85e1b8b5d1dfe5d1dfd5e1b8f5d1dff5ca2985ca2945b1c005b1bf55b1bdc5b1bff5a9360591b4c591b47)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5ca29a5ca2955ca299829eb362acd06c206d7d3ae388202289422288202187475e81b55476598776598887223a6f25796f25826f25786f256c85272186e49a86e49c62acef844ad7844ad285271f844c93844c8f5fab645fb49c8451238451225fb5ae7f49467f494483993a6f193c6f19388399346f193b6f193183954f7e964d7e964c8395497e964b5ca2b25ca2af5ca2b15ca2ae6f194d6f19457e9611829eac829eab6f193e7659917f494a81ab2780d1257f494d6f25867e963d5ca01b7d23147c24417020327020337193b77a1b717baa347193b87a1b7279673273228273229978130d771ed1729bdd701610766732752a345ca0b37193bf7016097466e073228e729bdc7016116f22996f22825ca0b47193be70160a6f228e6f2278),
      (49, 0x7a2b0b7a2b0c70203a70203c96dca595ea567a2e0d7a2e0e91ade091ade175317e5ca0a06f22b794206a70204888202a702057939dfe70164d92e74768274c5ca0af9197217016458ae6de73231e8747c05ca57a8ae6d662ad1890ee728e67e762ad1b8fed0a8e67a25fab438b632a8b632968276e8b63278b632662ad1a8dcc268c674768276d8b67ef8ae6915ca2975ca293)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x9a9dbd9ab2c398970c9d8deca01f889a9da59ab2529896c9a01f959a9b3f992d6e98935daa9e8d9a9d9a9ab1f6a7c94ca9d995a12adb9896aaa01f949a9b34a82d44a7c94ba65121a5a16698933fa491a19aad1da65127a65128a5a112a491afa21d6aa230eca316f1a23d3e9abd3fa12ac8a12ac99d8e2ba01f869896869d8deea01f879a9dbb9fa7ec9e0e2998a0eb98971198970d9d8ded9c14ea9a9da39ab24c9896ca9b1cda9a9b3d992d6d98935f971839)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 7 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 6, 5, 2, 0, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 5, 2, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 6, 5, 2, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 6, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 6, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 1, 0, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 6, 5, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 6, 5, 2, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 6, 5, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1328
