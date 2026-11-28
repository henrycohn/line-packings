module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0329

private def images : List Nat := [
  0x15480339514b24a8808ca0a6e322608d1844a9e71b4d24081522a2f9994400a886be20888cea126d42a0692040a914f6a054718102326b71a08102a4549ae1518604c8a8a562a38c0991914d05261811229e998a8c3022453d26620402414f955237566c810065820a955e438d2c055d09a4833b14a1308034dd54c450200ce5266ca4811a288f48ced348801218f8aaa2890066229253850200ce54d2ca504c200d372d31609c401ab05a670138c0255934adb0a49027808a3c8440198aa452f71880121948aa6b1c2a974880336809a88c8a4677aa2023262ab8c85440474c556990093a154906762a8620048649ea881c2342a46c90a04c467548d82140988d0a91af4281111993255c85022233a64ab50a33880129948a6640558a9b8e34c0483008c7466ba90135522c38d2e2018aa4dc71a6024180463a915cdc081848ab4ab9b8c40094ca453390880339514b28c3100254df14d44a3008e44ead838136115538d309b2ae2012682c6e31002532334d5eda49028808a3d5b28204f011479b28a2022243ce99d1840444a79c40819d542cad950c20114e93510808c0231d34aeb1a4d84024ce58dc061153a9c6984e356100933963ac64a201e2434ee308045428d44a33a28807890d3804c22a664d5d0010c24418b9ba825100683269750061221523e4a6004e342a44cd8a0104a8d4cd921c20288c8a0efa4a69a30808894f3a98023a62ac0c8018489548f8a99030804549ed4504e3008c9c52ba99c201150a35120304674c9582142810066228f549d3ac080499ab18904019ca9c594a466e201266ac628180463a695d671ab880499ab18906011d09adb5028046445371902410066428f54804408d0555af946925100f121a76d650409e0228f1ac94403c4869c043090e5522c955d28204d0114700880331127aa00008cc8926e429afa49028808a3ce345100f121a7a464a201e2434e08c94403c4869c53618048aa8f4890a200d26468f121c60120c9d570310024328f54e2a01193155c6441b49204f011471298401a2eacd2c9d1440444879cce4080482a926c810408d5595af9094401a8c4c5e0a08ce991b04281411a13235e850904019caa4592128c0231149ba00a08cc8926e42814119d124da851a040090ca3d5355004644537190a13080351c99c4483008a7522c999820114ea491014006755136114671002432545444e200cc4524a8008e3090c82eb3,
  0xac08a93c0961840239023518b8cdf522a51025861008f8205532e6d121ea202a664a20241c8154cb9b5e0a30c29a0ab8c00e408d5595b2645d49acc54080a13080349c98d55523251025c6108117209551db3120c02298f8ca90921d5688ab3021522a4f0258610264541e04b0c29408ca3c095984e6a21590944018540199223e0a40a80332448bd488094401a4c4bea2418045320f951f16526b315020090c3009253eb10094401a0c4be6f911548812c3088071848a29b388910510153324f1214401a0c7d664030c24494ea44d22004863e2aa1a040090c93d546194400a8893e2d34942054898bc4e200cc4522a94053718152312b81a4a102a44bdb062040249477d453200cc451ea80222332849b90a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13160 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13161 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0xf5a7e109aaa08460c41eb4c60c4249060e2907837d03a1f461b12fe04147e014a3e430b22e0f5af60bac8a8083db02a1508130c7a08980803d68b81eb4760f5a3506214a830720016172e0828fd030d4f014a3e80416fe001b27)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13162 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13163 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x601bbe3010ff0296108bce7d80a5836052c22141abd0b4c03c56b622283603132cb4094c60c4a631c222c33)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13164 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 7 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x416fa330b94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13165 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13166 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2c2c3c960e3c81eb03258586a2c1c6d1ae08081eb0306023c23012631e4c0fcec54385269823a432f1ae0830c0446a5a7a922b349f145a438d7046269867d2f8741149a660a4d3327359b33826d7949a6ecdcb2966424d636236f93c15c0d7046e69867f301264149a668a4d3366765b807ac0b03d6050a4d3785269bf2934de949a6f8be1d006422e429350118088dcc047886316b430126517c6930b0b0a65c0a0d2934c1969ea44b0715c56693c2b349e9545d0ca4d3085149512782b78a07ed87448043922c72604cc92c4b8c8c466c4623312491001188cc88a43d24521ea23119b9188ccc9243fc46233823119a12487fc8c466a4521e82105229007cdc7c004a3d00321c911c0dc87e46e43f028233e1b90fa8e894d050467e3922361c911b8dc87d86e43ee3501e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13167 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13168 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (93, 0xaf54a82c1c2f2b5507450693828349d040fc9020818500c112ab2592403045020817d528332a7532c040fc982081886e52b4a5254b1b94ada8555f01eb022696f9350aabf28970e942ab009e37c84aab12a55589c1043c8966bc84eaa91161605c1eb02a966c6a4db451259b1ad2aaec20209ba2f874085428cc1eb024991ba44b3786259bc252aac52923a550410f2a40d1c52068e428347c481a3b240d1cd2068ee903474481a3a97c39f51e98328d83b03e1066a2d774d08bf5e845fb03e1067a207e3d08bf62872650422fd91ae1430d30cfc8062ad4031582018ac500c7e28063f24031fa97c39f8c8425880681541a722a01a0609e0adc7b30af1b94b39fca538fe529e3729651b94b31fca534f841a07b2c503d96288d40a5c0412825f1a4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13169 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13170 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13171 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13172 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x3350c39946af6c81f8b60b3603059aa8d2dc00c73ad162297e9a5b7b5848b7ec266ed60b352b059a757ed3f8696de15e39e32ecd481722992b7126f5a89a18a0d3452069789034bb0107b197c36dd66172ab10cd849281ca3d058d1e823a8f416a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13173 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13174 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13175 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x60b3523497225b87e30dc3f1b6d311636088fd82cd9cbf69f86b99fd3059a9d82cd3cbf69fd682fb32dc49c16a26880528db0c2c733059a3c041ec8d40a745985cb2c43364225a50d25e0c60b3382fda7d59ca7ecce53f9681f842d44d096219aece53fa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13176 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13177 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 6 39 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0xe21ba50295efb05968d82cb44d25c8a651b0233589251e632cc1659c60b2cdb0596611e6312e1218e5fb4f0afda7817ed3cebf69e66f3651b79afa96a2674b513395886662c4332d7ed3bc8f3086)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13178 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13179 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13180 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13181 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13182 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xe42f18)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13183 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13184 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 0, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x72178bbc564c9dc5030eb1835768822bac6bd5ce1614eb19b9758ce3bac6725d63398eb19d7768621ba423edd21218ed0c5473849639c24c5d635b0eb1af0758d81ad44c09d21544e70af4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13185 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 4, 0, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0x1faca2ad25c8b8998a8444ab721e7c32f22acd862b20c3159fa18ac9d0c5661862b37c2856820216eef50cc384adab41951360ca8b8fb650e7db2883f5940df6ca2304369d8107b74042de1ea1988fe58ae7eb2773ed93cdf093aef849e07b9f75ad44cc9ea1982f22748)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13186 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 4, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13187 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 4, 4, 2, 1, 0, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13188 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13189 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 4, 2, 1, 0, 0, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13190 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 1, 0, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13191 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x8b050a4582856281429140a15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13192 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13193 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x4742a2e3419cd180ce7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13194 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13195 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (42, 0x266146d421f42a10fa0d045a6a822d33260a22930510498288e4c146b3f23489e0d1a49828d266146b330a349d8d1a484238e6614633808c7988018cc400be6e1e6134169a9a0b4cccc2892661443330a239985114cc28826200572f168b90852a47800be5a4ad92a0a7894079849828da4a14f1231f42918fa0c8c7cee4214b51e0031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13196 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13197 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x1160a2e8b050b45828ae9a14314d0a2d8b0535d3c287e9e14334d0a718b052845829ba2c14ed4d0a6fa68528c5829ca3a15354b0a88a58544c742a329218414612aca3095751423723018e5180c78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13198 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 6 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13199 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0329
