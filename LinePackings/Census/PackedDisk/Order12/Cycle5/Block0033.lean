module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0033

private def images : List Nat := [
  0x104ab38cca45330105533a6b4c6cc0024383569710060000f22a271a66c01055442ed3be4a0000f1224d2ae06300971224d7c68a5101165a671a6ae10097342ad5a66e200d312ad17b688011925091479e3630095122176be4a1009533ad35a62c20057332914ae6e308157220d2ae7611813732a92aef011013532293bef4100d5511938bec8008d72224d7c68a0009511a0b6be485009511a176be483081742a4f2b6b000093119d55b608008d5222176be4a1181165a692aeae100d122a8f6de48a3ee39356981006a3ee754669610029d2e271006835696009271a1758d353101165a691aeae4ac72bb606011d53005583ae9595b261011b2a671a6ae6ac74bbe460120900915232d389dea02c72ab606011c9008d722a8f8a66c5100fb52271a66c0101162a671a6ae0100f552271a66c308178224d2aeae11815442ed2be4a30817742ab2a66c028911228f6de4630817442ad2ae6e1181583aeb2b6481181375aab2b60831013732a91aef011013532d13be8811011552ef3b648008d522a577a62c100955225779e2c10093442d569dea0094f01a4daa604052666100253e291181343aab2b6f03081563a6b2a6361101742a4f3b6b012015819cb2b6f21281541a0d2bef20189112a8f6de4801053619cb4c6f400891332695d6ce010555220d3bef23004f921a55d6d0008d3232297de8a04aa753e2961002838143090d2aef20185722a4f4c68c010553220d5cece010575224f3c68c0008f1224d5d606b4aa3835697100600013119cb2b6085099501209bbe46bd1e393569810060189312ad17b6881290f01a4dbd604010d71224d7c68a22813b322919df40105571a0d5a6763024d121e58d6ca010d7742ab1a66c010d563a6b1a6360114f1224dbd6064ac6ebd60401a4d00953011c9ab6063004f951a55a6f051013b322919df40119511a0bbbe48b51e75466961002008d5232698beca02c6eaa60401a4d011511228f6de467401422ad338d2cb55c28100693569756c281006935690285523ad349e2c008d523a6b4c6cc2015165a671a6ae01857232914ae6e01057342ad5a66e03894309126aef00089333aa95b6f02014f1224dbd606201511228f6de460105554aef3a62c756e66100254669100cf522d19d58401153119d5bb608100cf552f19a58461015b3a6919e2a008d322ad17b688000911228f6ae460101563a6919e2ab55c661002546692281563a6919e36008d3232d14be8a0289511a176be48900cd852eb1a5c42381462ad138d330089333ad55b608010135322919df400897332914ae6e001e39356981006000132322919dea000038356971006,
  0x10ce4094cace364d4736aeee200d09dc715a6ac200ce010cc409569c5f404ce97c68c2004a919105080465eafaa4736aeee200d0201ca8184895db5acce97c6cc2004a2018a7184885eb301a049204aa5ded0090a8180474ead001c481848955ab2014e408d0addb29d4715a6ec200ce001c66100254a29000715a66c200ce0104cb40ce9a575008c861154bbe330088871a12bb57500886b3148a3e330104ea29969a4f1509888100693ef550ac871006836b32018ea204692ef10104c819d69a57510106a288cb4e2f20186a284895df10004aa388c89d3300046a308e9ad310100a9b99489c6930090b2848a35f3100cab388ca4533100c8b308aa3e3310088b38d0ab573000c49204aa45ed71010b299548cf395db41ae06011c901844bca0eaa56d008c4a214cb4e2f2015471848836f30094c91804826af0008a8184893db52300ea2ad348cf12300a9bad489c690100ea299348cf12018e408d0aaef27100a81848936f5b100a71848836b3300449220eb556d0184c8208a93ef50100a71848836b3059d511a0b2b648a900a8184893db705e8f22a271a66c05e8f1224d2ae068100a91848a3db705a932322919dea1594871006836b30288c92046856ef700869b2d0aac691180861154bbe330184c9208aa45f71181051112bb5f43004e92216aacad1100a81912bbdb5100caac112bbcad510168184893db50100a8184893db5100c8aba12bb4ab011d511a175b648bd4048184893dab85c0491848a3dabb54048184893dab48ef0aadc601193202ef552271a66c85c487180464eabb5448718046466b0128f1224d5de06054048184893dab05448718046466bad8048184893dabbc00491848a3dab202d35322919df4bc0487180464eabadc48718046466b8580491848a3dab0400491848a3dab050048184893dab01046a214cb4e2f000048184893dabb01d511a0b2b648b0eb25b606011c9b828f22a271a66cb828f1224d2ae06b1eae9a58400951b82932322919dea00886a314895df110146a308eb4d310088692910b55af0104c92154bc4ef1200a81a54bbcad2014c92046856ef0104a71994bc533011829d9c6855693008ea284895db13004ea288cb4d31011c29d98aa44e9100c8a308a95df110088a30ceb4d71000469288ca452f5090c91804856ef5080c91914bc4af018449220eb556d2018a8184893ef501a04a204ab4ded010cc9204aa45f70104c820ceb4d75100c89d9d0ab4ab]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x788b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x160cf6160d56153ab61551e714c68013f3a00f1d9812e239118bc310e10e0f1d970e0bc10d00bd0c02df0bf3990a4f440945b607612208be9f07612106ce1e05c73204012603876d02003e01000c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (59, 0x2f182f34e2890a3eae3374f33253e90a34360a3ea831628f1f74f130d03f0a342630ca7b2f18342e64aa0a3e9f2de12217bc1717aa2b2c53c92c503f2c472a2b45e62a1d9d260b8e2962400f10c4234c0629628f08bea829629228846a0c00bb276239260bc3259d9824f3a0231a7b232a7f22046f0400942141a31be68d20d5e61f74f20a4f6f1ae3671e74f308beae1d64b206ce220a4f711bd1e51c63731bd1e70a4f581ae84a194aaa184e1e17cbd1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x44997343e4b2424604316292366e8030c72a4118dd2de1214092b338bbea2c4a7b3f92482a1dae2884693e610e259d973d12ae3c84cd2141583b55e6366e811bd1d83ac5b3394680160d5b38a70738caaa37009b366da135800c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x624e0c6574f2636e816574f1636e80624e1164f399636da1624e384fd3e961c6044fc73a60e08353416d5fdbbd5e9145598d405a99885de28911982f5c19735b846a5b84695acaea5aa7a0598d56598cf6598d5b5880bd57809b564aea533a835351e555e373540aaa5351d85245b3519a7b5092ae4fcbc24e3c174d12b34c92444be4aa1198344a98dd49046f4884cd47920c46062c45133d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0x118b8e75ce3875ce0c79d3c9773bea78c16d78c1a378c158599d9d599dae764bc278ba8378bab677270776473a75ce1174c5e673124872933d5619886bcf6f6a636751cc066bb4267112446bcf4447c5b6708bc16bcf716bb4366f47326e5bbd2a0d406c80bb6d8aaa6c82df5627a06bcf586a684a51aa7f4e4bd14e2a2b69809468862c45076d52120a678665578166660665)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x7e135e7b935e7e07947d003d7c80117b87947a0011)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x7f96a77f8ad6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x800d94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x95e403909db0909dbd92198f9464029398e192199b91402e908d5e8f996f8f99758e64ee8dc6068c45f68be4ef8a923989123888055987e293840d58867245841d9e85d3e1841da48353ea82472b81c6bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x9b9d759aee81999b19981d6597f399961694)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0xae118bae117bb08d77af10e0ae118dad10b6ac914cab8ceaaa914da98efea4118aa4117aa80d7a9f00bca700bba700b9a680afa4118ca510b5a4117ca30b74a2914ca18f0fa011349f00bd9e00a69d1d6a908d529d0d519c0002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0xc70d55c60ae8c70d56c60ae9c5bc11c4061ac3008fc29d7cc29d7ec13436c14f71c09b18c09b1abf1d66bf1d5fbe3ab6be51e7bd169cbd169dbc5f90bb8d46b6bc06ba63b1b9d3ddb80aacb78df8b6bc07b5505cb10f57b4538fb34f46b202e1b203d4b10e1c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (62, 0xdeb9a4cace93909c89909cabdc1912e2f209909d9f909da5e164f1946405dc1971dbe3ebcb4d7ee06290df5f94de914b908d0b908d59cb4d8fdde4e6dc763bcb4d94dbd040da849c8e64e1d7e981d6e91b8be4ecd5a76cd42744d883d2d9048dd883d48e64e6d7d3ebd6e4058be4f1d59971d43bf1d30570d25d6187e290840d59d25d63d1f7b6843246d0dadbcf7209841d9f843252841da58355418353ebcb4dbfcace9cce17a5cd8551cc033ecb4dc5cacee1c903cbc8cdc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x824a7fe5cb138250408263ebe4bc1ae31a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0xf56cc3909b3a909b3fe16445946408dc1993dbe3bbf65cfd908c5af56fd3f4369af34e0ef34e3a8e64e5d7d3e4d6e4048be4f0d59970d43beff2850d87e144ed0aeaed0af8eeed01ef3db5f173cef0704cef31eded16b8eeeffded16c9ec53b5eb8412ea00ace9ce33e83a318250aa82646eddccc2e78034e60027)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0033
