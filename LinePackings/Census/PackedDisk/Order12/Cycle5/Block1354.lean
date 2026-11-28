module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1354

private def images : List Nat := [
  0x650c400a568214f01056719925c2a912014919aebc16593d51bd0e023123010ca121977ca9193d51a58e023123854c8102566114f0104c71ab25c2e90188812a167d24d1290401997ac1d3010ca122976c24f0105661a705baa910150322cf2b6b30088e332f14ceab79e56a2a220118920296545871a66e9404e302b6511890104c522747da2785c4e3027451189448ca1029671191848c8102966114f120165122eab2671024e342ad2aee901056522326d1e79360bad8602392713906012969299103086121d4bca0b0504a221f0b49a7bd44e3023251189b544e3023251189adc4e30232511890544e30232511892312e9d40bbc0c25518023853b40c8919c2011178b154b40c8102546114f00910349c55d6cc01190758c35d64803232bd4833bd4855a2023053ab8c85326023855bc0c81cdd74d560341a5531c024055bc8c85598023853ac0c81a5d59d960341a5a38c40099692151ac0c8102566114f02ace232071a6b20299023a471a6f410094532493c6ef83aa0230d3b284812ac023113ab8d01298023915bc0d2419c2012578b1543398201217a29121224034157ab88c01a424508f8d94c12204019559b99601a8a120919d98e1298601115bba128bd53a58e02312301182558d17d112142a033913b308a33982012578a91480946012d34b1d5638c400a969215181982012577a9145b613ad86023927a30c400a568214f75a60230d1a284810096531133c68f341c2011159b15601a9095c8b1a5cc920ca10296711918bd53bd0e023123ba05030274611cbb38c4009959215112146012179b1d501146121d76ca153009283a891aeed02a861220f2b6566be4bad8602412792050302b6611cb10088532933c6cf00904559d13cd95940c8102966114f00946012134b1d5040c8102546114fab60b9d860239270118811a555ba17008ca232934c6cf1009242ab13beed0360b9d06023927000503226f2b6ab14814411ecb2a271019033a492aef403232a5c833bd4803a6ca5c833c548ac04e302765118989e967aa6201189031c234095bc90a88eb34b2c60114f03a023488dbd10a8484e302b651189b404e3027451189bc04e30274511891018822a513be970404e30274511898090e302d251194551e8958456c0c071a0400997921541d5f1bc9203316533262011d7a2910429f2a58456c0c022a2cb50099b8c21220401953b399412a8601113b31d053228a58457c8c0919c8102916115613a6401917a31500326233895b410a0522233093b390a05a623388dac10a142e4019499b9945522023053b38c85326023855b40c871a4400991a215603aa23408dbc90a,
  0x5090c20296819d39090a20296719915009240ab671a0d9009040ab6619cbb809040a74619cb33ae810251611541220e302d251194342a40098f9215633a6400997821540114e30ad56a213a99c810216611529090401955b3991100d4512f34b22f3be968aa62011893be56a2a220118971013b312aa44e341a0a10293711961a6b69b2260114f332a2012177a9125d5d19d86023127619c400a968215212a86012134b1d641a0a10256711948008811a74b396d9008811a14b396d3004e612b68aa696d60b9d86023927819c810256611548090e302d45119330056612747aa296008e30af49220b40950302d4611d3018567426d2aea943c52302b66120b201d56267758cf13024da5de91acb185412309aab21e589ed2a29e40090d1a675b396401a0d44850302b6611cb740c400997a215301157a3e4919db01aef54ba66011913004fa21b69c4ab7c951bd0e0231237c951a58e023123008d7742ad2ad33122440198bac1d615e04019499b99454d8023855b40c85466023055b38c805a6e230c35d6085466023055bb8c8155c401911b3152055c23408dbc90a04ea23388dbc10a35582012177a91215986011155ba1214106011d7a299315146012134b1d70184c22a747da2964ea02384bbc0c801a0c23acb1a6740094e232b13cd37038c400995921512018ab468919df2201965468919df248e968b264019cb202d453e4919db0202d46454919df2202ca6468919df25504401a70b3989202eca454919df248ed59b96401a0d48e77ab96401a0d20157a464919dedbb45030274511c975660230d1b284893450302b6511c96ca0bad86023927754c4009979215179e968aa620118989e56a3122011cb12017919aeac16589ed59b122011cb0105671a6d5c2a958ef54ba66011910188812a517da8d48eb69b2260114f1214601213ab1d758ef3ab9260119148ef3ab2260114f71982012578a914aadd19d860231279add1bd060231279add1b506023127]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 6, 5, 2, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x11ad1503d05b12505112505211ad1613a10312505913a10912505a11ad1710073901b9a301b9a40686350f12b10e376b0d9aec0c46fa03d07c02df980bc5e20a6faf09376b080746078b0f068633058ac5008d5103d05c044b4e03d05703d05002df9c02df9f01b9a2008d4f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (62, 0x210ca9210cb0210cb3210cbf210cbd210cbe210cc61da44717a32618b4ec17a32017a32317a32718b4ed208c9017a32116a3d91f071316a3d11e0ea016a3d516a3db16a3d31da4481da4491c2b3b17a32a17a32d1c2b3d1c2b3c17a3251b8c2f17a32818b4ee1aa69217a3221481e518b4f219912d17a32b1481e61481e717a33417a33517a33318b4f117a32917a32c18b4ef18b4f017a32416a3d616a3d716a3d816a3da16a3d216a3d41481ea1481e41481e9150fb41481e8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4bdf6f4a64c13ce7bc3ead122a27703d1a723ce7b33b930149279148554c485f81485a723ce7663ce76747dfcd47df6f3eacf62a27da464a7d3a63ad45e231436ded2deb3744e977356ddf436dee2deb39425f48425f812a315a410f5119912b4036f53cd2cd3cd2e03cd2d13cd2e13cd2dd3cd2bf3cd2c03cd2ad3cd2af3fca813cd2b93cd2ab3cd2ba3eacf02a27d52a27d63d1d4c3cd29d3b92ef3a63ab35710935710f2ded4e2dedf1395974386ff135710c3571102ded512dedf52deb3f37619437619535710d36678535710634e69533acda2a314e32cc9832ad91314c9927e7502a373830ecf82f55d82ef36d2ded502dedf42c5da82bdd1a2bddf12a314d2983be2384ba28023d27e7432694e52515ff242c65240e3b2384b72204a4),
      (77, 0x3d1d485fc8523b92ee03c6ba03c68b57d4f755e0e75ed24157e9f336679b5d66233667e052acd55c271d3d1d4a5ae1073b92ed3a63af3a63ae4d71f72dedec2deb363a68c73a68c65b57cb5b5ea82deb385adea45adea733acd957d4d955e0e54d71f52ded4c3d1d4d5353293b92f11f071a1f071b59070d58c6bf57d4fa57d4fe56598155e0e854d24453531153530b1e0e931e0e941e0ea253533d1e0ea353533c52acd61e0e9f5127273d1d4f3667b73b92f03a63ac4d71f34d71f62ded4f2dedf22deb3e4e679650d5f94d73c94fe1902dedf34e53044d6f3136679a33acdb008c534cd03a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 6 39 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x85e81784b2d279273879273983400e82c54e82c54d81c53581c53480c53781c53680c5386b27dc4916d580c5607f92f77e3c627c63097749db7dc3857c630a774ffa7c63077c63067a63207654387c63087bd42832cfe132c9aa7a63217a631e6b2a62792737783e2f27e7457746e476541227e74975c64332d06a27e7576b2a617417227366dd7296446da37b6da3786da3706da3746da372711fd9711fdb711fda6da37d6da37a6da3777095c46da3766da3736da3716da37c6da3796da3756a3a816a51e26fb6586ee0a367eda66a51d56da61c6c68a46b315d68b9ae6a51c469365468d1c167eda36686e7650c0b648bce648bcc639f0e639f0d639f10619f4c619f4b619f4e629f11639f0f629f1b629f1a629f12619f4d608184608183),
      (29, 0x4916d77125097f92f98e35868e35878e35a97124ca71250771250871250a71250b71250c4916d98d67377f92f88cc3468b6f8d8851528a3ada89ed2d884dcf85e82285e82785e82887ab0587adf887adf986cbad84b2d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x9533d09533d19e2f009d2fd595300d9c08819a0f029b09749630cd9a2d2c9631b5992ef29820c0972d2595241d9622db95241e9422c738667f91c2a290eda58fbcfa93c1d392696a91c2a190eda28fb0cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0xb614ecb5ed162dec1b33ac84b46207b3680cb2681cb267fdb138b2b06c95a2efe42deb6aaf4d34af4e96af31ecaede772dea1fadd0b0ace3ccabd0b45657ad1e0e5ea2f55c2dea25a2efee50ea8f2deb742dea26a88b23aa0afaa99065a88e28a72a173cd2063eac8735713b2dea24a6e94f2dea282a3161a58998a4cc54a4ab702dea276c6da52a373d27e6bf4625f9a3cb98a2efcba2efcda16c40a0d97a6c6e4f6c6d8e9f828a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x27e6bd27e6bca2efccbef2ea8fb1b2bd5fe8bd5fea8fb1b127e6bb27e6ba27e6b9bce151bce152792d2ebb4327bb432991c334bb432891c32f6da3b56da36a6da3696a511b91c37fbae6d38fb1b46a515b6da62a6c68ca792d35b9259b90ee8491c2a890ee858fb1b390ee8290ee8390ee8618ac60b8e6ef6c6e4e6c6c21792d27b7b968)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 0, 0, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 0, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (50, 0xc1205711acd0d5206dd4202ad347c0c3a57ac0e6d611ad18d2353fd23540d124b7d0ee72cf67e7b5ed0acf67a211ad1bceab43cd1a74ccc59ccb9300b36327b36326b3632ab3632911ad1ac4276ecacc26c96747c4276db367efc0e691c3a296c3a297c3a293c3a292c3a295c3a29ac3a299c89e82c79eb3c12048c69dfec1164dc5e747c4274cc3a0afc29721c11645c0e6debf231e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 1, 0, 0, 0, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0xd89da4d89da5d8b252d796c9d61f95d89b3ed89b3fda2d6ed7935dd99e8dd89dbcd89dbdd8b2c3d7970c268decd61f88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 7, 5, 2, 0, 1] 6 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0xde09c7df2ce4df0ea3de091dddac66dd8e3cdc884adc884bdc884cdc884fdc8849dc884edc884ddb86badb86b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 7, 5, 2, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1354
