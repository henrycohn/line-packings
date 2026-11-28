module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1363

private def images : List Nat := [
  0x834c8102567115443450302d2511d464c0e30aaa222175cc0e30aac222175c04e302d2411945b81030aac222579b00e30aaa222179b84c302d04115492991a58e023923941cbad86023127546c023053ab8c80552e232071aef235582012177a912a8093b392a644e315986011155ba1215146012134b1d615e04019499b99434d82011d7a291013d0034957a408c638c400a96821521490401955839968a993bd0e023923048ca12091a598e1514601113b31d0440ca1025671194838c810256611549bac0230d1a28486a050302d4511d3532c023853ac0c883ac0230d3a284863ac02404bac8c85c1d3ad860231278a993a58e0239236ca0bad8602392734a80121d78a88c6881681aaa23a696881781aaa23a695c1d3b5060231276981240aee22a91059e2550d12b512aa04e302d2511918081671aaa232695328023853b40c88181240aec22a8f032b0238c35de488204e302d45119304ec23388dac10a9414fbd0e0231239414fa58e023123011c811a555c1b7202f57266d58cf1202b36263758cef00a2c22aaf3cd37849cbad8602312734104009d7a2993ab8c40099792151122440198bac1d6448ca102d57119164ea02384bbc0c8010ca122cd93e911214601213b31d543cca102968119389d57a49e0121a58bd53a58e023123bbd51950e0231235518023853b40c81224034155b388c102d4436477957089d55bc9e0121a51214601213ab1d71298601115bba122013674d8b19e34201366468b19df201246121d56ae165522023053b38c83398201217a291200acc229c79a6b001246121cdaae161298601115b3a1264cc400a968214f65a602384bac0c812986012554ba17934c8102967115175660230d1b28481214601217a31d393450302b6511c9ac1cb9d86023127754c40099792151b41cb9d06023127010ca122968364f48dd7acd60341a512204019559b996011c811a8b6c2560118811a555ba1720234659433be4848dd59d960341a550986012554ba1712a4401994bc1c985c4e3027451189aba60230d1b2848101b034aaf2aee9732a02404bbc8c89360bad8602392704954309ecb22250384c22a7445a2740986012555ba171017033a492b6f40126e658c35d6082322ab500f9204689d579d1e0121a50326233895bc10a91982012917a9165326023855bc0c801aae858834cd8a142a033913b308a22a4012197ac0ce03a60230d1a284812ac023113ab8d081982012577a914122e0341559b88c01ae24488f8d14c101b23410b2be968bd53bd0e023123012e2550cf6c910101e822a513b69600946012134b1d5b40c8102546114f940c8102966114f,
  0xa809040aca619d375a60230d1a2848342c40098f921545090c202d5819d36a050302d2511d49b8c4009968215453ea8958456c0c00468233093b390a436b0958455b8c0836e8950c57a8409094601208b31d59a04e302d05119478953bd2202312773090302565091482888102d4619d37895445a2023267010ca122d09368fb4414511e61224d934c8102907115643c56a2a260119364c16512261228f93450302e8511d543cca102928119663aa02404bbc8c84b9928128a100d6a8057819aa449e5051a61220f2ae567190400ad2a29918094601274b31c98a857a21e0349a57a05492ac60119150a4401994bc1c9a0208119aeb496550a0401ab2bb9898a8166126233aa96c054922c60114f6c856a21e60115100a9643632595e74cc166122612a8f8d814511e61224d4d4136122612acf009b034aaf2aee97a056a2a26011939b016512261228f6c850302e8511d57a0ca102d28119514aa0341574b88c029e6122512b69724eea650117a0464b8166126612a91838923028c5091692888102ec71a15bc04e302a851193246eaa480f6a046055e695c4d2c50a4b8156126612ad1ac04e302c851193a20ca102d07119300a6e232b13a5778bc56a2a660118920275625d138d7743cca102d28119501146122147b6573398201216a2912654c400ad09214f2013664e8b19e2fa34c8102d0711531214601214b31d301246121d4bb60b0120234955bb50f62a6023855b40c893c56a2a2601189742a0230d3b284823a6a65811a20461224034157ab88c2013664dc71aeb0725928128a100d600a48351f05dda50128a122326d9e7450ca102d071193101f2322b12b6eb501e6122512b69783aa0230d3b2848b3d5440a4c200d081982012567a914301e812a512b696bc8c81028e61151a48c8102ce6115135582012167a912a80cfbc9a2444ab2466ca58095b8c2940c81028e61156451b095c455b8c093450302c8511d5992ae658095c0c20384c22ac644a918926ca58095b8c21494601208b31d58544e302c851193448ca1029071196848c81028e6115642a90958456b8c0644c400a967215254a8023051b38c8341c201117a31524345030254511d674cc40099682154]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (68, 0x253e23244dbd23afc222895d203d2221275d203da61dc81e1dc81b1dc81d1dc81c1fdc1b19f0c919f0c81e5a8e19f0c61dc9331c697819f0c11b429e1af3681861c117e03c19f0c71861c417e03d0930400fd4f00fe9ee16ecb309304206dbf0158fe814cfc80854c0134e03134e2f0fd4bf12d5d604539e118785103a320fd4ed0fd4d30e54e20854ee0d0f520c75f70b04de0ad0010553d4092a1008543105545607d43b06c3c2055eb1044fef030c5d02826701132901169401132a00170a0113280016c800135c00170b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (81, 0x2c68fb44ed9143cc434270c928c01441d23441d23841d23c3ed2332ad7b82ad7b32ad7b42ad7b52ad7b62ad7b73ed2312ad79a3748b44054602ad7992ad79b3f534f3d56243ed2612ad77f3ed2323d567d2ad77c2ad77d3c40a32ad77e2ad7803426eb35c6c93bd21e35c68e3426ef2c63df2c63e22c68fc3ab03739e96735c68c3859e03749723426ea055eb2055eb33621743426f135c6c831e8b235c68d3426f42c63de2c63e133b52f32218a31e93d30a6f02d3d8930a6ef2d3d8a30a6ee2d3d7d30a6ed2d3d8130a6ec2d3d822fe7352ad97b2eecfa2d3d702c696b2bc7652ba2442ad5c729e2c428c01527e2bc26e2a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x5045aa4f45af476ad74ea26a2ad7a62ad7721dc83945efe645efef05610b4d5ffd4c50bb45efe545efe345efed4bb63445ed8b2ad97e4ae4974ae4962ad96f4ae49549ecb945ed8a1dc93a48b6ce476c5445efe246661045ef6a27e32527e32445ef69)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0x77683864d25a76ee2364d24c75cfc672ef5a74ecf5732a1172ef5471e93770aac966135a6616c66f4d336f4e956f31eb52c7ac52c7ad518ad86e12b36d61216c98dd6b472a6a6e8069e29268c6046764b266197365683864d24663d23863d22a59526462718d59525c61f33a60d22e60d22a5952605f718b5952545f718d5952485ef33a5cbd1e5cbda25cbd965dbcee5cbd4e5bbd5e5bbd655ad21b5ad21c57c62e59540058712b57c630569d5a569d7e569d7c5446c955d21c52d0745446d353f12b52d07551876c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x27e7ee7ed1ec2bc7c67ed3447f3bf427e6dc7ed1e97d0a1b7c0dca7b8eb6790a4b788957790a4d7a0e46790a49788aa0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x80999b80a7ef809999341960852a1084925483c63a3ed43b8264b181d3d480999a80a7ee7f3bf2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 4, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x8cbd838bd2b28bd2b38a969a8a96988a96978a96998a969b89d1e589ba8388caea876373861a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x8e28c33ed4018ddc7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x922a1375d07e9160f290996b8f1da1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (68, 0x35c6ec244dbb23afb3228962a15d063ed2559b668ca05d789fe33a9b66679b668a1fdc1d9e78439df5331e5a8f9cf6c39b65fa1c697b9a72dc1b42a41af3671861cd1af3669973e71861d29973e396304e0fd4f20fe9ef16ecb596304c06dc04159084986f340854c1134e06134e330fd4c197f7af0453a0118787103a310fd4ef0fd4d50fe9eb0854ef0d0f540c75f90b04df0ad00016e8b1962a150854320c75ea07d43f06c3e29573b5044ff5030c6202826c941b22941d8b941b20931db6941b1a931da2931b3c931dba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xa4d282a3466ba4d27ea27204a34fa6a27201)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xa05749aeeb42ad7278ac6a8135c690385afd374ac4ab26fa2c63e039e973362173aab6e9a8418a2fe72ba96b9c2eecfca8417f2c696da7c79ca62260a5ea4c2c6969)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x45efb64ea26c45efc245efc8b0ed674d60064c50bcaf5eba45efc145efc74bb63645ed80ad72ac45ed85a353684c65311e6cd745ed7e9b661845ef6245ef5e45ef61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5dbcea75c6d1cddaafcfe9e4cef657b1644758712f58712eb1646cb547b6b547b7b547b8cddae7cdd9c1b1646dcc4ab1cc4954c05179c0512fb9d6652edc13b3dc18cb5c16b9d576b9d57763d223b9deb8b9de6fbc57bcb9d7ddb3da88b3dc0ec83d12c83d14c83d11c93034cac218c93033c83d33c70a77c60d0ebeddb9bedd99b6cf22bedd92beddb2c5c0d7b6cefec4ce71c38a5fc4cd0ec38a33c4cca7c38a32c2cc74c2cdd6c1432b922a1575d00071e8b18f1b3c8f1da2c05eebbf8d20bedbbbbd7205bc57bbb3d170627191b9d0dfb87737b3d171bb73deb3d1baba5627b3ce3b63d251b9cc36b87738b3ce3cb7f6d5b3d161b6cc14b163ba58712db3d162b6cc13b163e9b547bbb547b9b547bab547bcb4f36eb3cde9b2cae9b163ea),
      (57, 0xd75656d470b4a7c7f8d470cad84032d75655daed54d5dd89c4c77ac4c7cec2cc57c4c779d989f5d83dc8d75e8cd68d14d5dbbad47186c058adbd7228c058aebd722975cfc5922a1475cffecdd9a28f1b3b8f1da0c058acbd722763d23763d22962719762718cd3f345d3f343bc57bdbc57b962719662718ad2784db87736bb73e8bb73e4ba5626ba562563d26263d25ecddae8cdd9c275c69bd15b02d15b045dbcefd15acad15acbd0420e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x732a1075d001de53d466135c6616c8518ad665683964d280bc57ba627190dd75febb73dcba562463d252db577fdcf59b57c69c58712a57c6a3b547b557c69ddb5d2f57c6a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xe599756568a7e6d21de59998e59974e2196075d07fe464b166135b6616c7518ac3661afae38634e226f163d3fde1e8b290932c90932b661252e0d1d8dfc5b36612ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 4, 0, 7, 5, 2, 0, 1] 8 190 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x790a89790aa5788a89788aa5788a87788aa3788a8d788aaa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 7, 5, 2, 0, 1] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 4, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 8, 4, 0, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0xe8999935c6bd35c6aee8999be963ebe74a6ee8a7ef476904e749ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 8, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 4, 0, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 4, 0, 7, 5, 2, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xea933cea933d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 4, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 4, 0, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1363
