module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0240

private def images : List Nat := [
  0x10086742ad5a67030048935657d233a3923595a6020403424d795752004e332714aea40190254a2f6d584009548a4ef9180450912ab5f11008c33a755a6327b6913a924009b17d26752480155ed944ea4900201146121cdace358cd4f3b4a8100024100662e717804651112ab5f1a466a79da540810ab64f3a92400800208cc8a57370046221d35b6b06094401a0faa66e9d2091acad300d090804526af68046611547c5336284023a674d6159ba091acad3000a1008c89d33755d34c080119ab0308233a695d6138d1c91acad300061118e9ad31a18407424b6953534a00121a57d5422010a93e276d44022910acda77ce914b880119ab011861220faae6012880339b34c41193923595a6000c2511919a5f530050732b3495601198454aaf4c5d49a604008cd5808a408d09d5af0090a2329389de0510c2441edacd029008a79e356008a119914ceae008ca232698be8a12004644f3ab8509180463ea95808c119d34aeb050a80232274cdc262880341f54ceae9c123595a60100a3090e6d6712018233a695d60255080339b34c44031148a35f198912200cc5d62f100c454aad7a6349c52e200466ac4031110aadaf90804322157b573008ca232334beaeacd30200466ac4a41006736b38ce917246b2b4c080a40339654d5801110674e2b6d4806184883eab980061008a4c5ed0008811a135b5e4028c2441edacc002184883dab99802441d59acad0184822a517b6a0200c2441ed5cc0001006735634a8801224f3b6b0ab61279d49200402004853ced9c2ad7c6481180450144119914ceae6be33a2046011526be34408c022ab38bd4401848681020114f3c66c836af920460114030904541f56cc04018487366b8b64f8d1023008a2014811a13ab5e02090a652713bc001180463e295808c50912abcf130082442ab6be40118888556d7c980238d0ac9634b0807526938d7002044549ed3c6802094893da78d004508ce9a6ad80004119d34adb00000961002339749c5ea200c243406111548a5ed900801224f3b570200c2552297b650a4dc60114c48cc020912aadaf8880433a936ad31200466522f4ae6610208935e55d40231112aadaf881441224f3b6b09c2ae3008a624601188a955af4c612ab8c02298918804442935b4ef018446522b4be46009cca4e292ac08111547b4f1980825228f69e3320142449e76d6002284684d356bc002091279dab8000411a134adaf,
  0x886752714ada60494243da58d48a04a8c8b9233a84c300909a6af0188812a938bda40384a64d278d080609548a4ef9008650912ab5f1010ce84aad58d3091840229357b60690048695f450086a31d382c69010cc742b258d301540672ca99b002800ce595336008a1224f3b6b07c4f49a58b2004d58ea99c1c401a691d62f628803014411a134d5af151c60114d9452012804644e99b80b1cd31730803008c11a134aeaf34240129a57d5201188ca4d698bc02411547b4f19a563ace2e61006019c2011498cda012006834ab9b8046204684d757baac4c08011a4b1290401a0f6d6601194464ea98bc045184883db59a88095191724675101463a7048ce0128c023a299b4485008c89e757090a011d13cead01282449e76ae04039949a5633c5d031002536934894c011d33a6b0a490a1008e644e68384022933ab480532928bce34cab040804629e734240121a57d1559b12e2004682c1222046746ab6890a3008e8cead0388612251ab562820c0231f49ae71a2584008ce5826c4b88011a0b0464961002339600388c9a5633c40e0308a922271ca9040804629e72014e6527138d20209c68564d5a40451848945eda808e11a154adb20089033ab34ada45028c74e0919c8051848945edad6324b080119cb64e8971002341602290233a33ab4023208aa4e2f6b080551d38246700086122517b5602014c74e0919e93625c4008d058046511949c52f800c474aad58d2051102342756bc8e04d8aa22271d2324b080119cb20148119d19d5a4030c244a2faac008a584008ce5808092991724670088e332928a5600312e2004682c000288c8b9233a0520114f3c68c40940232279d5d38d5ea200c2436af6c648118045008a119d14cead008c4552698bdb27b634408c02284e8180453693480480114f3c66c00900231e78cd64028c2441f56cc80608ce9a6ab846937a8803090d855af92046011424408033173abe558bd440184868806222135d5af8a473abd8a200c0010c2441f36ac091ce2f628803526c8a8803090f64eb151006121f48cdea200c2434136454401848782337a8803090d0088664aaf8a5640290233a349b4806184883eb35d2517a8803090d6c9f489d49200400080672ca98b28a1008c89d3371804509146be330091033ab3595aa120c0242756bd35732678954201006129934c5f481a4201149abda81280693cadac0068204aa4de56ce8e8246b2b4c0,
  0xc412a914bdb28564e3008a624749c1c60114c48c02219948bd2b98900819d59acad0104a44aad79e3281802534afaa40412910acda77ceb0718045312304e0e3008a624601188ca45697c80611152ab5e988082322157b573aca0e3008a624640304684d2babc003c5ed5204020000119d14acad010ca1228d7c66a1300484ce9abe69ac5840184a780c4129954ce2f01882552698bda25200693cadac22f3d26962c8014aa85080473227010c244aab6be2814806834abab8c0809126acafa08083424d79575]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9600 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9601 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9602 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9603 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9604 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9605 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9606 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9607 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9608 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9609 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9610 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9611 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9612 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (23, 0x26597d09592c423594f080a1c01f28710712fb00100cf06c2ec818328b05d92c815283b04d9648052e96044bb740e28430346b580b2ee8024c19806150d018ca300513460080c9c0102fb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9613 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (4, 0xba44442d30720a82f8c2800ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9614 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (6, 0x185980061688018d1903312a70080cb83102e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9615 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (19, 0x2659871057c443f592e080a1bc1f28740712f1c3100c50f42db018344c0e97b701528580e59760332d8d044bb700e28490346b54372ee601859dc352f83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9616 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (4, 0xba44402d30710a82fa42800f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9617 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9618 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9619 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9620 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (28, 0x18055486015b518057005f1fb217003405a23f41642fa82d22ba0b48b582a0beb150900c2d22bd158951054240414c8b845322e20b48aec2d22bc14403e85100f30a003ec4e233a13029a84a004512094d4471598110566443912a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9621 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (6, 0x1a52ebc660b6e190031c442f8411c59e0629111)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9622 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (30, 0x2402ef48f2cdd1f1ea4c8c65a522d81fc88155321d654c84698a20c3c7880599d1a80efc3102e51e5a6287e59531f1ea707a46e21e5a7f8761e371d5667447331811c574c7212421c8b37470916e11cd19447166111c5a246f032f1b04aa86a02e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9623 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (23, 0xa315c328c554c0615d30185a24061661018cc600634652842ef43312aa1e9a0508815c327981fc9d471a1e91b689d46e226c78dc02032f26449089765a524dea4c948a211e91c68937a9c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9624 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (52, 0x60cbf4183306060d134d68a0d355ea28d57a9934950d0c71b5f3494fd01529022d86d7cd24d052d8e8ec332d90344beb0cf8a0d2a4cbf4a62f87335ea50b62cd92d019a4cb06682fd4fd0c73a3b31cb364c87a943007780c72cd6315a4a4c22fac038a11c0e284a3006e0cbf4d050dcbe1cbc2ee90dcbb9cad28472a9ea28a933062ecbba4b869292d8b358b406682cc1a14b029022bc6e0cad284a2a9ea64a9344d298bb9ca42d90)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9625 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (58, 0x2a456d4a915522a45701136585445c6f50f4bad435f3590a8b21409c5f50871bd099661026598841950cd047cd6409c7fc8c6585405ea244165840fd67703f59303f8a418f459dc2a9ea24f159843b8a210fd71ff3f5c5f4fb692a3e12eb41f288407ca214f729063d164c0f265843c56620ee28853b4900ced24043ac9510e923f43982fa8e200fa3788ae8de22bc3788aecde22bd3908b88e422e138803cce10beb3788b586f00fb3748ce8db004536429a81c4baf0c4031c3d0b6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9626 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (6, 0x1856611725350d4566514912a01859e0352f84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9627 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9628 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9629 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (36, 0x2402b60900b7b4f0e8c53b2d7a4e4b1313634884b89abd36348a4d03bad3329424b89ab5310ed34b89ab92c01594a8096d2a02634a53049252c47494b121274d0d1e8fde9252c4b4a53045252c44494b119252c4549d342d252c4248c13512102dc47c3d311d2a944743e851a0f4e464a518709149)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9630 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (33, 0x151155b544567151154401856bd511510018563406150001853b14f4802534cf294d33ce534cf2d4a3a462842f392530972842f112530a7524339546100b510e995340f8a494c269443a64510e9992530a2494c285430fd4494c26125309950403654100d14fc044d2a0265)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9631 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (4, 0x5600ab1570faa552465152914c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9632 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (29, 0x6c110d1b048d57a45825e991197859dd5d9c93970327c5d9c9297511d158167857032765c847357032805b806116c04725b00c9d6a7248581677d6858fb599c6c1654d5b581678963626258167815f2d0d57c49b95c1595570cb995a9180)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9633 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (64, 0x6912fe9a44bfc6914ac181457461dd769814dbc6910425a4410b60515c99260b164982c1814dba68d74b9a35d3564982b9a35d3e64982c9a35d38680c295a030a467d30099c7a5a6499d019267435a9d969605d44581750d7676601e8ff45605d4c66caeb59972c365874b5925f336590e79953f8d6497cc9925f3b58d898d605d476401de98e05ea63019198b05c6620cf3587673a5a9e44987673d5f189a16064486117e756a79755f189a96064ae5d9e5e9654dc958192d1824dcb60590e981643958d89957f608358d89917c626b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9634 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (9, 0x1b346f76cd1b8db149cc6b8cec9ae33b16b18a65ab89876a62875a683d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9635 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (95, 0x1e032f9780cb69e032796d853b1df82b2771eaf5dc7ac76d85401a44b782646d6da43ee14b85bf9cf57b97685e25a030a86546d1da42c41690e86dd94af975c2a207a60194d04825c8699e721a7747a4030721a7c9955fa550c3f4dc869c2654fe39d506647541981d206984a8044da44bfb6e8e8e0992cd26910429b80e43264b32d9260af744ba199260b373d5e8db614fb730be55cc2f9c680c2999f4c036e039fdb6150c72cc1a5cb2fc272cbea1b6150b1e980293410aa5817509c869d61e90015605d4b6497cbd430fd26497cc5953f8c7181321c4074c4a804418e05eb6401de58e05e963817b16c00ec5d9e451b80e9b70ccbe9c07d726f0c1a9bc40f06f12fb1be77d55c072d1bc609c5d9e5e5654d8358192cdba2cd15c05415b80e896d8543590078a5600255b5074d5b005d16c00ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9636 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9637 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 7 94 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (95, 0x1c8497b25d961c97657985de7217c433285ddd62157ac75f0c9e599718282e0a79c849bd82e0a361383d57212732107cdc839c6b20e71b1620cf39a44b77831f349a43ee0831f2da0c7c74721271a0b829f82e0a3a0883ae81d9759a030a97e8a845eb4b7972125a604716e811c7d57c43475f0ca19c849731e995e96a76597c596057c43425817505605d4a5f0ca160371fe80dc5e5c849b06497ce9925f3c721271e004beb7fd2e15ff4b86620cf31fa2a387e8a8ddc07d735f133f9fd7cdb5fd2f957f40dd5fcc199fa2a367e5f34d7c4d04701f60df671805f10d597c328c5f1340df479c77c99601f2658c5f10d55f15f2958192c97c328b26448d899122f7b9e575ee72387b9c6c5ec33c57ad3001e665557996b79e6597c7a16419e6715b7999569e65ae179965f5e41cc078805d9e20175)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9638 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9639 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (39, 0x2312fa88dd9d0e38597c8dd9d12355d4981d6926312eee6497cb63328608c4bba22f4b868b55ef22b28608aca1c5e032858a5752a2705ec64982a5d12e80890a109cb2eee63817a1b149c787d7cee1f5f3c68d74ee2358f088169fe1f5f2d01854300632867444ce21d2e8786a45ec06150b534cf314d33cd00803b2199147)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0240
