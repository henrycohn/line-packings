module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0249

private def images : List Nat := [
  0x1522c30088549e2a49860110a83c485100664e2fa090a200cca45f294048a35e7510002204674d6dac004408cc9c57570904019948be4a856481008c51df030048955af510cc2004884eaf50944019d49c52c3384022a51ab5154c66c200c253c48718046466bab1c022ab33c50212984019d59a62a1180464e29ab84a200d0ab6697328a2004893cf1ab00454e277a04d909147c4ea201861008aa45f24404e3008c9a57561880122557c54031002449af8a8409208a7c4eda8202449af3a8806500454e277a04a1100674ea98b00430910ab57370044019d35a62c010c243a755c595849020118a3bc06009109b5ea2021240804628ef00888955ed3c5427180454ab14b05461804549e988940232914cdc6120067566b8b08670048855b251229acd840184a799c4009126d62a128c0232299d5c25180474d356c04e200cc9a63450aa0332714bd443400244aad7a882800ceacd6961131acdc4008cd5a633a3880119ab81902011547b640711949a4678aa8c51002449e7899c2011934c68a702ac22a7138d2241804551f19b0483008ca466b74a1440804628ef128c0232714d5c67204022a346c848200ceaae716090e3008ca45730110233ab35b60ca808a9c4ef4080640804545ed9018022a713bd02031440091279e202410233a6b6d40471848855ab9890022a557c586120c022a557c5824180464ab15baaf8c984008cb4c5f3a30801196993e346100232d2241006652717a84e6180455229981f19308011969201c6122156ae72a28801220d3bc04119d49adb04000022a2f3b502200488566d5b8c40184874d71a31023008a93eb161006122156cd6e01102332919adc011804549f14b080618487566b8804c3008a93d310110233251a39481008a855f261880121d0ab66b32046011509d5ec200c243a938ad8f8ae7461802414023008a84de96090a200cc8d1f2120803324fac1402204664573ab848200cc946af50088119d35d5b0010466522b9b90d7cab0408c022a2fac944018486b5f1ac9023008a9c5f451006121a2700ccacd31510046184872e71a0906011527d62c7b6558204601140110066452f928043090eaae7163e35928803090d00880332698bd4e100ccacd3151002019938a5ea210138184853db52026e3090a836ae155860110a8cea29b0c02214f8cc5461804429f114c06652297a89414d860110a7c4029b0c02214f8d05261804429f1,
  0x80ac0c242a4f6809582046639731224a200ce646a24308033a6b8d004720466522b9890a200cca49f061902011538be86741020118a956330115579da8130c81008a8d1f264e3451006121e662880121d0aca330115479da813da244ab13a88073655820460114272880332698d240ac102339656d452510067313150a8c200d072660251c61220d5cc02ac944441a778a86011517a66c00a4c200ce5a63215184019cb4c44a718046522998a84019934c5ea90a8a200ce62622430c022a127d050200ceaae6960094618488397300a4a200ce626228180454aaf4b2910115279da813e4dac1020196590208119d5595aa1308033a934c6425100665229799881008a9c5f49c404551e76a042a10066452f928d020048935f4519881008a8beb283448955e75100c328801224f8d00651002441af91982011548be4881a481008c53eb404dc61220d2ac009b8c2441a55890c3008a93e34102b04115279da08808a93ced408026100674d69899881008a7cab064c04552277a040230c243ab35c4cc408045468f9405571804531339b23451006121ec32880122127d0025100664e2978906011509d5ec8bd73a30c0120a274d860110aa44538b0c02215478a346180442a4f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9960 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x2025ca0e0f710707ba0383dd41a2cd209121105892d8243e44122424090f9304890982c49741a2cd40b125c0487c9024281812141c03002a0484df00c02fc060180060ba10304a2014479c060182010f30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9961 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9962 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (53, 0x380f851c07730e03dac6c14e6360a531a853a8c83d68641db8310f7517853e0ac81d05641822b20b71611788ac81c456417c2b207215905f8ac82d05640e62b20c015905a8ac82d85047942823c613908b8a08f1c4e423427212613908d89c849c4e42402823c813908e09c84a04e423a27212913909089c84784e425427212210853e8787e604817b2220b221085300787e9c38008c1a0b680c907485803042822aa12003c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9963 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x1b06748bc2a1ca8150e530ced2987b39403b84a01ec22720d1278589934020494150649003f23850a914339c8a18f0450c7221046e10428548214e43e0a511f05378f07cec6414b43b0031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9964 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0xbc1f405b0fa12e94a316caa50b12292560f4e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9965 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (73, 0x962f1158ad2fa4cc5a55a5048ad27ec572c6e2b963755a4e6e88361c4b17882ae061d2662d4a92af43e1a079f0d028f8611e7c308e53acb2295c745106dfaa2124a1208ab09044d848226aa00b634f9780a7cab4138bc309a82cb4b17892620ae52662da962ae34a32e024cc56cf8681a7c340e48420823da1a11a22048b1d59441b7f21d828d0e81f28428ec410d8818c2f58ee063a813a053f95db1f11278f4057c7804483b818c1d4aa2ce45526710d9f3886c19c43400de15aa6d1a713512e09a09b48d04d9c6826cf3413681a09b44d04db46826db3312e29902c38c617b0600245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9966 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x6c98b2b64c5d9cc52aed6340c6b1a05b813db5bcb546e581c171acae210afe1c08e3cd93138421473b69c4c9b2628cde5a7d6eb037a0563d10851c8da71296c98a2b591275ac8938d5506c6916179989724cc4b946625cb3312ea998975ccc4baccf2afc569416ab963d59e55f0c6317b6318bca9d65544822f69f2f0d689f8526a0b299e55f4963a0f6318bd24210451a1692ad282e1205ed3340b0d1a1e34876081650a923240d30e21ef06f0a613413669a09b28d04d966826cc58ad3a2b49f715cb1e4c4606d631842295c71448226ec460a162207ba2c6bed5a4fba240bc33c0183b0844cd80088c710f265f05771a09b74c622f263116e3188b918c45d4c622f4bc3502441adaaf0d405786a1abb026c3c01832e00d21700692710ea85b8a9f980091d6a1b36b30b04),
      (24, 0x7d09243e843ddf42450fa0fb43a87839d43e55f01ef6f00ae07b9b873d46a05e615e0f00a69320861a090f99043af07f112832077e3b8d441845782ed2f0076977fb8d6565d64ff6e858d7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9967 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9968 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9969 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9970 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9971 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x1030b968185cac042a11fe170afd0a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9972 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9973 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x10511f08288f0c14478a0a23cb05124b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9974 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9975 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (94, 0x21a5863302ef58b18c9434af9a1a58310d2c25981562cbcd44e1a5805422960a114afcbcd23e1a5879163197979a8ba7cab2e2c631524393a921c9dd04d4ca7e361b3c1b049d0581434b0aa2273c1383357889f41c5905c21a58131139df9b162b45930721a587c9f351b56940dc60a06e2c63212d31849698c8288493268170c060b0c4f977c27cab32605df1332c3f8b18cc458c64e5a630d16318b9698c9c98d4751a24992d3198931a90c842c326055992f3522979a90cbcd4765a63172b02993785c34a0b0fe4c6a44060b0d9213af48809d90e371f210efa8b260d4783afe3805311a015b56940d460a07e2c631f0d2bef86960ea88492c0c161606092d1087bcc34b0ba2273bb140a67891609c44f9f61e82dd0d2c1385001fc2429da0c3e85061f41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9976 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9977 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9978 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0x11828289a05c2d40479c0c15e206092fa706e9d342a1224585d4a39dd9b1068d202c4e8c0103450a36)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9979 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0xb206e94ccb0fa5e6a37631833b18c19538354e9c1aa34e0d52a706aa53835569c1b634e0db2b006ce53837462c82e55e1c44a706e84d8b1626c58af5e422ba706e957032826c58b35b0d4a0305875509716ac048b590bd80305795505b0aac02035416c39087c9459306ea67ed3480afb9b162acd8b14a6c58a9362c53a300344d888e690162146007e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9980 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9981 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x7c05c2dec2b6ef616fa380a84bd8533dec2a0ef014f1763345b49d3cdb4a04ad4616d6a30b5b518565a4e93ed2749d74273aba13f7dd0a0a2d461776a30bab5185c5a8c2e6d4616f6a30adb5185f5a8c2f6d461796a3078b5183bda8c1dad461056a3081b5183fda8c202d460fd693a49b49d245a4e91ee84fc76a30b4b51859da8c2c6d461656a30b0b51855dc8cf16d460eb6a3074b51839da8c1f6d460f96a307ab5183dda8c1e6d445b36a22d8b5116bda88b7ad445bb6a22dbb5116e5a88b6ad445996a22cbb51164da88b2ad445916a22c5b491fbda48fdad247eb6923f9b694145c0b076e057df6f318fb6940fda8848ad442436a2120b510955a884a6d4424f6a2128b510935a8847ad4423b6a211bb5108e5a8846ad4422f6923c8b491e3da48f1ad2479566256c),
      (19, 0x5f83682fc1a037e0d84c0870be043976fc1e4f7e0ea9c087a1e043d8afc1db37e0f58bf07bce043d87021dc37e0f677d05cb3e82d128452bd7c1a73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9982 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 7 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9983 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9984 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9985 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9986 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9987 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9988 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9989 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9990 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9991 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9992 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 0, 3, 3, 3, 1, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x18215b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9993 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9994 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9995 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9996 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9997 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9998 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9999 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0249
