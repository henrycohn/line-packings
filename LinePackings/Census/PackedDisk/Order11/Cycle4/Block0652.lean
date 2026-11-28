module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0652

private def images : List Nat := [
  0x10c2729898d2424008683973ab4043098a925f5800823218a7ca91aba715b0c81009474e2b61902010002014241db0710024194c8d24f0104654a0dabd20100c874152694482020ea9db3580861394c4ce91009843220b9d5f3ac56e69880120ce1020ca95734890402a123bead2028a608c9742402204a648f1a3a159adcd31002430061508a4c64f851736b8c810080608c4a29f28a4061020c71573482135b9a62004800144608c974242038c8229b2a46938adcd3100243846055102b64a71840832a55cd2202888339b3a440030984526327ce8b8b5c640804008c0722056c9403080e64cab8a6135d5ae3204021014628483be5033802642a99aca2700c8ac152694115cdae320402090023a155cda76cd757c0c810080218525412fab6b15cdae3204020086131524c6af0104653991a4d2402a8261a50726905cdae320402000450986941c91200482a4dabcf38556e69880122b09adcd31002452135b9a620048041736b8c81009582e6d71902012b19adcd310024100ca0948849e79d22b734c400902019c442a34936935c5ae32040200023118a7ca290104862a4ea44f1acd6e69880120119adcd3100244eab8b5c6408040088c41a0facd601114643a349b4135c5ae32040202715b9a62004800080509077c1a0208ca649f58a4801194c93eb14800b8b5c64080400000209076b96022848648f1a39d49456c32040208c0638885c25404dd15b0c8100820188863973a45d1a4d6c320402008a11a4c4c68f0100a608c9742537d22b619020128e9456c3204022880650483be50a3a335b0c810080010465313193dd1a4d8b3100240986038885c254008cc2515093d22200c863a149ac041190c55612780861310a7ca1512080519cd9d2357466c598801200e8cd8b31002445d3ab16620048a3a3362cc40090241810229b2a3c04309885469278082329cc95229000041290e834e241010339b59ac044094663e54880023118a849e9010c25220facda40090c549d489c041194c942af49006129107d66d011429198fa4520309847229282c040284c34a0e4814460a88849e7011426224ea44e09ba2c598801223474d8b310024524e8b16620048951d162cc4009148ba6c59880121f3a458b3100240004128cc7ca29008c4621d1a4d640284c449d489e8f9c58b3100240000008885b9a7000005b0c810080208d2629c885404309c854592a8088140cc7aa54,
  0x1584d6d71902010d00090e9157560044619105ceaf0104662a497d6024008a848edab8041214c91e34742935b5c6408043008c7090b84a800114c1192e848c0121c462e34908067208a6ca911008a419cd9d2209c56d7190201213aadae32040200c25120e4cead011c6131548cd20208ce53131a4804129867267480002428043b1d000004509076c1c001046639699c48c03aaa98cf140086129cc8a67553040251c93ce240298e1193095048500d47b4b1988088188c5ce8f008867220b6d64031048741abaceb28bd0a134c020086129917a67550994400c57ca0402a8c1192e84a928bd0a134c02100c718485ca910118a138d49412812a92018ad83980251c2325709004a920062b60e01844641c95d6400118e1192b848c0141c462d33a08068208a6be933008e8090b6ca8201148341edacc0a10092624f1788064408a6be5410088819cd5ce801208c33a2b9d4023114883db59b0807555319e2801142331d54ce2a1228c010ee8498a10094724f38900ca28483be509522f4284d30080341c412933a340c208d472d338808c129d33a6b02004c3220b9d5e61010e23171a48023208e646755c2745b5c6408043100c7090b84a801194483933ab54405182325d0908c07208a6ca913080e611498d24220148339b3a444801a04535f2a1140650483be502018a138d494120219cc12931a48023115043db2a8080628483be5001142451ed3c6660088c43a2b9d400208ca64d31788062218eaae711180e8110b6ca8a01048645e79d44a400d47b4b19808a11a8c9a62f000824314f3c6601188a732299d404031c232570901441198eaa6719468f4284d3008230208229afa4c440290683db598880440ce6ae74008c45322f4cea61020e231699d0002090a7b4f1980823310a8be55010485198f8d26000046231698bc403308e452505ba748ad864080411804621cb9d2062004c83933aac0c30a84525f281880131d44c66b138c0822456d142200ca821f49354c2028241df2808c0241486ca8f30804831cbacd309d56e698801220bacdae320402280460a88849e702880909076c1d55ce2d7190201046011c882e7569840239945ce29100ce4424aa34a2200c8741b59ac480189053e9268082321506ceaf752715b0c81008074e2b619020100030984525f283a359ad8640804]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26080 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26081 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26082 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26083 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26084 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26085 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26086 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x142dd8041720011348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26087 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26088 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26089 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x7910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26090 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x243e421100940785988304cb4143e4409910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26091 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x4e1d061a1f9d1205f008803ac4229c81e13120e00c80507e78283f40141f9f0a0fd08607e54343f461a1fa20c0fca0587e58182662141fa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26092 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26093 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26094 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x3e1f991f0fcb9107e70803f4a3e1f9a2100c89007e987c3f363d1a821d07e28e448206f22422b0b881a07ac8d03b68661ecc3100421705688b04d20561720280b76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26095 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x1487e60a217b24f0b2226053e92c2a1c90150e460ce9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26096 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26097 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26098 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x1b44cc4da26246d132d358fca1a42f80ce0320640b31318fd198c7e90c01d065f00eb2e8f909747c88b63f2a5b1f962b8fd095c7e7cae3f40571f9e2b8fd11605390ae3f3a540094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26099 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x6e910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26100 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26101 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x14e86769a4852520a5b255213948640ca3484a4e242ba6121212e091ca000e54e242c271216530909298484b4c242527ce2693890b495484f4aa42826921353090989704904b8247a552148ea1cd892481749240c249204524902c9131ec45a40423920391850f48b480d448047a18b8e908902482048c40a4061d4a7fcfc5d947d28363d82459e01228ed22c02c12e416171d9d439e0e6541471916b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26102 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26103 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (86, 0x1c4475ab7220e4aa426a69214134909eb7220d6f99032692139d08676751a427111d72dc883dce5d94a829ff7224063888ebd505414e0389a6f8a5b374b8e9ba5c76d748476d2428b188835ae9096d748496ba42436038bd8c441cd7484c4e242b255214530908ed50e2f6900f6b40123da00920d0048e678072a11204d089028c621e160a4053052025949014cd287a60a40732920218c43c4c916a8631107b10a0d97803b67b048a3c0245b08023d62132684481560a405afc03fd7803b8bb48565da42caed21617690aebb485a57aa12adc8785569028ab48135c18f62ad204556902cab481855a40baad2049503484b721e25a0b542cc1231501cd8b109b757aa132b028c956902aa80e78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26104 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 4 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x1de1464ea09b77504c9b744b91d801feea0953)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26105 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x10a1a827a8fccc242b461216ed071f9b838fcd4140645fa1db5020042808fd34047e95fc2410fd0f597d05c43e82e41f21f8af71f9c7a8fcbbca4485e01eccdd1348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26106 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26107 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x4b4bad25a7be92927e595058cca49f9a4e36331c485392206e478f7d244860b22431290a06e478bad23890a91b48558da42a46d214e3286251943058b00434303cac9e16331027e58aa408455203d249021130f2b8985b8c409f9a1c36330c0b71)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26108 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x9505914c82f66623f312f0a7d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26109 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26110 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26111 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26112 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x15f1480af89f5d7c52d2ba5002690bd1ad01535602c868abf1155478aab8702d551eb2a6f763500e0ca7809dd3438169607033c3f0ca4311b519f65e8a7e9f425f9ca11fb5cec03727e17a3400f969f85ee4f12dfa7601d1382a8c9b95494e03e5a6e1f3f34914b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26113 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26114 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0xc0b343dccc9aefe5dbd7c28413485ee17c0c86f63657797d9abbacbcdd52da6e629ca5f00e8b8943ddb82f7ed850db6b2ee49b9435da0c9b6ccd0bb64597b2c0a73d8003aac496fd600326)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26115 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26116 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26117 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (53, 0x1ca8589e4b88970df11b6d1a7dc67c65e2a7cbf153f2b6a6379c5478ae2a3d66f16b6f74fb25b9596ae1be35e19f66f805f17bf2a92df9435ef165ef74fb35b95979db3e32ed4520364fb27b16687d742c4e7dc44b58de058e4cf5d58c7b6a01c434ebf11a5013bd12fb46390c371cc491867d98d097ba67d780f38971d9a070dcc9400e58aa332a5dc9922841c8342ee38c9b71af88d8a8d3ec418f9e19f66708e31f8214a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26118 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x1cc00ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26119 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x7512e3be4e31ff57d93e2a80d6d4c8136a6429d43f6bf7142d7c9c63be25d9dee286df617c5ed453236a2969eb2ecef5976f7a5f64bceb2d5a8070df2806e78963db1cc449e12876ef142d7741e771af8d78814a9edbecde20c7bfb2e1ed8831f6c238c7725780ec8b5b7d76325ea2fce74d69d7a32319ce914b)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0652
