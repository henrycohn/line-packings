module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0702

private def images : List Nat := [
  0x548807d2c233229a29027da40341a50088ab38d2a3229550807cac233229558808d18233a69121d5200d75b271a48807d94233229011d6408d49c16d79e4d8de855a040202d473148944e32028a732c8944e3202f262a8883ce395c048204a619d5a48048204a619d775804ac0cc50912958048204a619d5758804cd8612a91102547190ab41a5a284861012819d7102d0619c895565011c69d982442ab01206ab1c244aeb558049204c71a1535191100934a9f7a80c2bba0a449a59a9028b2c0351e58a804a204c71a5735993100954aa2f700c2bc24a451a5729029b2c03522503a7651190aa467700c2ada0a449a589e4db3e855a0408a84861014919d779e0da5e455a040a8de985a455b0c078e2995e855b0c0a28049204c71a17b284861012819d588e697de855b0c00508a61852821d648eab8cec56b8c0b8e297d6455b0c012154300977b23314112300956a9f715156300927b22912212200d76b9755504861012819d610206a224c75d6514112718145119634257200555a1af35a15200535a1af629028da80349e55504861012819d7929027d2c0341a50284861012819d500948b3892a322701848b309092a8f0104ab38d49220d0308a81856a224f149147181651191a29028b2c0349e581802ad9c8511930114c81856a224f83804bc8cc50914011cc408d69c2abb29028b280349e5000c2aba0a449a5029028b280349e5028049204c71a1561a17200555a24f81993100954aacf33291100934a9f733993100954aa37aa8807de423322904a17309147b4ab05ab3119d14acad03af511a134acadb29027d240341a58a9027da80349a57a8808d2c2332698a8809d98233aa9ba8807ca8233229051f722a3269c6933995100974aa71928807d2c23322903ab7232705a46712257300956a9f101154309168c9ed929027d6c0341a512215200d76b97333a15200535a1b701196408d48ba6ba29027de40341a5008d051192bbaa914a17200d46b969928807de8233229a28808d98233a690091261150bd1e7029027d240341a5008cea2890b3269628808d2c233a69a28807cac233229028807ca8233229028808d18233a69b48807d14233229052ef122513b4ab01257309147c1ab950807d9423322900a165110eac9a7b9e4d8be855a040a8eeb8a6656b8c00384661150922970308a718549221779e8d9c6c55a040502d471188944e3754804cd8612ad1702d311a0c4d565550049204c71a171a5d79d58b818047d0808d942332697d0049204a61a17122cf0114d3c675bc8807d14233229bc8048204a619d5002926114883ce3048807d14233229002543090a7c1a5,
  0x20048a30ca83ad3a88049b8c8532d1b08049b8c853291008049b8c853291408049b8d053297b9e916be434a88048e915cec77b08099ed56be234a880338029d99041154010c29d9ca442ad2018a9bac245227120c06ca0a23ad5010c29b1ca442d5340406c90e22a97338405d60c22257010c28d18a43ad35480482054619d6120807d150332d32028a8b2c2449e7120807c95033297011027c94c342d53b6157de455a0401a6d37c6855b0c034914200576a9f1301029d9c4542ad34a165081471189aa80482052619d669ed193e834a88069e8f85e434a8805484861016819d4b01448b282449e7981448b2c2451e7701449b2c245227a01447de42441a779e916de434a88080a486de80229e7901447d6c2441a75484861016819d5601448da82449e789ed36be834a8800104ab40cca224f91ad06a28023963a01448b2c2449e740aca7ca80232270088ab41c8a326790a886c2c0229e740a8a7cac023227601449bac245227001448b282449e7acdd62ae096180230102aba0454aed550487101691a0d101c69220465aab30184ac1c255a691014482246652ef7a8049205661a159280482056619d5ba80482054619d312804ac112619d61215681814611d30280482054619d30104ab38cc9221510144ac10664aef508807de48332919280482054619d65500482056619d3530049205671a15a280482056619d373004ac0d65091213910300956aa57a9e0d7de455a040902f022a886bce389e8f4cec56a840819d5100975b13381a57200555a1af83a465de80121a5530487101491a171024871a0aa5da501046bd14e8224d12006bd1507119301046b31509228f201cc91a0ab5523331d5200535a21733991100934aa97548807de8233229]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x71d46071d45071d440415e10415df088d100395e10395e20395e40415d80415d70415d6071d470415de0395e30395d80395da0395d9069d440415e4069d45069d470415e20415e3058d100395df0395de0415d90415da0395d6010119028106010118000106)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x1121e610a9700fdaab0ac8040e08e90e08e20e08e80e08f40d421f09bd390cbd3409bd360bcf4909bd370ac80509bd38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x71c9c04147f041481041480161477041478041482071c9e041485151c3213179e13179d13179f13179c13179b13179a1317991409891317981289ac010103)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2f1dae2e41582f1d9d2e41a32e416d2d16ec2c9d682d16b72c9d8f2c9d8d151b26151b25151d92151d91151d901f16b31e3dbd1f16e91e3d392a18341e3e9f2a182f2a17142a16cd1e3eae1e3e251e3dda2b34781e3ea81e3e1e1e3dd62a1833291db22a182e291db5291db72a16cc1e3dd91e3dd52a17132932bd2932bf1e3d0d1e3d931f16b21e3dbc1f16e81e3d381e3d6b1f16af1e3dba1f16e61e3d371e3d6a288866270f4b22aa2d22a7741f16ae1e3db91f16e51e3d361e3d6926a715250dc20e0de31c824824a4671f131223945222aa2c211c771f168a1f16e71f16b12036a41e3db31e3d5f1f16b01e3dbb1db12c1800da1c823e1c824119182b1a3d3f1916f21b16e11a3d2a19182c1916f618011c17033618011b17033e17033b),
      (43, 0x3998cc30b76c30b7a130b79a3818d13711db22a7582a136331a7733621e531a7fa2a136231a77231a7f931a7e51f134322a75422a7a21f134222a75522a7a32d134831a76831a7be351310341f122d16eb33970b2d16b6329dba329db930b79131a7dd30b7902f1b3830b76130b7732d134a2c9c2f2c9c2d2f1b37151c31151c30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5abdd6291db4291db8291db9594b175927fa2932c05927be4bdad76148044a295e4bdad6605aab4a296a5f18d15e37915e379a5e37905927dd5d11e55d11e65c859c3621e35b87085abd0d5abd935927e550286024a46851313e22cb41504bd4504b1f502a2d588aae5705be56cb425586fc5028a75028f549c98449c9850e092a48024822cb1f22cbd454b1d15028f3538aae4bdad452a9704a297124a46524a466249f9d512e7a22cb1e22cbd3512864504bd222cb1d22cbd24f9c774e8dea4daaf34c9f9c4bd9a92030514bdac54bdacd4a291449c95949c95a0e09221c83b148024141d98f47c02542d9cf46c6b44546ab42d9e942d9cd42d9e5440d0143904442daf241d990403d2a3f5d613ecd863ddb853ddb843c04593b845c3a833b),
      (41, 0x5e37a13621e431cb173621e25abdd531cb165927f922caec50285e22caed5028a532b2c032b2bf681eb5339709329db8329db730d1925e37732c9c2e2c9c30151c2e151c2d675bbd66e08365c16d2c9d672c9d8e2c9d90151b24151d8e151d8d2b34776421e663623962e2404bdb2b4bdb504a296d5abea85abe1e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7721e38111e68014237ea9727f14ad7ea9737ea9718014207ea96b7f14aa7ea96c7ea96a7f14ac22a8f422a8f37f14a922a8a622a8a522a8a756a8f580148780141f7ea95f7f14a87ea9607ea95e7f14a722a85f22a85e22a86080140c8014898014228014888014217ea9157f14ab7ea9167ea9147c17727c17a37d92657c17737c17a57c17897c17a47c17887b3e987a07c0791656788e9d2388f30415db0415d30d3ecb0d3ecc6d296e09bdbd72979e773ad250275873947f6fcd296fcd276d295f09bdb97297980bcf4c0bcf4b6d296b09bdba729799769045758f4b7489890bcf4a502755739478714d29714d2c6d297209bdbc72979a714d2b5027547094776a550e6fcd2e6fcd286e47076d291509bdbb6c09ac6b47286a554169be98),
      (38, 0xd34760d34770d34787721e47721e58c6b23885ad409bd69896cd5885ad609bd6a56b1d1502774504aed5027a38b6b23885ad709bd6b504aec5027a28aaaf284dad3896cd6885acd87312c86a7a986caf2853d4c84dadb83ecd18014247ea96e7f14af7ea96f7ea96d8291fc7721e17721e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 9 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x8f87088e1eb55705b88d9f118d9f12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x904dc19396f292bd3f904dc79197a3904dc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x949487904dc0949488904db7904dbf9197a4904dc6949489904dc4904dc59197a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x99dd3f904d92a375d4a246b4a159cfa096e19fca709e12659c98339d9dae2c9b269b96ec9c98349b96eb9af5c699dfe5440ced98811c9675a997467b9616899575d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0xb998ccb891fc9c96cc9c9362b727159c94a79c94a9ae8de39c9713b385b8b688d29c982e9d9b389d9b379b934ab58b8e9d9d9db688d02c9d92b58b8d9b96b79c94afae88e9b48cf69c982f9c97149c96cdb48cf49b96b69c93639b93489c94a8ae88f49c94aaae88e8b2a4689c94acb385beaf4985ae892a9c94adae88e2b2a463b2a462b2a464b2a466b2a465b2a467b10deab085b44db518ae88b4904d80a9555dae88d8ae891eaf495aae89229c94abadb517adb5180e08b49880daa95fe5a58ced904d78a95fe6a58d08a95d3fac54d1abf214a95f93a95b8499df93440ceea58ceeaa88dd904d7e904d86a95f94a95b85a58d0ba8df9ca65af2a71044a159e5a659cda58d0192bd2aa4807a98811b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x9494249496b3bf11db94941f9496ae9494209496afbe8866949342af49849494239496b29493434db517904d90bdef90af49599494219496b09575c6904d87bc75bdbb7214904d8fa2763ba16cc1a159e99197889496e99496e59496e69496e8ba9310904d959494229496e79496b19fc727904d94919789)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xce0dc2c60de7cdb8e8adaaf2adaaf3c4968ab29f9dc49312cc8de4cb3be9c60de8c9bc1acb2706c9bd4cc75990cabd2a93982c9396f6c60de4c9bc02c827a9c7598f93982bc60de6c5124dc60de9c51251c31a78c4940cc3199dc31a79c28b12939773c1196d939772c098dec098df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 9 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xcf9f9c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xd08bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xd40741d2876cd38794d38770d38797d2876dd28767d1805e)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0702
