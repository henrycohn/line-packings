module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0650

private def images : List Nat := [
  0x1a58559800119c464e914ae4fab62811006588c0239105d5b21100643a6daae20208c8549b57c44820150a9db3736917cd02200cb049ed8a0440196011810448ad7aaad8be681100658086131544c5f2010c2a2a497b61593db14088032c007b6281100658088129943c66e000462326f8a56022a42441d569cc40094c8bd33a8806611107d66b300482328f8cd623008c74d2bac0440194883db5989c60520b495b23080483aad5cd22300904496dabd93a45c402cc24280460912855e70008a1220e9b4e2200c8855ed9ac46011d09a57569880131d38a6ab11006522517d5a2200c87560d9aeb09bda812cc0242557b50259804018022322f4cd728d5ed4096601004309cc9ad31a0900219d38aead010c26522b4be402090664971abc041190a935f588000208ce6ae29200483324b8d5e0208c85426dabc48201527c4eda80881494f69e34008062220f6cd681008674e2bab404309ccaad338b2938b88059848700c2ab2654c540608c45524f8a40c2284683eb34814020912835e79d22f6100b30914945ec2016612000309cc99531532359b88059848abe716100b309002184ca4d698bc8054846736b148004508ce6ce290104654aad7c5349c5ec20166122548bd8402cc240002311526be290022f6100b30900208ca6524f8a4043098a9d531789040524f89dab011025322f3cea02205453da78ceac9c5c402cc2451938b88059848951f16a04b3008064e2e201661200411952ac1af4890404aaf89dab01102551ed3c660008c454a0d7a404309548cd2f6d1f38b0805984800880449f13b5758c9ed40966010023114c8bd33a808a1228f69e333004463a695d602301d0448ada28403110eab5738a8041228f69e3300082429ed3c6747ca2c20166120041198a925f580082429923c68eaca2f6a04b30080110ce4416daca928bda812cc02008a11993aa62f9522f6a04b300801188a441edacc024118674573a8004119935a62f138c0822456d1401198454a157a5d2ab6081100658880321d46ce2b0104642a0d9d5e02184c5492fac102010cea2e336b6147c902200cb93a8d8204401974749b04088032c0e93608110065c9b47c102200cbab64f82044019602184c54931abc041194c93eb14900a608d07d669aba4d8204401960000824397169c0411950ab66f48904041d53b66b01102532478d1c0008c4541b37a4041194c942af48086129107d66d,
  0xa466f51008119801188ca4df14ac4402250a9dab700462329193d2b955cd820440196030984441f59aead83e48110065c9b07d102200cb008c463a748a575939b04088032c8053048942af38082329128d5ed00004119cd8ad33ab5f04088032e156be48110065d66d7c102200cb2018a11a0facd35835f24088032c04119c882db590086151915a5f240804619d15cea810090339ab9d04033888946ad59840221d56ae7111006522517b6a610090755ab4cc0e230c242e9199840222157b573118048224b6be82200cc551317c9cc2029049c6b931d49808a444e3030809aa233bd02200c8855ed5cc46011d0aa56d908c0251d34adb03100263a714aea2200c874ead5c44a010c8955af8d1d199d8a2a04001840441af2ae6a1100ca45277c848010d0acd6d78082419945ce2f0104642a8d7c6600100c544677a080120cca2e717808232152ab5f1000464114d7c6640090664eab8bc04730c242e919bab34b080508d0ab9331ae056980c9ba802291138d2e9d06b815a6001c4608d28d5690018471a035c90e642802291338e938a5840284670082519d36d5310120e3090b6cea0208ca64df14d480730c242e919818e9808a444e303080939271ae1474d2c201423418e2029049c6b9100c728483c692a31d30114889c602284c74ce9ac080128ce9b6a988004031c938d70338408556d2a6602184c546697d5338d06b715a60080a220d07b6b3008c0821ab2be4202090339ab9d0061020e5b4a99890022a153b66e0188243aad5ce202184a645e99d40613888946ad5a8041519179d33008c463a714aea011894645e95cc440220673573a0082329128bdb50000411a0f6ad201188ca45e95cc40220cca2e717980223a154adb23080883aa55cd80309cc22931a48402190aa35f199802241125b5f4011cc11a51aad202018a120ef9404021a0892dafa0806222157b5730308e3090ba466e201903486ba2004031c680d7240082429943c66e9baa96100a11a0001186121727c4041198aa262f9000c7008a444e30004622a498bda031050755ab4cc043098e9c52ba8044321546be332300eaaa633c500208ce64d698d00221a0892dafa100c718485d2334d5d31ae056980c201d554c678a006111d0aa56d938808315519e68100c85118f8cea201110339ab9d28c9b804522271b9958008a44ce30088644aab6be2011888855ed5cc02410d0acd6d78086129107d5b3,
  0x364f8d102200cba41af92044019602298244a1579c106be48110065d1af8c902200cb122500118babcf56be324088032c041198aa26717d64d7c102200cb001af8204401975945ea20102330041218ea1e335ce917a880408cc04a2f5100811992ab5f04088032c136be08110065cab17a880408cc100c44426fab56230212450ad7a9b17ce88110065d5ed8c902200cb14a08019ccaaca01188c756334ae4f6c68811006581ed8c902200cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 1, 0, 0, 4, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 4, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 4, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (2, 0xc2dd0000b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (26, 0xac84c42f1b180b42cb82b212e0a029b4270a7a0902e30230ce803c84c80f213308494041f213407484c01b01c106493fc1724fe05039d0130e670404cb00f212f036445c0b0a2f02026e008099401c4b8405002d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (21, 0x51165f13ca1f44d1b2a0c00b804a0b6a124d12c3812ab11c0ca845268d108a1a4412ec90f8ea1c3e3a880f8ea243d286a0e8ea30382d910d8ea8c3428650ccbb8c3000c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (3, 0x543a8611c03d8530be6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (84, 0x1a523c06948f11a523c89a45011b4ce109948f426523d49948f726523e09948f626523cc9618461ad24186948ee1a523bc9511a319941a0921327194127891046d23c99148d25bb23496f48d25bc23496f88d25bf23497008a011d2252480894922225248489491f21c9bd45926c21649b0c5926c41649b145926c71649b185926c81649b248411fd040f6106948e720833446948ed1ad240c6948e319412748000621ad24106b49051a523a06948ea1a523ac6948e91fc36907d26441ec96e47b25ba1e401e877913c1d4e8a8722d871c059486f48071bc7bd86d16441ad24086948e11a52388665067194126865049c194126c65049918c2e1c6015aa18055405f15b3174010c5a0be81649b045600f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (24, 0x2e8d2f4b22d0a284cbbcb834be2e0d2fcb7028a2b03b788a015f2d0ea28b43a8b2c849a4b10f732b82e78ab0f9d2b0a95cab2a912a24518a60f5d29429f8a215b62845524a115a127800e89d0cf0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (25, 0xdd0e7036ca400d11ac83602b10d728213542e60d20b8b3050314d11ac732d2390be3f65338fa00cb48e632d2394cd3f4232d23b0c9431d3250c50c700893103d082d0b2530c36e8c12d822f8e898bc0a7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (23, 0xfb23e20bc6c98fd1b683ec8f5cf90b9c3d82e0cf50b8f0902e38f213493948f8ce523e43c4950ce523e13bc0860ed01623ac94fce812683982e70e523d838e44dce1154b384568cdf016a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (2, 0x4002e44ff910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (50, 0x528bcc549403e5192e9c4d1b295106c99383fe350d00bd4360185061ea53e84fe4f018d13c06374ec49a1383a3d4e06d853768594d5a18d3306374a900b52a2fd94c4bccd312f9f4ba2b852d06354a9805929913749813292460a547a16212387a7486106d1e8587472106d1b2fd942c8f91196860451a171178ae5451a165146864451a18113601f441e8910f4ba7430be7d0b23e2424950d0728a2410b37d033300)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (10, 0x5686b3d5965a6565969d57124455c6d85550b83548568d50127653a46114d0b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (17, 0x4f28831346cb03003051282f0049306b11c0c1442286c580bb895e596647a16195d59660f4a1b119685e0e0c1ad14685e0d0a20c332ee2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (1, 0x530bc0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (38, 0x2c900bd6e1b68284bcc5938ae366da171988ae565e2b859523e164e2b89938ae46419cbd8f063463494fd8a813f6219699877a24615041d8560a560da1917c8ae360408617f05db5f22b917b672f5e1a18cb260185dc8f5d7566d35c9969d7191845b86d956c28a2288cc016b813f5a19b4d6704ca590552d62016a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (24, 0x2c8e908b22d0b284cbc1b366d46c2293dae04d16a055288a01606b19b59ac66d42c849a9ab15b82b82e81a7126a6a0cbc1a72d0b6924609a215a26842e80a215b82845528a115a267c05819c134b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (28, 0x750bcccdb28c93446b39d21ace740a324d50b9d3482e75b73fe33446b3dce601f73900f9cc410772e1621c887a771d00b5c123e371d8059c487a970e13f9c123d86f818d5bc12443f46d95bb12766e42e45b72cdf6dce8f5b40b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 5 6 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (3, 0x1db0b8e7602e3dd71349)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (20, 0x7dc7ca5f40ac57cc7ea9f11faf7bc49adef1b7a7b47ca1eb15097a0480de6911d7947e51e31f9f78c7e85e11f967847e55de13317747e8ddd1fa27747e91dd1fa0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (1, 0x1f90b92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (36, 0x7848b9de3231678c8c5c4d1b1b8548bb1e522e88548bba1522ed7848b99e3230b78c8c25e3230a84c07ce1301f4840819210206683869620323f080c8fca0323f380c8fba0323f180c8fbe0d1db582c950a0923d180c8f7e071a1781479760323de80c8f820102177f8843dfe210e7f46cf9fa148b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (24, 0x7748c61dd23198c494c63125328bc8c822d14e97748c562b01ff8ac07fa29252c8985e0e25252a88853022122ef7ac53f5de13307748c321f913687081961b1918860832d3113e54c451ea1601b2)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0650
