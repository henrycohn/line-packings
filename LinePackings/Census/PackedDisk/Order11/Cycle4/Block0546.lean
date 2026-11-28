module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0546

private def images : List Nat := [
  0x8ce991156c14ca28808c84879c460114e64533a824a201f0121a7130c024e8a7c522618049d12f8ae2ea4d6c3204020986011d44c66b110066214fa4a02618048d1527a4ca20054921af882b030a6d43cab3288014e886be320119411a2b720ca200549220d7994400a34449af3288014a086d5e6510028c90dabc4c200d48ad2f919aa102b32262f3354203ea44ce2c40804a45477ca440090a7b4f1a3c48954048a9863350205644545e25b8c09d08c8a4137184baa20d2cd4f8d080618489b1f1a900b3091163eb3201661205361811a114f489c401a936ad31130803522b9a5e650804955317b680229e243650325948cc807184a90048791478d1951224f0122a618c40090aa49af889c6012b36452b4ba33a900d3094964675201c61299351011a090f3990201255545ed7aa35910081198f54ab0201023300811a126acafa0880339935a6344b271a100a119c011a15435657ca42552202258e34d2c20234129e764dc4026a682c748b0804ccce58e715100fa090d3c68a201f2121a7018486c2a55cdd164d35201c612a42451e02454c318024508a7c66c30804522917b64074533201a6128460118eacd2b808c0231d38a57563a69a90103095464533201c6128402326672575801914cc807184a1008aa19914cdd250804a45893be6c4c6840284670048934d02aeae8cd84026a672c6062632201423381161009999cb188066548a9c5e80091278091530c20119433a695c008100927aa276822a201f2121a711006732899c542200cc551317ca2aa3e44020466080674c8c4c68a100cea91899c553545f42010233248100947aa27688c0229958cd2e118045326f8a6a20199322a347a0460114c9d229701517c880408cc11804532347a66251006a4d898bdec9562402cc2449547c480618489328f8900b3090a64675201c61228a7c664030c2452517b502598047aa919900c3090f65233201661200c7c66402cc2408066448a7d248100cc991517d1023008a64e29ab80a7c664030c2408c0229917a675130c024eaa7c53153eb3201861226a855e4030c243d52ac48061848130c0246aa93d209c0c2ab50f2acd0408159114f6994400a75435f13288014aa86be3312215011ea61a401228453cf16098401a9372d313288014aa8835e251006a45934bdea85644030c2435d0acd02598048a9f59100c3090d83eb3409660104a200d28b12fa894401a91625f2,
  0x102011527c4eda808ca4c465ba08011d4988cb6c1138b0804d4ce58d44009147c9a78808ca44469adc84080454a877b60a20048a3da78cc046468a138c895229201f2129a720048a199154dd44080493d513b480122466455474a8a201f0121a735142036644c5f220048629e78d2202328234d6e40aae3017323229151860464453d229acc08d08c7a6802326232dd04500474c465b60831002431547c66281804acdc95b6802322234d6e408803394cacd318524813d40230ee012151196d9226023aa232db044c04650c27a9108808c988d55b90c011d511970920ca10092a262f6cc04654465ba08320402424aa3da2200ce532698d282449a032e0e2004675608595b2aa040249ea89da03090d848abab8c01224e2454ca08c023a504adb48d1c4026666ac6023291128ef920c201152445edac66e201353356311006621538be808b8804cccd58c46011947452b988803310aa45f211804641d34aea011a15221af9280023a6232db040004644469adc811006729899c6861008a821f26d44601190726ab9280474c46ac1a892040255ea89da0119d5221b092a3461009999cb1800464c465ba081100662151a3e423008aa324f4c444019885524f8004674c88ac1aa11804539948a66261006a4d698bcc40090c53e34999020121253ead31002431527d22271804ac5899ae88945ea134c02280474c46ab608a22717a84d3008201a135112e650c012a4e2452ca49020129151ded610024514f3c6661008a821ed95668a45ea134c0208c02320e4aeb211006621517d242019d44122c548040090c53cf1988c022a8c7a6337d24814540230ea0119311aae8204401988551f28004664c88aba0a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0xb903a05c83042e416e1721f00b911585c889c2e522e1729100c96208549c5c3895be1c4aed0e257c8549c403447341723bd0b91dc85ce6182e72fc193a1b0b9cc10549c44266df4101b46080da40406d1c20369e101b49080da80302ecc1817780f1f72078fc483c7e0c1817460c0ba60605d28302ea81618f00b0c7204046e01c4ab80e2558040c200005460082a24041510000a9a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (57, 0x210d9f1086c188434004a274425139c1289a71103f28881faa440fd32207ef8843680421b08210d011086cf08436084219fe210d8110867f10c5b604212ea210d9d1084b21043764821b6a410d581f8b6e0ec4f1c7627063d1e901d89e30e06f446e27603713b71b89b68d45df85601b22b00d11980898a42f306017742e129e1689420ac0368521794270a081287e409c48244a139c2509bf10847c08423d846145c230a2b11850b07c24e84215141f0b75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4a2f44a59e75528ca30862d3449986c22ccd792661ae9129c944969a239293cb0746e581b5a2c2fed960ff64fef3aa7d65183d9faf2359a991666ba8940694325e69e41990f20cc0850698408dad0c02ee05c2538831e6a3080f2a046d60fabd14583fd63fbbb71f57a24f67eac7b5f8e3731a09b98d08ce05fc79060e3502b89e41834f20c146a06603c82b88b84a64c205cc770dcd308146159a068ac8df474834f3941a21c13660dcc0b06e63493731a51b02044d40c1a6a06643503071a0577cce05ce651c373081469880bf8c2053e5a29da2f0e1b9703734b453925a29d02d14dd9606d60a861b05430d92a186b15879a8a466bc5430d72919b21200a7c90051a48028c288aef93c4a649e25384802e724017312007948e1770300bb626080692c40349005e4470bb6),
      (39, 0x22ccd991ac0b0a05f8e51a6cc280fd59407ebc8b336446b1a622ccd951ac6948d634943220e2358d091ac68286406941a37d204ff59027fb2813a3749986b244a6ed3d0a1a8b30d93731a61b99a993a949e9330d94894e8148c364a466cc5233652919aea44a76906d034945e8a40afeda6e0d3d33068896776e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (88, 0x5d1788ae5697d6e62d2b52e9d56b3512b59a6c20bf46105fa6082fd2ad4b7196a5d2ec0494e6024a7840fe20207f1e103f8e081fd72d4b6ec266df2be25885f12c5af89635166034bc55685e2aba2e8bc3d72b350b731665a974e22cbb1d5acc14ad654e56b2feab59501507794a83c0d541e04ab598255aca9aad65fc56b29fabda7c95ed3baa83de64599b0ad4b711165bdcb32bfa4597642c4e2a5627156b1402758a0142c500c16280528b2df158a0152a0e651507420a6297853148f298a469484e06a426ff5210c6a909e1962b0a4ad5fe258b00cab56135566110ad63ed56b1552b58fb15ac552af69c257b4cf2b561cd5ab0c81336f8559843aa0a4b55055e6a6291d53148da98a471484e00a4218f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0x6c2b703615b7dacaf72d12db96a1d3134cc27da66150d12dba0d10d405c92d82e495e173dcb0b9ee0064fb842e7b8a1a27310d139cb392c242e9600194b780ba5838689fa8344fdc0f27db0d141303c80b01e409c0f20490793f503c9f5d4c44ce1a2815668da33346b659436b6cd1af16185d1b0c2bd59a35eec30b18668da4b346b799436b8c30baa6489ceb244d3d8e2f12c309450386c501c35e80e19e4070d79038678b145bf80e12dec30ba20384aa82c28c01614580b0a17)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 6, 4, 1, 0, 1, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x1d640f6e720cf7590fbb9c88ddce58a2e5254b7425673949528344738e723c4739d0f3949525c63ef0e11f920605ea0302f5dbe3eb4dd1f8f6d0b593685ad0041522020a95)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (71, 0x4b09936584ca12c1741960ba19103fdc881ff92b316f941a944a0d4824a6f852537c8929cba49cabba4a72dd05609082a071c50fba60ac0c3226c8c88a0d3c50e872287dd7226bea889f84489b28e42d2fd2149918dab36c85a57a3ce7431e73a08e2932c6d59be2e6d37183afb8b9b4ec15811a22c2430540768a1624c49cf1a22becd0e125a860d81c30675df61be90b037884851fc19214e0a81b89120dc489076c083e320215ceff0c987ea43ea44823df61be4f9019d7b85013dc2835ee2420f711ea7990cd3d47d39e6431cf11f8b76849a3b42505dc1728ed0b7d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x8dab30d79a44ab0d2e15c651182b021561a6ae0a80e55a4c13ac34fe561a7f6ac2cd10c1af0860ce653c714aa80d09531a37489121a4489aaa02ac7010ae57f864bbf5225d22440d4f1c507c80e7485a5f242931f1b564c3730201b98104dcc6811c52628dab274e979b0dcc08b3a65033730211b9811a9a26413a582a9d2c1652c129cd40adf0c19c93502d3244b669fe192a91291fa4811fc1581d20a81a9466249a32187415825a0a81cf443e183730241b981268683d54439b4a21f0c9b9966e867e306e659ca0b558505437274bd0c6e605a37302d9b98d2e38a28f3a65153732d11b99a90dccb473e313d2919fecf8c5427a225d3a58259d2c144e41104d40add3611ef860d7ac3060d65e1bbe62031b9a851ca44b839225c2f320f478085744c434265e1bbaf9027f),
      (52, 0x82b02e41502892cdbc36c3e827ea50fdb0faf0dcc0946e634382a03f5690550dccd3a6e669ea7a124da48d4122537a9129bc37302e1b98d36d499bd3a65e23733529b99a9d28b4c76921444894e9244a744a467fd3e31512919fd598c5bd2ce544945a6882a02aa44a7220ac11d0540e0b1a4ef415817eb0d2dd64537db1a941d8d2782b0d3cd6153f9ac34f3c85a5f64293211b565f90b4aed61a5beb0d3591c5263)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x3167f498b5fb2c4a4a8b01a4f420bf658325926024a6b012544207f4983258a5f12c52f8964ad49a75725580c59fd1e2d7ec71292a16a4d14c4b49e5f5ea470e882b788191c2c3963f4f26b064b22fd3bbd589c552c4e2b9628066fd3bf4589c2d2c4e17b0073ed7e3833beaa14ac5614d62c034fd2dafbda4cbded265af6d3097b6983bc40c65e2062eee4b6f7725b6baa9eadc952a2e282017140ffb8b0455c58226dc58436e2c3a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x32cadc793258cca9b4b64c963834435ce724ca739f7a64c9625c64068e12061709478068a08b22353b8f0ac2c88cd9e3c24371a2d52ca1a4cc88d4be3c2a8f1a2d3cca1a4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 4, 1, 0, 1, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x33e5bdb992162d0aa3c68552c928b013a35805cc9386e649c2f46afc399270cd0aa33e85523528b0489457e14a2c02e70b7c27c5b8f9c2dedcf99b0670cd83324f979927cccd96e3e647e9b323f4b991fdf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0xd89fc76c57e97627f5db13f8fd8afd36bd253f58cd37b23169d492c6ec4fe2362bf47af494ed633514e9697f524b173e2e979f174eeacbc47524b11a636f99f16ddcf8b71b4a6133a530a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 6, 4, 1, 0, 1, 0, 2, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 1, 0, 1, 0, 2, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 1, 0, 1, 0, 2, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 2, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0546
