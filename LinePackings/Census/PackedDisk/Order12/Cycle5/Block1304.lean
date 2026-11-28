module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1304

private def images : List Nat := [
  0x21b3850455b8c0029f5448456c0c0802ad95ccb2bd022022ca59477c90201276730cbac10201234128cdbc90e62a6e01055b40c8201d453051bc906a2a2c01053b38c800a46638958594850204b30537510602a2c01053a38c8012163484dabd0a8b08050a8e322570119454851bbd06451b2858455b8c074ecc010d1a2848011d634053ab50a008d075492ba58a855b7448c57a8400188e658509d1480088e858cc5d64822994758099c0c2b4d84301d45091061275758095c0c2921b5858455b8c0429f5958456c0c0742cc010d3a2848ac1b7448c57a84001048349ca6de15941b7450c57a8400088c758ca4d6121400442ae66524f1400442a4665a8f551f7448456c0c022a37650099b8c2449b5858455b8c000a914588f3cd4c01233650095b8c2041b5448c57a8402380a65a661229143d423025461216b466c0104bab8c864eae0104bbc0c843e4610156811944360610256711547566c010d1b284800a862418b925d643e4610155811968d8406126833aab4364230214511d600984342967264b43d423025661215754c06126812ad164c40712a8342eb24675658095b8c2545f7450456c8c08900cada62339695468c01053b38c889275658095b8c2544406128833ad330816921aa8d1e5100ce512d54b2714bac06126612a918aac06126233aa96c2e2922860114fbc2a2921a60114f6cae2a21e6011513004a712b68b2690184d84aaf2aee9008cd9228b2bef198086bc2a243dab5522c01053b38c860082a2a6643ef173262202aa41a17252375480f6a04604aef3504d2c50a98082a2a26436ef88086b3a62436abba1e23024a6121504ec9654871add005a6f550512b5064baa06126612ad124d357580b6c0c2a21e2b2a2601193b3260512261228f52222b3266011d5011ca30a0ca2257a49a2b21e601151009462418895dd523a6c55811a2046232365500f92046a3220512e61224f75a6c010d1a2848449e2b2a8601191921a6b42a2011cb921e2a2ac601191b3220512861224f60082a2a2644aef445e2b2a6601195855c6bc960121a543ee2a2a260119382e46b3aa2011890118650a8e8225710088349d6a360b2004a646b679e692004ab459479e6940816a45aa99de5726a06126612ad14cea06122612acf4cec06122612a8fa46c0511e61224d93e80512e61220da3ec0512461220d1009145a933bdab10091559133be8d1008f45a513b68b9a6a06122612acf9c6c06112233aabb3e8051222332698bec051262332a9200575459479e692005753e7469e297de805122233269b4660511e61228da3e20512e61224db3e20512861224d451e2b2a2601193,
  0x9bacc010d1a2848a9a00611c812ad371a00612c812a9324e35658095b8c278900512503329734002921a4552ef4404071aaa232d39b2ae0104bbc0c82258e8580bac8c2225947580b9c0c26454220292419d6246975480f6a04605e4f3504d2c50a83502302d2511d4ab50230212511d605533758833c58a04ecf550512b506226757580b6c0c215e4a01111a30ce72604b32a6009530388a30a0ca2257040c2229d24519624dcc55811a2046245965500f920466388ab5260122270408c128ceb51126a04081aaa23ad384902301d451196b8804929e665229052ef128d12b512246f55480f6a046056ef3484d2c50a8d8049b126755632312e8580bac8c272604b328600953012b73484d7c50abbc4a9d22023127239358580b6c8c26c8d0ad96023923ac0ce9d96023123934d0ad9602392301af21208f8d14c03c4a9d220231272012cb51c35ce06012345304fbc906231337580bac0c201ab01208fbc94c20193726b138d7772404b32625522764c04ab92685d639350230216511d5940c040aec22a8f01194128d1bbd12100c853ed4696330094433a5662615100d4436d2595f19204abd1e0232276c8c040a8e22ad1ab8049b12255a2724e375500f6a0467a04abd22023267a004abbe6869627059c4128d16511274004ab12255a6785cc040a4c22a8f008d224194badc9900d4bbd68895a36128a00a177a0d243cc050af02329334248009d7a288c441c6102566115443cc050a90232d3008903490e5de8d85d02301d451193008ce512904b2d31014f322512b6971010d3520f2ae5761277550117a046742ac010d3b284843c4abd2202326743c4091aec242ab754049b12255a270104a652687de27726cc8124a100d40408a30aeca224f038c222ad245191902ef3504d2c50a0408a30a4cb228f040c2229d445993a12375480f6a04643c4aa5a2023267992375500f6a0460584a71268a322743db4958455c0c024554658099b8c2545f6450456c8c0b88069baa46452b80806abae464d2b429f4958456c0c053236450457c8c053237450457c8c0012763404dabd0a55a2c01053ab8c8559f4448456c0c062a6e01055bc0c8a29f7448456c0c00126e119576c11400af3338954c58a00af14508f3cd4c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x19bc6319bc6219bc6418c888005e0117384716b844143f2f15b586143f1b13d6b913d71813d6b80acd710acd5b0966320965a90d40f90818160817ec071e18071e080acecf0aceba0966340965ab0965470818190817f2071e1a071e0c12c8ca12c8d412c7a5041737041729038b86038b680286460186540acf1f0acf120966360965ad09654b08181b0817f7071e1c071e1011c89911c89f11c77404173804172b1088f11088a30f85b90e85c60acdfd0acdf20966350965ac0d393608181a0817f5071e1b071e0e0acd720acd700acd5a0c65910965a80b1e070818150817eb071e17071e070acece0aceb90966330965aa0965460818180817f1071e19071e0b06bf9006bfa50599af041736041728038b85038b67028645018652005faf),
      (5, 0x1c61be1b43401b43461b43471a5644)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 8 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (79, 0x2dde193c10122ddd3a423e6f3c101041424940d47740ded540de8240d7ec40d85540d7f240d56a3f3e493f3e4b3f3e483e09013c0ccc3d08683d086a2ddcaf3c10083bbe432dd6032dd5c43a432d39c1bc38531e38531f215b8820f0f81f52fe2388c7215a3337e3b2215b8920f0f91f52ff1e893f36f06a3578042dd0e634488e34488d33f4a12dcc4a32e47432e47331457c31457b30f8062dd0342ff1d72dd0a12e709b2dca5b2cc9872cc9862b5e972a8cd900608d2975622858cb271163006063267167215b86255b88244b34244b502388c62389172246ac2246ad215b8720f0f61f52fc1e893d1de2d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 6, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x489af9489afa461afa476fa54616c745e4aa4496c74364aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x2557915147225377ff5276e35150345077d74f78064e64c84df6e34cf7d74bf8064ad03449724a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x4970a854f0a855e4c854f24a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x57d79156f7ff4ac722)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 3, 0, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 6, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 6, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (86, 0x5b24c05b24c45b22006f463c6ce8776ce7f76ce6eb5c969461f3995c93cc6ce7f65c966f73eda16f45d472f6e45b26f65b26e75b2c966f463b6ce87f6ce7f86ce6ec6f45da6f45d571674c70268a70282e5b24b25c93705c93645b24b35b21e76f46416f46406ce8796ce87e6d42bc6ce87a6ee6e16ee2c06d3eea6ce7f96b73716453a8644ff96af0f769c73e6446e36875be679b1d679b19679b10656e80656e81656da16626f26626f46626f3662ca5662ca4662c95656c6a61ebe260c20f64541063e87661e93d61e9d160b44061e93c61e9d061eeee62655961ee2960beb75f16eb5e18345c88ac5d54895b0efe5d54935c940a5b2d285a917a5980d85884cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x84f25166195d8364318364dd661abe82cbe85c996d8117725b1af08091477f01317e049a7dd4897ddeea7c4be87bc5f55c998d5c99997a45f579f2397867b277e4cf76114775610474849a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x37e4dd8a400137e4318972515c99698872395c99075d64cf5c995987e7b286e4f75b195f5d64335d64df37e4df37e4cb7019c85c98e337e4338564f75d64cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x489b0e476fa445e4ac8f366b8e985045e43e8d6fd0476f938c982b8c982c8b9e5e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0xa977f7a877fca4f424a7d9c0a675999e5f50a577f8a577fda57802a4f4b2a3f604a276f5a17466a044e79d56489f567d9f56719257879257129e551e9d564c92578092578692570792570f9cf8079bd0379aee3f9978269859ce97d8a096f56295606894e21c93475193475093474f925e0e925d30925ca890df1e90df1d9150b990df9a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0xbdec14bcd652514721bcd653bb709a515033bb7246bb70aa5276c451502fbaf70cbaf70bb0556b51471db055715276e4b9762d5150374f7807b86e3fb7f466b6f6f5b5c4e7b4476eb447ca514724b44772b447ccb3770cb2d02faff0f3aff0f4b150efb05e6caff0f7ae5f1d4bf8024bf7fd4bf7f8addf50ac7604ab74b2aa756295621c94e068)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0xcbf0c437e3a6caf7f9bfe4e3c9f389c853d5c853d6bfe4dc87e7bbc7f0ea86e3c1c6f0f1c5e2eebfe2eac5e2e4c5e2e5c5e2e6c4f0e9c4f0edc4f0ef82aa4482cbe9c3cdc78117a380b9a380914ac20406c20407c1e2f4c06402bfe4efbec6bd7a45f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x54f246cc64c754f0aa9bd033b057d7b057d8b0598fb0599055e4c754f249b05eb4b05eb5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0xd2f6c4e276dfe1488be0f49edff6c9cf70f3ce4878cdf372def6e3dd58bedc709adbc957daf5beae5f1e56f7fc56f7f7ab7424d9f826d858a0d7d9ce6f45f2d65b8bd54b31d54b4f6f46b1d4f70fd373c3d2f6e4d1f62dd075becf70f7ce473ecdf371)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0xe5f09adbe385cdf38c45e403e4f0fce3e2f345e3b3d4f710d373ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xe759c0e6f599)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 6, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xebca6eec46aeebca6f37e4ee37e4e6eac9c9e9935be818dd)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1304
