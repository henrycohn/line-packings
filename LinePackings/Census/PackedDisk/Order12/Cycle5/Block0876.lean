module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0876

private def images : List Nat := [
  0x104c558c99d5d0201423228d83e56201823214f94696b3154720458c8c0b4a14720c56a84000044530c99d5d003154720458c8c0000823214d83e5400044629077d65020182419cb9561650ac02190d83e54201424199584dd60104c729078de920104aa30c99d9d0009402190d83e54000824198b84dd40104a651077de5000152620457c0c000004530098b8c20000a620457c0c03394400a686de9100a76712ac89d2b20237a312a93ce3b4c047544b6c0c8012f030aa893dab1218401a8e5ced13414400aa86bed300af46126a79e29012ce30a68836ab012f2409e682ead012765323548cef9d40475c4b6c0c8102766122eaad2768ab0302e474d2bb8a6e302a46452b982366112aa3ce315c80339534c5946194400ac8a3e333544022a167b5123304022a568bd1469a88102e454e2fa994400ac86be3391a88102e4545eda9a48102e4545ed13c0695d554c08c225d4bcc0b6c0c2a9a4a102e46262f05d42450913cd8e05142458913cd8e992f0302a243dab91a8a102e46262f04c4aa5ccf2b5103d6d19a9e40090d6194400a2895e8f40af0301a474eab00ab671a7069569302f2409aaa45e50124812af489deda8a6e3016465a2981a48101a4552ef80aae3016465a697194400a686de91102f4511ec9a627331020120a7de55b4c04650d17a848129c6012ac4c6d3041c6122cd2ae7434080121927d15615880339534c59414080339554cd960590233a4b2b614039023428b2b6566194400ac893e9178af2301a4826ab0598454dc71a6b0b8ab0301a47266b150c0232134add6050c2449cd2ae163584022a147b51234802451d78a88c5440465853ab8c8158c0239155b612331020124a8be9734880129d48a59690af0301a4726ab74c04658d1a28480394464ec919e346194400a68a3ed1acc04658d17a84803aca2328919e32339420124c4c69713206012ee4ae7512186012aa7c6d3129c6012ec8a6753218400aaa7c6d31418401a8e5a67700acc22a7479e2969a48102a4546ef9994400ac86be9191a88101a4546efb194400a686be910194400a686be9181a48102a453eed99a08102a453eed05dd0aa4833cd8a68ad0302a47266b15406759138b08ab9248101e682eada8ad0301a47266b04c04650d17a84800ab0301a47266b85404658d37a84815406859534b88c245549dc0f6a04654c04758556c0c8892ce30262436ab0504a95ccf2b510a8ace302646262b802f230968a3da570acc302a454669a82f03096893da580aee3016464ea9b8aae301646466958ace302a464669a8ace301646466900aae301646466904c46758956c10aa8acc3026453e29,
  0x2004ca191375a0a100c4521d79560c1180eb20958494c3080eb3091a49481100a920d5859cc0104673117a495001048828d79518eb288ca38099c0c2200466390bade12200c2521cd956160118a152c78a66e300824298f9469610086731498de923080e45093bc58a1180e64095b490a500823218f946961100a648d5b410e95116540456b8c011810720979514c1100a620d79560e11008540d5b4dcc008c44298f946963081043895b4d8a3080883893b518a1180ca3893b410a100c45219584dd6118107488dbd10a1180eb408dac90a6008a159c79a6b0310107484dbd10a60940312c984dd43100eb404dac90a1100a650cfbc9101100aa48cdbc10e11810b208f9514c1100a620cfa5e500204aa10d3659d01100aa20cd95a0e62896a38099c0c211008940cbad9cc0288ca38099c0c2008cc259c99aeb03080e858899d18a11008548cdbd60e02044530d3b55d0030823214f94696100c854a056d6ce008c4531c99d6d071010b184d9510a011423228d83e560090462a477de901180892891a598e70090355834ceca028824199584dd63081093889ad98a100d0455c55cecc30050749056de8a018446290fa5e500008a151878a66e0180242891a4d8e00806838899d18a0008a131c79a6b0000c2522056d64e009403118984dd40100ea184d8490a120123508fbc54c0104c35111bbd520088663955b41120114241a9374596008c4629d7a4910011424199584dd60184453113b55d00104643953b45940080a248cfab5100008241953745941280835091bcd8e0080a220cfa36500104a450d1bcd8e00044428d1a4d8e0104a430d3b55d0000023208f9454c6389654009ac8c2b3094538099c0c2010ce83053b5148010ceb3051a4948010cc75051bc9480104a950c98d98e012824195374596011c68099245156129003129374596011c232191a4d562014e64055b48c82014ca3853b40c801046839499d99462156750458c8c003810354834cd8a12808950878d98e008867414dbc9142014241a9374596a4916540456b8c053096a38099c0c2a2896930098b8c2008c4521cd9561603094538099c0c2122403129163d56011823214f94696a2156648457c0c0008c46290fa5e50028823218f94696800ceb105365148801c6908944594c038861418baa67602154648457c0c0001424189584dcc02844731078de92008867214d85e5401810748456d10a55096930098b8c202894930098b8c2b2154648457c0c01014644095b4dcc008866390bade120008c538099c0c20008a930098b8c2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x91130069151088c6e0490170710d90710e6038f39058f5d058f5e058f4900896f00896d00896e069152058f4a048fdc0490c6049014049043038f23038f38038f370280b2008b5001877700896300895e00896100896200895d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x2388fc22caf722a7b121e8992026d11fcb401e3abe1da6791e3ac21da677150f391c3ad01ba67d1a822618119a01877a1911d918119f1911d61911d818119e0dd4cd16d2d310693916d2e80dd4e516d2d8175d6016d2da150f37150f380f52b613d2b714f62113d2b61204d91183f61069380ac5530187790187780f529c0ac54c0e4a8c0ac5470dd4b90ac54a0c75890ac54b0b534a0ac546)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (62, 0x289a6d40138c2a6897289a553f68763ec53f3a4db438afbe2fc6ee3c96663d1ec83c966b3b49873a5149399473389c992fc6e72fc6e637a5ce28a6b628a6ad28aa0a28a9e428a9fb28a9ff19137e19137b19137d2fc6872fc6862a637e36e0fd35ba7435baad31267d30bad02a637d34d2bb2ee95234d2bc33aca83231a531267f30bacf2fc6c20ac5442ee8c20ac5452d1bc52d2e662ce8082bdef52bd8d52a6884291e2c291e3c289a5d28a9f327689a26484525630124e74a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x2d1bbb4bc4ee4a92982768b549d31925630049d38242a66a443bbe22c9cd49d3bf443bb647543d2768b349d42e483bf24753c54649d2438f2b438f24438f25438f27458d93443bb7438e1942a667411984)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0x3a4e2c3c95cf5b4a0d2fd0045ab56a551ba7551ba6551ba82fcfbc2fcfba592a0f5843832fcfd12fcfce2ee8c04d62ff573eb856b66f573ec556b66e54184e018ae55518985418535518975518995418540ddf1e0ddf1d0def5b0def590ddf250ddf24175d7f175d800def555162f2018ae4018ae15360f45360f352e37f5162f450d9a14fdb5b4e76d04d62f84c53d84c53d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x2fd0032fcfb95843825dcbed5dcbee5edbeb5edc0b5edbf85edbf95dcc07018ae05dcbeb5dcbe85dcbea5dcbec5dcbe95b4a0a2fcfbb592a0c2fcfcf5ccfff5ccfc40def5a5ccfc55ccfc60def54018ae25cd07e5cd07f5ccffe5cd0005cd001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x60efd549d4ea42a65e61667760efd360efd2438f2642a6625f6418)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x6ba0bd65b02d6ae521673db368eecc65b02969e36868eecb6731eb660dca66208365b0316499686316b1276898629adb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 3, 1, 1, 0, 0, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 1, 0, 0, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 1, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x6df8896c788b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x7db24c7d9da37e97737c61057d90d67e8b787d8d577c61047bf2147a813d79046e78811b77013b76114875df93740cee740d54741d9a733753729a0071852d7001436f1a796e00316e0030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x868b127fa7f47d9ca185808f85807a858090845d3f8354d17a83b48289267a82448180028080016f199d7f999e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x868aeb8688dd990aeb868b117431f6744e9c72a90672cb4c9790d6968b789810449689d49790e3968b779509bd9480ae85808e9159cd915af2931044928d019159e59159e99159cf9046b48e59908fbd2a8e598f845b848ddd61845b858c4d868b045c8a033b89402588c6ab878459)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0x978d54978ceeaa9148978d59978d0baa914baa9146978d52978d5e978d46978d57978d01aa9149aa914398117d978d5c978d3c98115e978d53978cedaa9147978d58978d08aa914aaa9144978d50978d5d978d3ea98c45a8599572bc11a85129a74949a6494ca59268a417a4a3cdbfa3cdb7a259e5a19149915f27915f28915f20845f939d6290845f948c4d7e9c045189402e845f90a0df9ca1b9a2a0df9f9fd0579fd05c9fd0509e4b4e845fe59d6293845fe68c4d789c04529bc0289acbe7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0xbab753aab9a4aab9a1aab9a2aab9a0983a84b91af0aab9a3b892adacbd3ea84cc6ae96f1b716f294814398376ba99aecb612b1948142b53d3fa3cdc1b0df9f916ef98b052db0df98916faf93376b9fd07cb4c5e2b346fab20400990b11acb0ecacce4fb1008eb0df9c916cc1af0459ae8b0fad808d81802aac8d51740d52ac9d6aab8002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0xd5b1f6d5b130d5b246d5b252c530ecd5b2add5b2c3d5b24cd9a7ecc76cd1d85adbd64af2d7bd4cd627a9d5bd2acc96e196982c9696f696982bd5bd3f9696f2d3833bd3833ed3833685811b85811cd12706ce9c7cd5b1e6c21458c22091d04cc6cfad6bcf8f57d40912d382cfd382e1bf0235d28de4d13be9c183a9c20de5d05129cf9af7c3bd4cce9d9c7c7386c216c4c220d8cd5990cc96e3cbefa5ca982cc91afac8d995c76ccfc61d6ec53d3ec40de8c3bc1ac183acc20e1cc183a6c08404bf032dbe8451790551bd0407bc046ebb849a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (28, 0xd59d9ad59d6ed59d9fd59da5c51d6ad59db0d59dbdd59da3d59dbbd59d9cd59dadd59d99d59d6cd59d9ed59da4d11687d59dafd59dbce18d51e08ac5dfeccfdef209dce403dd7386dce917db6954db53e1da45f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (43, 0xca8b12f4be98969788969789ef12659697a49697a59697a3969773969772f3949cf39277f24601f1c9c9f0c5e3ef1275e51a00d59c89d59cabd59ca1d59c7cee1255d59c85d59ca8ed8b0fecce93ecb1e6eb45ebe52906d5afacea2fade9a7f4e84aa9e8270678807ae685f5e70782e6861ae53c1178808fe41227e38633e20619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xf6130cf5933ef60746f5876e80800b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0xfb98dfe41250e38635fa0dfaf99250f80635f71251f618dff59251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0876
