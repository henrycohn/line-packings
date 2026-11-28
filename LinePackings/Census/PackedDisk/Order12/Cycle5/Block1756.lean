module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1756

private def images : List Nat := [
  0x8b14405a861224f65954880877c902b3144046861224f9368813ec601151a3144046e61224f03144046861224f55a54780876c10255257780876c10295d54789078b08012152a808fbc5869aece3468201189121d0b80cbacd84b46ae32e60121a5bc6ae32e60121a50304672894b4112a8dd6825923008a82ece34e82011895480462054b38d0154c02410a659d3a02778914f38d2c35440259cc549101448035148759936454405e861224f8364815e860114fbbd54880834cd86809c6056ca232695544881013b38cca3c489100bbc0cc9da3460d20229e7a3e7651e20231232018a8da6f38d3548dd7855923008a54ad4780834c5862026a8d98f38d35aae7670d2023227a4956780834c586128c02491575e0d120c025e13655cb120c024a1565dcb3384025e145490d120c024a16655cbbc8488100bab8cc950488100bbb8cc15880341146494f5c2b670d2023267a3d56880834cd8653e97880834cd8654596980834d5c69baf460d2022a27aba7660d2022a27b3a7460d2022a2795c488100bab8cc54a97780834c5865d67670d202322795954780834c58675993480878d1429280462057a38d0a48488100bbb8cc12212680cbbd5c4029c4608d3b5608ab60814ec4019cb0284881013a38cc63ad3480878d14274195480879d9420104aa40cfbb5121200685153b388c2280245995940ce5300472055b40d20120ea88cbbb648754d0b900d9204a550489100dbc0ce048488100bab8cc7de7451e20231231020672257595b4a280462053b38d0bbe7451e20231230304672895b41120280462053a38d08cef460d20229e79d63660d20229e753c4891015b40cc64554b80877c9025440462055b38d27d27651e2023123bbd52a80876c1029284881015b38cc5480462057a38d05484881015b38cc94154b89077b080a3152b80877c102121c6042ca23293338801599044954340801399245156011c6132d042e745500462053b38d00484662897a391013a603209665150142c40214e33292755668004dbc904122003289574d9664ee02184f5511071013b26a68356312286041ca232771224605dca23235646e0218545490e82ea670813b308801146145d2436f5652e02184f5491044ae251811a308e0114613a12436f501146159d0436b333ac01309044954652e0218525410e9205453ee0232277566660811b288801146145d2436b78556670813b308863a60218565511012246041ca232d512a860220c23ad265a20218545490e449a680815b388a65a667004bac104122003289674d9433aa0130904495664e20218565510e43da690815b408a64ea67004bbc104,
  0x110235e4e82db55440462055bb8d2bc554780876c902a3c48910175c0cc5440462056ab8d274ef032ea0121a5625c404ec2342aba2196889479b880a5952780876c102202aa9b99138d37010c2451d26ae162026a8b2af38d373384025a0c551125458404ec233aa9120c024a0a655d7a3e48136e0341655580462053ab8d0128c02490c7561795e08136a03396553296880877c902a4956789078b080b3154880877c90264d44046c61228f010c2431d492e163384025e0c5511255184046c233a69a2804620569b8d0a2848910176c0ce55004620569b8d0a58489100d5c0ce101c684ee869575b4848810155b8cc95048810175b8cc8dd54780876c90245196889479b880a5d52780876c10283804648d5b28488a98404ec233aa9b280462053ab8d05484881017ab8cc9280462054b38d07d248136e0341655300472055bc0d2ab9840266612ad110144622d389df4bca08136a033965b31c402662342ab0304672895bc1120280462053ab8d00304672896ac11204a08136a0339651200684955b388c1020674915595b795d94889474b8800104a938d7ab51095208136e033965b4a08136a033965]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 5, 5, 2, 0, 0, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (50, 0x151f560394b707126d0653bd0b0f45041fb80394080212b70161161d90ce1c1fba041fb61093e71b19e61a533819a3d0189f4a1093f11712590e24e016103f151f43151f4110942814190313e4d2122251111ed210942c0f12040e22390d0a71039fe90c1f2b0712700b0de2099fc40394bc0a1a1709a4db08e90b0394b607126a0653a70588f7041fb70394070212b6016112008b8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 5, 2, 0, 0, 4, 1] 9 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x1f05c21e0b07)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 5, 2, 0, 0, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 5, 5, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 5, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 5, 2, 0, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 5, 5, 2, 0, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 5, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 2, 0, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x28130c24949d239ca52a13f029a742239ca0281309278f6524949e239ca3239ca226074c259f9021aa7421a7f324949f239ca4221e8b21aa732085bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x2c268b2f1ab22e0b092db7402c269d2b0631)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x2a12f2484a0146165b4b92534abc094abbf54992732a12ed46165a28148b47a71c2a12e22816b428142647a71b4849fc4849fd4617a0393dbe35a87c2813e647a6c447a71d2a12ee46165935a88228140e28148c3cd985453e0b28168c44bbc22816b52816ea2814273e533143f59e3388b34200d2414a59414a663cd9a5405a553f544c3e53323d76183388ce33891c3cdac13cdab53bdb333ace1a3ace1d3ace19393db4393d60393d3038010432823c374a84374a8536b34e35a881344a81344a8033890832822f319217319218309281309282309283)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x21c9fb21cb4a55165c21a904624a8d21a90329c9402813142813455824c721c9a3405a5721cadc3ace1c5aab185514c021a78d21a75328134461bad84c148321a75160c3f521a78b5f927b5eab245dbc0a5c92ac5824fb29c94e5be8a829caab59b2eb29a70829c93f2813152813475824fa21c9a2405a565824fc21cb2a5be8a921cbe121cadb3ace1b5aae2359b2ec5514bf21aa3c21a78c21a7525824fd344a82344a8321cbe057ae0821aa3b4c15d25615dd55182655182529caa421cbca54071554071651995f53bffd50c01b529a1f3acd9c51998a50c02a2816e43acd9d393d3528167d28139c461797393d0335a8023cdaa8393cf94f98e24f98e44f98e34e99a04e99a14e99a34e99a24e99a54e99a43388b84d98e64c15e0380117),
      (2, 0x29c9562a13e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x2f1abc641c9d2db7492db6f22f1ab1641c9b2db73c2db6be6392214e99484e99404e9926)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x2494996795e72f1ad8641c9f2db7372db6ae6795e66795e528167e4617a166b17766b0f34c15ec4618274618286512e44c149921a73621a6db4c15eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 5, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 5, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 5, 2, 0, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x6ecaa86ea70470c20b6ea7056fc73f6ea7026b12756a46016ec9c96dc5e36b12746caad86caad96caada6b12566a460069990e681915)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x95078083d37083d37283d371946cae83d36f92aab491149990a7362a12e4932ddf91144390a7338f9bbf8f9bc18f9bc08f9bca8f9bb88f9bc290a6da90a6d890a6db91140890a6dd90a7382a12f87e0c4c35a89035a88e92aab591140490a6de90a7398f9bc98edbc88de93336b4278197318b938a8197308c2ab18b93918552a78a673389895488825f81973280938287890f8680e585528f83d36a84a51083d36c82465381973580938981973381973480938828148e7fa25c2a12e728142c7fa25b7e0c5035a8862813f17fa5047fa50c2a12f97e0c4b35a88f7c23cd7da2527c23cc35a88d7c23d77ba24933890a7a81c579093a7808c2778f6d778f2a778f292816a8769409759ee274161228168d2813de731ed0721ecf7188ab4200d1),
      (14, 0x9114c590a7352a12e69114b790a7322a12fb7e0c547e0c4d35a88596dacf35a884780910778f6f778f2c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xae21ebaaac3cad9dee281338ac28b6a9ae65a9ae66ab2e63aaac426ea710a9ae6228131ba99bbca99bb9a99bbba99bc6a99bc3a99bc5a99bb4a99bafa99bbaa99bc4a99bb3a99baea02985a8cc1ea7e897a12e2da6938ea6938ba6938ca69384a6938da6938328133b68147268147168147368146f68147068146e68146328131ea50cfca49155a491517c1c987c1c977c1c997c1c937c1c8ea30c567c1c967c1c927c1c8da0290ba2afa77c2fbea2af9fa12e3f21aa3e759ec7759ec6759ec8759ecb759ec9759ecaa01a209ccb8e9f4a4e9f4a789f4a169ea6fb9d3d769d3d759ca9849ca94a92a84f9b3e389a2633991388981734981733970c4a970c49970c4869940e6ec98969942769948c69947c2a13322a16a22a16a12a13da2a13d9),
      (50, 0xa8cc24a8aac5b347769ca90a21cb4d21a9076fa21ab322032a13dbb3220428133aac28a96ec952b268086ecaafaaaaf76ea70f6ec94728131da50cfea49156a49152a028ac21cb2cb1def521cbe321cae4a30c57aaaafc21aa4021a797a028c021cb2bb1d8d521cbe2aaac2e21aa3f60c40a21a79679094d778f6e778f2bb0078ea028ecafb92e60c4eea028efa8cc1fa7e884afc0e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0xb8a1f1b51bba2f1aedb7b8b3819504a2af972f1aa5b7b82db7b816b51bbbb51bb9b7b8acb4b6c5b7b7b7b51bb82db6c1b60b012f1aadb4b6c7b4b6cbb51bc0b51bc12f1ab02f1aaeb4b6b02f1acb)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1756
