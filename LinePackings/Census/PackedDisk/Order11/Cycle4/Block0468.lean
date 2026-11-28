module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0468

private def images : List Nat := [
  0xa6e3022a2313179133a01aa11853019d42262c554d0408126114f0448aa4d834b8d580048910ef531c651002a35128c524752605b4c268ab03026a23930056461354879410408d26d5657d453718115118933142012934c5f0155a604d447250692840a388c8c84d798155120933982012755a6321360605544725d01a6b2580cd29988100949aa2f4c48c9d00f508d0155c604d4462440ac9448b989399ca10093ab131a248c8cc0b71852491948816e3084a61804a3d3198a84019cc5a632128c0231d14cea66284024a297d6b3019d120d2c54524652605b8c200a8c22a3279d3332880152086bc483008a63e33a8a4401a0e6ad358a48e9d40b6984660804521f4941941008a41df284240122843bd4c129c60128964e0241006731759c44e510069259480a840198a4be50a194400a50435e29008ca19315b8d41008a4365070a460114c4c68e121860128f54662538c024e2c4d615019d320d2c542a0122443bd4c04002448877a98241804531f48cc4861804a494f89988100928a9f5129c6012346266281006731754ce292327502dc6130ca20054921f10194400a50435e281006731699d04861804a3d528d0ca200527220d01a081024c229e032880149c8834483008a63e349d1e454a006a04613880331498d2507a2545098401942610069c1d54d04a200d173269340024488fa29825180463933a4004718489b615588159208f62a2703c8a9400d408c241804531f2a444861804a415279988100928aa8f8bc8aa480d408c02390234e2c5d6af22a12025861091051012719949b50eac44559800255c8145865ce8f22a12025861090c300927aa34121860125053ea204e0823e8a3b646510028390dab4d040812711548994400a4e436a06a1d3888ab30182710069d5698d04c200d19ad2f71a081024c22a8a7a215988ad30142610069d5c98c84a200d1a312f144066508f929131518603d444c4123091071575641e454a804b0c27c48a95009618420560823e4a3b60d43ab31156604da8752222acc07b510acc4559800791509012c30a33436af11566034d55081371131a1a6a1022c225e27100662292540111199424dc851a840094c7c53398a14721a0228e662040241ea95620ac9447890d3b0ca200548224f8994400a8e449a0988d0a91af42811119d524da8534d2408147115154404650537190681002431f25520692040a308a7826233a846c10a,
  0x8f5205561a13409860124e542a0241023566e5b44861006a4d717998a20052722153394400a4d44282430803516e9c44851006a4d91799d040812611540120811a7472da02390234e8c8ac0472046ac5935890a200d28b28f1228c2026e32e20255e814d8682c487a880a40cc9809582053619cb1224a2028e3322690048a11f1530123090d83caba82646522a19de8982b0309aa43ca271006629338d262a38c08a88c489460118e8cd35]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18720 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 6, 4, 0, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (16, 0x3ad3081d68a8284d3e130d38089f34044f98404430a08250907902e0344bfc1618fa08250703ad3c014aef804572a010fa2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18721 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 4, 0, 6, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x40adcc2056e403ac068795228021cec1c0c310d851881d6018261a841954ab03ac0500439dc2c11c81608e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18722 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 4, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18723 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 6, 6, 3, 1, 0, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18724 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18725 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 6, 3, 1, 0, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18726 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 3, 1, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18727 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x4411742208b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18728 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18729 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0xf896047c4b00310cd41886698c43348621992310cc81886638c43234621918310c8b1e0cc20c432386a3e8a351f441d0d528e86a9c701528380a931c054a8d82a186a3e4e321b2f18863f8bc4acc5e25622f12b217895a0b0303c4a00b02a09041305fe8982fe8501190260c10130608898304c4c1824250017)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18730 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (56, 0x18866a8c43328621920310c801504700a823c4786fae310c8f1e0cc58a82478743546380a911c05480bc4ad85e256a2f12b813060189830744c1834260c30130616944305c5011ae4f08e4178956898307c4c18622c0c0b16060613030387c426c3e2135258fad92c7d64963eb4471f8f24128011c7e384a00ae4400062200051087be0843df24016b1200b581005ac8802d68421efa200b5989400605412662808e613061289830984c1850260c27)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18731 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18732 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x2d863a16c31e4b618e65b0c711404610a0234c5011b42808db1404779742a345011b02808f02d84a88a0239cba15662808bd14046496c2534b0129c5608d92984a915823b4a618ea5508cf2a8476958233caa11b253094e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18733 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18734 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 6, 6, 3, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18735 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18736 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 5, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18737 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 6, 6, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18738 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18739 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18740 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18741 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (92, 0x894ee978a774bc53b25e29cd0894ec978a758bc52441129d62f14e30448830bc44181129222f14ee178a760bc53985e29d52f14e2a1071f82273f85e29cb089cfc044e7cce436fa700bd43805e9a0c3078c611c46308e52f16d3178b690bc5b4a0224982f16cf978b674bc5b3c1122232f113797889b4bc44dc112233340a9b9a054e8d02a780223740111baa047ddd023eec811f78078fc902094e41e3f227e02063e80c71f4063cf62b02630a592f11249788918bc44905e224708961b1e09e30f04f1678278a3c13cb1e09e54f04f287827923c13c89e09e4022583c7610fd37961d9d4e0c8e436fe700bd71b05c59bca400da35906a0eb12f170d978b860bc5c345e2e19340a9e9980a00ca1f04630a68301608178b844bc5c24112c14)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18742 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0xb42c3359178c2c8bc5d62601eaf593245ad88808d80c285030ac59684498c1a24c6395419a87610ff54056a1bcb088046af402349c011a4ea9ca56d4e52b4a5254b1b05bf9bca3e864364e360b8151141aa842cb53e208a9a5c8b4e9ebaa69722534b9140236044c956e25c0b052a248c893196011abda4c2c2920559a8f3979461f8da2d9661126312870297)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18743 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (70, 0x1626020cf5a3b67ad1ab3d68b908852a841c8059178ab356638284af0cb2021658fb4b2069051282e889416644a0b6b1cf9ed129832bd2c515e9628269783534bc180850394c956eac4b4a11282d490351c45b338225058d206928b769f544a08ea7c31512612589309314eadab274ed1d88a89a8f37ce622a2e23cdf3d84b15cc164ee5fb2798088c8c044648a7207a53903ca9c81ed7a419e08252e5e90671f807e90e036c8701b801119f0088cfd4e43eca721f55390fbaf488dc104a68bd22364380f1aec59b92615e8902748481c97ae14fe96ed3bc893086)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18744 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18745 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x1124cb11512916c05811221c622a2d2dda56822445ec258b1612c5830962bd82bc7ec15e3e45b016bc5a411e2d206b7695b60ac1130560851eafce9027465bb4ac044a4e134b9089a5c83011f45264ab4d3255a4b12d2b089613240ab1916c05c112c0360ac10305607d82b03aef51185896963bd441dd8a724e5492472a491bb14e61d6a6f8d53d316a9e970214a4c2273e81139e7089cc63a4e56134c930e5492f4d324b8089268044752e6550972a496b8a092822443e0223b0732a8cb8550b9b4f6b21122310891dfb0962edca925cc258ba69325bb9524b1c5048ed264b870aa16b69ed99a4c9b4de8e036c16f5b754f85b4f62211293a089ccda6971a9aa7d989a5c69011f45808e78d3255a2b12d29589695360cd55aa7d96d683f1089605354e80da4c9b6d083f6),
      (11, 0x3cd287dea55dcf3487d79a44b844a74822537a11208f089103044a47d3ab6a48b6034)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18746 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 5 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0x869e20c192b760c95bd0a4a6e832568c192b3a108435064aec832575c105924de4eab033795819be6c0cde66066f98f731235292a525c09ce023942ff03844984cf24c3be1f8aa68fc5527340a9d9a0550010a50abd3a1e5e9d0e8088e9804474ef8239e7c11cebe08e717a478808253d5e91e19f8083c04726efa37f37c1c913dcc4894a4a927e03ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18747 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18748 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (56, 0x968d524a85a46542d2920235c948fb7ca47e1e4047451f1a3e91055ac9c9e3248356c992aef4c93a54882d0a40724b1f1a6d8e851e4742bb636153f1d0a298e8515460293e3616c9180a658704b0c3825ae1c12f31213a48706cb438346a2c4bc11616e08706d6438341a1c1b11110e22888710c443996221cc90e09b5870796c3826461c1d611512ef8887a843826a21c13590e09808704c24544bc22a25dd12155e8707a34383b1e221ea30e0f86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18749 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 5, 6, 6, 3, 1, 0, 1] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18750 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 6, 6, 3, 1, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18751 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 5, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18752 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 5, 6, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18753 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 5, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18754 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 5, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18755 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 6, 6, 3, 1, 0, 1] 4 9 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x26226912f0ce8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18756 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 5, 6, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18757 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 6, 6, 3, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18758 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 5, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18759 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 6, 6, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0468
