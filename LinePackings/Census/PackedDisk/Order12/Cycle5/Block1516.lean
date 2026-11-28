module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1516

private def images : List Nat := [
  0x98ed54b9855c0c0a8ee95c1c56c8c004c4671197821547020615eaa449a5419420524e232d140a0605a4c23aab8190204aec22a8f038468119792154120c0242d463a6ba4552b88056a0cebc552a88056a0ce01142452f06c9e78188013ad453269128c024a89742ed50880332b7839339028613db6444ab9b0047095781914b3004709558191200a06955c55dd2c6ca06056ea23923bc1c604eaa231239c554b88056a0ce63804809579191464d54b88057a0d0032047184bbc9147018454ea8b44e30110234a8b836ef202ae4cd8b19e362026c4c6cb19df400984555c79a6f09c5d6a98056a04a9c5d5b98056a04aab880132d242a27120803315583ad364c0470957819144494205a8e2322781a969b8034b08a120c02425563aeb128c0222977424d202ce9b1433c688010c243a8d5c2d300984538d34d617010c2439955c2d381ad59b8034b08a202cc8d1433be4883a55b98056a04ab3a13a98056a04a5500470a568190d1200682a9671193102886c8cf2ae1793606056ea2392364c80152f0429e793502052ee22a277540461a165091201142459927d22743d42052f02326775480132d242a2740ad4928078b08e1208032a93732d1011023514d84acf0110234a8b742ed2028cb28477c91040a92ba8078b08e85dc604eaa23123408c024a8b742ed10206749056de8a011ccb184bac11281ad2ab8034b08a030467129782152918402520f522cd5300470a9781912019d0b10499b15422802432d5819d30380461a1450912128046225571a178184024acf5228d1200682a937119601848911d1a299610246821457d2cc83a56a98056a04a0104aa19cd922161010454a076d2ce008c02424963aabb410204aac229e794102052ec229e7611d3a815781848a280460a56719106280470a968191233840242d45224d6508014af0429e7012ca131d2452270190254a0cb51e50128a15990449e77400461a565091400a067490cb55653408013ad4532692020eb184bac90d44942052ee232278590204aac229e78380461a565091423156a01d2408d0bbe54540e0121a50104a619d7922155500460a56719105300470a9681912019d091049ab1560304671296821520280460a5471910120c02425663aab3400243ad4511931400672256611541200682a56711945088035913732911208032a5673291102ca220d16524f7580461a145091200944430d1a59d3128c0222967424d010c24315583ad3008803291373291ac1c604eea2312301848911d7a2991102468208dbd14f0104a91997821d500948a10d1b31d3849c6056ea23123b41c604eaa23123041c604eaa23123,
  0x194243091a59d350880332d283aa9408c024aec742ab9d617698057a04aab80461a1650912102067490cb5565010c243af26c1750104692a976a1f16588033aa89416301142452f26be27120c024aec742abb4d54788056a0d0a46d33b1434b8800126c4c6cb19df4ab004809579190f9d98a13aa601209acd56788056a0d0b4c04709558190d65404809579190f010c2441cd5cad5bcaab1ba074b080010c2439925c2d5a4ad13b1434b88065804809559190f010c244a0f6d2ebab2e91c1c55c8c040a966c8055c0ce1028a7a0d12b657010c2441d46caeb302545c08d1a5d650a979b0074b89064c8035ea8839630104aa1a0f6a257010d0b89957a1526588035668839630104a919d76a215302545c08d1a5d785c8013aa853267010c2441cda4aeb2018e9a8478d914b308033aa894163011969984bab910019d6990498b154008d0a91499b99601142431d2a5a27a598a13a66012098588013aa8532673404024aec5228f34802542d4611c9758801526853227b380461a1450912012ce34d88855633014243091a59d312880332d283aa9120c024a8c742eb2020ea984bbc90d201d69984bac10d0114ca09d7920d05300480a969190f231d3a8157818480280470a548190d101069288fbd191b518a13a6601209002047184bac90d0120695ea87b563011c6856686dd634b98405a6612a91012ae4de071adb29b14405a261228f9b1c405522342ebace17698057a04a8d98404d2233aab2394cb0214408d250ad49b0074b8908540461a565090f7258405a6612a91202ac4ba071aef22026c4d5c71aef01200682ad571193b4255698057a04a64dc405922342ab9a58405a2612a8f94297698057a04aa45840592233a6b64dc405522342ebb458404d2233aab202cc8a8477d11240ad48a8079b08e64d4405a261228fbc544051e61224db4544051e61224d65944052261224fa5d44049e61220db514813226011d3b3144052261224f03144052261224f34080131d242a975098405a9033a694194205a8e2327141942052ee23271a82cc2466853ce3128c02424963af4]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (76, 0x2716ed2ac8552698da29c6ac28d4e028d4de20e9e728e9e51e643b13ca691e64e31d19692716f01e64ab2698d925da332271f9245a1123c9d42273ca21bc3920e9e81fedd51e643c13ca6a1e64e41d196a1c69801c698112bc0410538b1b4e1418c6fa18c6e117d4bc0ad39c1af59119538b15878218c6ab17d4d117d4e9165d67138df712bc05158da214836b138df812bc0612bc07110e1c110f5710538f0f4f460e505c0d5f900c63b10b8d460ad3dd090aac0803d40802e107c85507c85602d0cb01c80606c6ed05b72302d0ca0445e101c80503bd3800838502d0cc01c807008386)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x46be23454dbd44afc243895d41bd2242275d41bda640c81e40c81b40c81d40c81c34304039d4f039e9ee3fecb334304231dbf03e8fe83dcfc83354c01b4e031b4e2f39d4bf3c55d62f539e3b87853a3a3239d4ed39d4d33854e23354ee110f523775f73604de35d00130d3d4342a1033543130d45632d43b31c3c230deb12f4fef2e0c5d2d82672c13292c16942c132a2b170a2c13282b16c82b135c2b170b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x2726eb18c6c95b521e18c68e2726ef4a63df4a63e24a68fc5ab03759e96718c68c5859e05349722726ea30deb230deb35721742726f118c6c80ae8b218c68d2726f44a63de4a63e156b52f55218a0ae93d54523454523854523c50d2334dd7b84dd7b34dd7b44dd7b54dd7b64dd7b750d2314dd79a5348b452d4604dd7994dd79b51d34f4f562450d2614dd77f50d2324f567d4dd77c4dd77d4e40a34dd77e4dd7804ca6f04b3d894ca6ef4b3d8a4ca6ee4b3d7d4ca6ed4b3d814ca6ec4b3d824a68fb49ed9113cc434870c947c014)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x5e6ad765a26a5defe65defef30e10b645ffd6350bb5defe55defe35defed62b6344dd7a64dd77240c83961c5aa60c5af5fb6ce5e6c545defe25c6610)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x5def6a5def6972ecfa4a696b77a2444dd5c74b3d7075632575632477c7657662c447c0157562bc74e2a473ecb972dc1b6870c9715a8e4a69786870c17061c17061c417d2857061bf6fed8b6a64966fed8a6ee7356870c86870c66d429e6cd97e6cd96f6bc93a6cd97b6bc9336a64976a649569f36866e03c6870c766e03d17d28117d27d67f16966e060)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x836ae4826aaf81b6b480b02b7f9d577f9d5f7f9d6617d2837ee67e7d87977c2cb27c2cb918c6be18c6af17d4e2792d6a0c63bb0c63b77b69eb0c68da0c68d27ae996792d68788c51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x85ad1485999918c6bd18c6ae85999b0c63eb844a6e85a7ef5e69048449ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 5, 2, 0, 1, 0, 3, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0x8ec14f8f37628ec19a8dc14d8dc1648dc18d8dc1988c9d568c9d758c9d558b9db38c9d578b9e5f8b9e558b9db28abd388996e88abd6b8abdbc8996b28abd378996e68abd6a8abdba8996af87bd6287bd638843cc87bde787be2305b71c8843e987bdc087bd3403bd368683378843ca87bde9868339)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x9d576650d2609cf1a850d22d9757b39af1a19b71a29af1a09af1a49af1a750d22b99f05f98e2b697573f93e27a93e27b96e1114f562550d25f9559c250d22c4f567e915b699158424e40a9915b75915b6e1b484294e3e494e3df94e3e393e13893e27c1b4846924955904b3e904b3c915b95915ba4904b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x9af0dd91561c8dc08a9fd3889e4b668dbea1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x915d1f94e5f3a55908915d5e904d7ba448d1a3f0daa05d2da1c08ca2ed99a1c173a05d70)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x8ec1558f37638ec1a0975d728f5188bf6d05be60a2aacf44bd7399bcc5b61b4e1ebb473293e12293e121ba3e9fb63d3d2ac8562ac85729c6ad28d4e128d4df28e9e828e9e6b9ef35afda59b87389b7f239b63d3cb5f35fb4e4a9b363b22271fa245a5eb262f6b1f3b021bc4ab06f42aeeddbaeedddafda5aaef0feade2faac64ababf35f9d5d121b4e0f06c6ec05b71fa8efad0445e0aacf4903bd37a983e9a8df9da77374a6853c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x12bd8418c6d3d1713018c6a112bd8a4a63e34a63e64a6902d24219d1713118c69f4a63e898e31812bd8793e27293e27357212312bd8318c6d2cfd2b318c6a012bd88cfd2c7cfd2ea56b534d021d5cfd2c89d576750d2649cf1aa50d23b9757b79b71a79b71a9cef344cd73e9ccf87d50d23999f12898e31c97574693e28593e28696e1154f562750d263cb773850d23a4f56819b71a6ca71634e40a5c96aa3c878131b4841c7f183c66967c5713193e13d93e2871b4845c4e74ac3689ac263014a690149ee58afdc40c17843c0f256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x5defe1cfd3235defe0d3f498646ff5d3f4979fd3859fd38ad4ed705defdfd3f49a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xdf23c5deea4edd739b5def66dcf104dbd69fda709eda709d4a697174e3036fed89d9e0e36fed886ee734d6749bd7f479d86546d7f478a2ee6ad674a26fed8cd5721e17d27f66e08a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x8db40d18c6b117d4e417e9e90c63b31c71fb0c68cde5f385e46cd0a3eb01e3eac5e1696ea3eab77ec1497ec14ae2d380e168fea3ec5387b0e988449b87b12987b1f387b0e888447ee0aae887b12887b1f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 5, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 7, 5, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 5, 2, 0, 1, 0, 3, 1] 9 382 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 7, 5, 2, 0, 1, 0, 3, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 7, 5, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1516
