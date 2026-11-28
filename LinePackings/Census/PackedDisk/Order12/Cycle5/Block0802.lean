module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0802

private def images : List Nat := [
  0x341ca10097ab13333a0a20055921b748e6e5dea78b0801220c200d2bb97520191a2ac674d233424a20057a21af01a15611c895d6305562342e92b5f213da034ae55d5309b8d66101040954b01d351186855231215781814611d3141157181251196038d3610104095400e6e5a6a78b08000953b3888a3227201d3b298685523008d3b308883aab010d7a284e8224db4d2023aa71adb0011578184ca224f011d2408ccb42ab20156718549220d201578184ca224f800979184c5228fa80978184c5224f809177181451193b89157181251191a89167181251191009157181251191acd2023ae71adb048e16aadcd91804012e811a13aadaf122a40198b9da2f012a811a135ddaf48e15badcd91804122c60118f8ceab58e55bb60f418042023662a7479c69201f65523269c6912aa4019cd9da29b4cd4610104094f12ae401a0f6d669b54d3610104094f009f2321b7895757025030914bb4ab75920232633c68a50ae4019cdacd3150ae401a0f6d533502e811a13ab4af122860118f8da6b00aa4019cd5cd31012e61220f6d57300ae45228d7c4f3002a8119d19acad1026e332b68a4ab3026e232b68a46b00e154adcd9180412a20232c74ceae019a244aeb2be34102b033af34acad302e812a938bcad80a860118fbcd2b81aa2011499d9ed1026a232d54c4ef01a62011498d1ed03920232633c68a054d3610104094f102e822a938bced00a860118f8cd2b58dd74d6136100658dd7aa61361006202765322eaa467009f2351b689569502ac23a70ba46783920232a33ceca341a0122457de8a33a62011498d2ed121a0342e55d66e122e4019cd5d67175520232633c6ca202b663a705a467019ea122cd2c67512a66011d14d6edbb8d5610124095148d97acdd151006012a2532c93ce2f01262552e93c5ed1416033aa54cecc71a440094dbd22960ae401a0facd69019b0952ef2ac69adcd3610104094f03262552e93c4af7028c22ac8944e3012e6122517d5ab81a840094d7da6900aa454aed7c4e9012c8119d19d56d00aa401a0f6cd690026a2322eaa4672012ca5e2b19df2012ee342b26ac69acc577100a41a0d2022c55a7479c6901222552e93bdb2b4c557100a41a0d012a2342e95b5f200aa475a6d5a4f100a2465a6f3a575012e6122517b575012ea1228d7c4f301a62552e98bcad129e034ae56d5302012ea5e671adb0301a244aeb2be3400a6675ab14acad012ea122556bcf10096033aa54ce2c011e244ae76d5709d4d6610104094faccd6610104094f0126233ac95d5b000a64652eb4c4ef009e4552ed3c533009a0342a55cd2e04cd4610104094f000d3610104094f,
  0x6090e200d4942eb78957918146120905a2c22a7479c6935a62011498d1ed349a0122857de2a15a66011d14d56db895581812611c9152e60118f8cd2b052e6122517b4ab8198810093b2a8f332c8100959aa2f34ae40094d7d2299095781814611c974d20232c33c68a7190c20052a2ad161a0a200579228fbd520232633c5ea03a7651190aa46733aca100959b1311329030092b392b600d7a2850921e51224c30097a29f10115030916a49ed1299030094b3a6912a8e30092b322902a903090cb49e530097a4a0a639230416234ae92b5f4b094e30092a3229341d240816611540094e30092a32291220c200d7ab97301190408d4b3a6b142cc200d2ab9693224c20057a29f10091661150951e7919d4408166115115da0342a55cd2eb1a0a20055921afb090e200d4941ab01a0a20055921af05520232633c5ea1556033ac54ce2c155a0342c55cd2eb91924081471a0ba895681812611c900917a3090929e79d520232c33c5ea011979205471a0b008d7a289073269acd20232c33c5ea01156718549220d04d20232833c5ea0095581812611c9342440090b6d1f6122e401a0f6d573b5520232633c5ea1299030094b393350214408ceb49a550a0c200d2bbaa9101d792890a31270124e30914bc1ab101d442890b326700a145110eb49a7a01d2408ccb4165a0a0c200d2b396900a0c200d2ab969a9d968cd4971002502d371188a44e3838d56101240956702c811a0c9d5651a5d69d58b8180461a040090bacaef71a440090b6d2f14099030094b3a6b81988100959aacf102d0419cca4d6500aae32212bb4ab802c8119cca4d65902c8119cc8d565102925118eb45278094e30094b326999deab46856a040a02365118e9a46702a6e232b689c69419ca10097ab27133222011497d2f289d94bcd4971002a9dea9c6c56a04013a640198b4c6f41556033a654c6cc15d6033aa54ce2c149a0342e55d52e919ca10095b313161a440090bbd1f133aa20118b4ce36702d361148a44e3122860114d7da3302ae6122938bcad9198810097aaa2f00aec22a50abce901988100959aa2f002916114893ce30099030092a392b1416033ae54d66c702903090ab49a5b024e3090aa41a50024e3090aa41a533988100959aa3748e2cacec77a88058d306dea79b880201d3532c685523142e4019cd5d53303ae811a13aacad68d30baea79b8801ae154ddcd9180433262011498d9f458e6eba6a78b08012ac60118f8cd3534a840090b6d9f150215611c695d23322840094d7da33ab8d3610104095603aaa23270ba467740d5610124095648e6e5d6c78b0801214e30094b3233012903090ab49ed,
  0x1aeee9a6a56c0c0011d791a0a65523848d7610144094f15aa6011d19a56d356c2011499c5ed34ec2011498d1ed152c60118f8cd2b046a233ae99acad35988100959aa2f34a840094d7da291519030092b392b1410c30095929f71514e30092b32295505161012419d614a0c200d4bb969030937185452217136e0342a55a66e9a8567101441a0d0522455a6d79c6912ea033ac54ce2c136a0342c55cd2eac0d6610124094f149177181451191040d5610124094f20151b32861224f558537101441a0daa660232c33c5ea0095371186452f103095818565224f1390c3009092a97155137181051196a024c22ac883ce361ac8100959aa2f331ca200558225789dea9de856a040010d7a2850921afadd20232633c5ea71aca100959b131010d662852a21f148d6e9d6e56c0c0754d3610104095650a8e30092b32295099030094b3a69bb920232a33ce2a0189640950732b31290e200d4941b71291661012819d5302145090eb49a501053bd1ca41a0d30217a284e921a510115b38ca941a5509979181471209018979204e62a91201d440950b3267201924094eb5227121ca200d7ab271011d2408d4b416d33a040090b6caf433988100938aa9791a840090b6d9f199d948d9497100258db0aa6e57c8c000a0da1a4475d2b20153732c8a44e32029162ac893ce358db04d6e57c8c0819ca10097ab13300a0d41a4475aab758d3610104095481a4a20057a21af1011771a0aa49a510215619c895d6501051bd18642a4f9d92023aa71adb020195819cab4d2333288100938a9f7b4d20232833c5ea12a4e30097a3131342e40090b6c9f4042ae30912bb4ab04a0e30914bb4ab15aa4019cd5cd3105aa8119d19acad]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x2963d614ce950ab7658698da03294f4186fd20c37e985f99dc2cc760156ecc0a5ed984d948425c830114d2f02c57184366880dd1620f53d407307903792c41593a40cd3c505ddf902b2844120164081adb03f49b81ba2600b2d6204196801ccc20080fd80309b2008039)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x27acd809c3c9ca095ee5027b11230f893d6b2c9d7abc4d8dca19dddb89c386498073c4b08e0256d57926040880605243cc051a376e1222ef880605a47e97c18aa75061bf544e1e4c3d048f2341881173f400fd168402a0d18aa1701fa2cc89a87a43aa7e2134628593fac7e968041a6d103f44c900c0c47e54b23f4bf81f01130f412387909c63b09af1d41440e183f868e38c2e10c31cb12087fb80072c45e3860fb1a39db0dc2ed46cc4703471c51a9f5307fb80468ddb633bbbe18a9c10c899a862a63226e30003f45a8b8f64c60a07a2f637c16f1470b8c7385bc45c2cd3ed15f9e80a912a447d2e6296273142f5989c3c944e1e4826e30103f44d0959d2843908a24628712309e87fc4c447d2ce22718310e4208803a684059c41ff1300f690f07657643809721b0124),
      (45, 0x30324e305b9397ebf04bc11f85dad722ec7b0076264464417a3226622dd44d8c89978b139045cb8332dd755936820c644cce4b14392d6f8896b7c20b3226c588cf72ba29f95ba1d8aacedc54e93c2aa964153a4f4aaa56654e8b228b1bd8d1c71c3fd69651685329b05a9491eb43fd698504a0b19dddb0c54efca0939a3050a828b1bd0b7850c59a7cc2bf3cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0xd215c66831eb34274a99c44c0cb22a26610d933087318e3ce4c91eba648f5e3247a49964548c91e94638f2331c79c18e3cdcc5016461efd2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x114a3b2932e4c4374d9248320114a3b685e3c54528e72457c20f619ee915f1148089b23d36811475368eafbc4757dd235baa914744e8cba273a9d15a2c9ad9164d5a85e420451d09a17908514740e89af1344d758a22e7b10dd7e686ee3b43b054a1bb8250bc78c85e8e44219e1210cf1507ddb67f6e01411b93a06c939005f827f6b4c3f532f1fa9988fd417a7c2eab3e9c199f0a26cf639047ab02d3cb4be1e24364f121cc7760fd3a9d569db8df8ea74e861efd53a6a751ce3c98e5091e7103103872909bd99dcdcc8306de3b030f7e99b3bb30d67b666acd2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x458d2a9dba25d6f27182f63cd17b1e1a17a57d40ca4885e9605b5727ad0a7e9139a2ab5e8905a14fbacf18510bd1c2b246144b17de258bee92c5f7c962fbd4b17dfa58bf01633d90b09f1757a308abaa6250bd1d4ad435a53a28ba70e7a95a86aea7451153a1f82b07e0c5ec78c9fb3c25535f9aa9b8ed3873d82f68e44fd9e2aaf82a554dc12a9129853a2772866eed51844ca8c22553a2822a308914e89fa9c382d53056f89c3cad4a1b26a40f4a4b88a922c69751653e69f9e3c51af7aa8d6354edd1089f9e2c5134042866f15435ccc86e3ce4fdf290bd8f113f677c85e94842f4a5a8194993f676e85e94942f4a6270e8013870629c33424f4505a2739e11362449d5c7e42f45d270e0bd0dd1d48f29894de308a680ab93302489884b94b88a8a5872652a28e6940102),
      (6, 0x5ec78aaa69b25b5726233473919a3b6b88c80)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x39c7959ce3c90e71e4a738f275e61f82eefa9975e38ab9c7ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (33, 0x8b1a6d64cd330bd8f3d889ae4c44daf62269d326a7dd90d120c44d1563b45931b4acd1e9b628eafc0621789b10bac51653febfaf5a5fd7adafebd7111705ec5dc7e17b45d31139e1886244c3521e3fb898308264582b55ec089af5207a4afec6957c5950bd0288)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x7f707ebf6e9d1fb755afc267d7ddd683c98df5f3a576fae9527ce95e3e2b2a1ee634af616665a0c113d46f15117062f52e664459a13d3a021e7bdeaf3d8d57934420bda5245ed29888ba0017b4a40bda52d083c58841e3c784d2ebc794990bc788f0a9f34219dba10cef9087ca485e3ce66b44d3bda59ddc908aee484172f09ebb58c04fee262ece74a75f8c1b978a1dd511f8e90f607496b939f2bddd1b596e7a7b1731eaf39787c5c92260aed14971e4c3b88eeddc01b94738e1970c1cf1fa999dc04106df94393d5818b789b45bbd132dccb406e65fc372a965aa1e72a40f5e5207aeb6ceb41b4a578da52bb6cd33eb61a548edc6fad782266b02719ca1239aa1e6ed50f386a295b34b4adda7ec42d2d2b668ccb4341a4dd9f35b6ce198466b44c3305ac59609b2ca83f6),
      (60, 0x784d36a2736bd139ae485e3cf5a0d3341c4e319353f4f2689717b4b024cb93c5ed2bef09a5578f2922178f0d0bc79b06687663b49eb1da4f20b8a7ec6d2c86373b723d36d11e9b5c8f4dab4757df23abefd1d5f7b04966664cc1140c7b22043e2f01498747a8a4c0251cd1d3932aecda0465d4dabb36d15d9b56aecdae5766d8bc29ad85ec8422f6420785356a32e81d197426f0aa0a4594fda2ca791e153c82f641f42f20f3c2a7edfed2cc85e41f7854ffbdcbd6dee5eb4f2637e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (90, 0x264377717b82d5e62772f313f5798a093192989821124c1089660844d18159468345acbf7acce9a6332e69739331174b58c0259c4e674d38293b9e84998a38fd4cd52bc4a989d8e7388eefa4aa7db2ae37c40e81ec4ef64e53941729c9cd946cd81d34efe4ee79f266143711ddb4954f9a1dc6f481d0a886d506b41a2d23ca87b244fd06834599b73face9a85d23e8c586153f48992c643a7a9203bf28ff079341a2c63ca78b1d59a28e24e947128463614171aace28d474d37e2382332b291820b5610aecc5ee7a9798a2ebcc5118b61ad45b0d5e2bc45f15e2418a711c441b80175e38cbaf3b689c861c4a2ed623c1fd11e0fb8835a5aebc71e1fc16b0ee37b877429c36c0a575ddb90c4c058585df42b8da213dd9708ca7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x4d62b7e691b27339f83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x9cafc84eb2f9e72aab5386eda9bf905cd835626c1abb360c59)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (28, 0xa2a821d1542be8a8e5883e41a39c6cb510c1b507d255430af8a1859050c1e4e84b8174243e9a0b7ad505bd6682deb7416fada068654d8356672bf29360d5e9caff34fc431a7ca5d13de9399b062d4f23d7272aabb3b84e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x40e7a72073d368a8e6081cf7040da1ad1e2b2d07d25d46a981)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (20, 0x499728a0fa49d8dcf2b021ef7804a34d38d9be9fd9d4fdba73a7181053499e69959894b9f4e445cf9d28b96293d048841e3641f4933b920f907d25148e755)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (8, 0x445cf8d4b69ad07d25283e92f41f495d4769fd07d25b50f3ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0802
