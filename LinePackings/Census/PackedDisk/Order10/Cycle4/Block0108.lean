module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0108

private def images : List Nat := [
  0x129f301229618128b44879566491809b84682e42520066c1c483933010ec509247026c3095189180508c893cab1ba5061808991804b84682dc46013011a4b7890a301848480c24cce8a46b2181063a4b1a5e6940404918a1acb2741a801a4c8a4041adc60114c9ba271a6517a4041ad86891409b046724125448c79c6999140638468240c54c8e89c698a1427c806696066c8027a1449a9828a006794045320e99c69141130196e61052440065b9840184f848ad5a40c24c4a3c5e8991c0628c2444403124a4b22f9246c8394401a691b20e51006141730192e6100e9ac462b608149b00196e491847024a3091123970019b240a246024a3090f98082819487b544039938246791a0e10184522467a0028a984999b0009e85100a136322bce90284d8ccaf3a5d34c4043b14284d2e010ec50a403110262a2f9412e010ec508126444a3bca89090a3018474010335d32ac690204f848ed2ae040312e54ce374266201025322a90880419cc911808a8c243c0e240465c9a88ccee53124008023208a7ca2c3424e1012462a0020a46521ed2ac727b60602010748465b4a8300449418e4adc48018a3091302852231f13a608908c05118e100c49218a8bc045310271a1200906511cc9c44021a487416d64e290106b71a646022a3090f611c09a8c24440674142920ad0284c8124e3a58e9a4041ae060094881a4f2b4403124a73131011808a8c243c040322a72467100869c18e4ac487c8048a9860118a121f28180c248468b9680308e11a705a0403110a732710184e232135a4023208a849ec0114c11a6e820024188c83a6a341b2009e8511845026e11a090399311a2b2a052440066b9640399011a6b2a250719a8009455100e9b20919e445022c119c9921427c006695440418e924679c1c66a0025140e34c8c82c69009483424f2b408509f0019a50246c839440180403151724679101153d8919c0c910c25220e1cd704b9a60100a23e7169c6960082928c883d8020a2a3224f600869b84882c440322a74d27008ca9b5057c5691ba50610065100c8cdc919de402a33624679100a7c58919c527a8048a58662a4220106839c403133544e3700869c0486ae2021a6e121ab,
  0x710138b16919dc404d915a467610137c56919dc404d4c82467009047194c8cc8a9022c119c91008833a506ad4404df16246761013545c919c736c16e418041adb274106010460411272da51cd3063966010c2029e864e25308086c951794695c9d0698042c9ae44166008735c18e418041180e6c13359446039105cda5300448394c9a4c2029e864a25800c44098a93d80219428224f300449b94c8a408141c6934ab700828194893446041a8749650184e9b20b2a4061323372ca9308086c152794460391064d650185063a4b2a4061399382ca9800447194c9a41283c8a69c69980447194c8a40c74d44824670184f9b6255a4403124a6262f0184f936255a6440394c824679100c545c919e640394c824678900c54dc919c119a48c19dea8900c9a9c919e440322a72467]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4320 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 6, 2, 0, 2, 0, 2, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x21308042612084c1e135b602130880a3b007296c0e4cb01ca5a830c480513d40919ec0d561015d1c035022057558051d8801a0f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4321 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 2, 0, 2, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4322 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 2, 0, 2, 0, 2, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0xdd2aa1f7cac3a198859a350dd2be1ba5703352781a83c0cd4a41668982cd12052a32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4323 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 2, 0, 2, 0, 2, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4324 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 6, 2, 0, 2, 0, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4325 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 6, 2, 0, 2, 0, 2, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x400bf08004a11002422004440106880060)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4326 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 4, 6, 2, 0, 2, 0, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4327 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 4, 6, 2, 0, 2, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4328 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 6, 2, 0, 2, 0, 2, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4329 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x1b48e0697418ef41b9de0213ccc46799888ef0119d703a184c460e74200d41b839d0603404006808c0d01089b27e1364fe24c7e8e4ec39c918d390b900e43b8e264b1b8a9936b9066ba40c1ce849a5cff33c8e2656114c72f1186c782f46345c8ea01ce85039d0b2de64c58c89cb191415c3022a86085213a01c6e1838dc22022ce511a886696513c6f51c52584c935866964929726249c980e44208e75591c9ec072216442c488694c1011652022c03f1a0c685250d0a4319a5aa3f1c74669610f27041c525a3b1d646d2398e29320739fc0e740c685248cd2d419a5822ea4806d2378d0a41162f0c334ad06695e8cd2b816300e2ea48461310839d071752360e741458c0301a37f15414829c9484d93e8931f9),
      (96, 0x34bd2e679044d2f4a19e410405aa09ab8446d5e48da46d4f599e0e73e41ce771a5e9a34bd3a697a60d2f4a99e412405aa236af206d235839cf24e3cae697a8d38e8419e40c33c8169ab6dc6d23619e40f33c81a75c0d06d2349a5ea14a4044697a89016ff1a5e9e4c4ec4978b29290109e65ec3ccbdc978ab4f32f59e65ed3ae07694808d258171d703948d8ce3098746131023178d462f188fa1381ce7a01a03f4632768c64e40d02301a03a46327006810505433a2daf633c93e899eb50f6391324c242c33c8587150aac88391090722080e441c1c88603910d073a0282a1781ce7e1a5d0134ba08697400cf23a1a5cfc33c8e480b56cfd82c9f685e1b48e87bb56c1ce80039d0434ba106791c0cf2371d7035),
      (96, 0x43d8e06790b50f6361a5e56625152c38ab4f33009e660343d8ce87b1b50f63430123747d09e0680ed18c9b81a0421b2ab436556d7cafa2f95f6071b8aac54c954a89af95f5562a620e43cd78aa52f154c0721eebc552d78aa6af15475e2a900e43c578aaa0390ff5e2a9cbc55441c8808390f45e2a9ebc55481c87c2f15505e2aa60e43c9742abae44da5c8812434ced62de92c5bd458b7a2b16f3d6b084a02d585b3f0a3691a81ce78ac5bdd58b7b6b584216b083acefc81b48d0b16f5d01700ac5bd55756bc979414f3322a5e4a2184c3c75c104eb81fa46c61184c3e8faccc1ce7981a33e03468c068cdd590ebaa94f95529f0a9b7806130e231a6d4634d8a74ad14ac03a8d8045052da0e73dcd2f4c9a5e9c),
      (38, 0x869bb3299916532aeb585d190ccfa1ec6343d8c8b16c0d6b0b8a1ec6658b5f687b195872511e665243d8c287b1891f59a01a339034682aa53d18d62c231a6b604d1669794cd2f2819e42e43d8dc87b1bd80faa20a8ab34bca8697944cf21821ec6943d8d487b1acd2f2b99e42b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4330 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x1b48f83691e06d23d3daafb4d5b70f5b981016f90dabca5756daeb97b9d7311b92c9975cc0630989461314bcf03979e074f0c115236340c2626184c548c5fa118bf3839d0f0340288c666518cca81a01046332806805d38f4d271d01765a5e3691f5cd8240da47f77556480b7e9b339736672f75cbd8ecb265d73008c262c74e05ce6c115236368c262d03501a0e74440cff7019ff2033fd6067fbdc9644b3660471e054cd981918cbda3197a70d1f0df83c5c337ab7e0f26eace2dd59c9b4659368cb42027be404f599f6f10da47e6d1956cfb795b46543666756b29f2d35769aca7a34d5e167dbc0cfb77dab62c0c262b0355b00e74400d12f01a2630344b2ac8765a6aecb455d467dbbccd981518ec8a31d90),
      (96, 0x68aca610597958a9a8d960d1b2c1e10599020b32839111562b58d1577860b30ab15aa1b2c163658306cb070d9610082ccc30598820b338c16630722200e444958ad6ab15ab1b2c2236584c20b31041663072228ac56bc809d08d955c69aca63059781c6e3ab153469aca410597558a999013d01b2c24d3577820b30839113562b5d0857d210afb418ef6862a8f0c552214687b59513842beb063bd538e954119c27e0f3102466a048cdc00f2b801e58ff19f1f83cba71ece4e3a503691dc6d23cbea9e7405bf0faa8495d5b7bae64575cca430989de781fa46c62184c500e74380d10b81a2115643b0d15769a2aeaaa6ddf184c488c771518ee229d2bd7c52428c772d38f2a271e9d4e3a08f6abf06d23da6adb9),
      (81, 0x271ecd084c621098c82130b042617084c3c10989c2130f842628084c7206884c0d10d3455e1084c568c770d4e95c042621463b949c794d38f4e042635084c6c1098cc2131a04261a084c361098602130cbae5ed084c441098b021314842620084c461098b4213152317e6084c7406804518ccc2319930340309c7a6421317842630084c28109855d72f5842625084c3a1098982131c019fec033fe10e98121d303231979894b8512970e203c3368cb12027b21098b9b46550426136b29f0d357542130e042624084c6e06896c0d13034d5d4874c0a8c763c6caae8d955e082cbe1059801c6e42b1536)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4331 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 6, 6, 2, 0, 2, 0, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4332 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 6, 2, 0, 2, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4333 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 6, 2, 0, 2, 0, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x34bd9c697b32555224c9b039937bb3b7d3e76fa899e4229a599c697b56635c89a5ed698d72a978be52f0f14edf2e3ccbfb3ebeee7b771cedf2f9cdc6b2f4a1e4497101a03e4632788c64e80d022cdd21634ba50697490cf246caaa4f9a5a19224dce64dedc8596090b2c26974b6635cbb0e1e290b33121bb8e42cccc8936403403f2164ee3c19b4783378e02d72f43a258ce11a5d2394c8032aa936531f44894ac9304b526096e4805890116d1a14a4342938669630f27031c525d224db8685280cd2c590b2aa3429305d4910cd2b119a5742ea48e42cc7c8935f0346f92164ca3c19a4783358e02d31b32f236658c6ccb28d99683f181e2e52945ca4a8c8d0719181e2e52845ca498a0f306974a8d2e93051e37),
      (96, 0xa6dc66068859a2ae82a6ddd463b8ca74aea7acc7cf59909eb323326f51ed57d512d1e9eb3373d66729b71a4c6b7e75cbfb3d6661c964dd36e359eb3334bb8f65e93901a0139eb3348c665a64de93b2d31a25a661f7ca43ef9507df2e7659361f7cbe9371ed093dd0fbe60067fc68321f50643f4632f81d0cd83a19b87433aa38aaf4191528322a8743320e86672f4b3db465e1013e6a25a64da32d43ef923594ff69aba01f7c999f6eed093d40fbe4e068989a6ae7d0643d463b241d0cd03a19a87433858b882b1710255524ac5c485ac27f34b33562e214c6b9a4bca6a79993a7d7dd4e6e339125c2068cf40d1a2aa94ff9dbe4c8c69b94e958be29234634e52f36f4d2f669a5ecb33c8472aa90a6967dc89328),
      (4, 0x993882faa792635bfbae64e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4334 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 2, 0, 2, 0, 2, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4335 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 2, 0, 2, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4336 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 6, 2, 0, 2, 0, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (78, 0x2b41d75705d6ae0baf5c1762b82ecd705daad07e55a0fceb41fa5683f8ad07f35c176eb82ee5705ddad07eb5c177ab41fb5705dfad07ef4e10b29c216d38430a708634e10caa0126d4024ea804a1500946a0129540065a7084b4e109a9c214d3842aa7085750092ea012654024fad0faebc5562b8930d71262ae24c75c4992b8932d68839ad10755a20eebc93c2f1559ad107f5a2102b8933571267ae24d15a20f2b8934d6883dae24d55a20fab0aaad38d4da71a9d4e35429c6a8d38d52ab95a3542966a852a538d49a71a974e3532a440753842fa804a94e10a29c6a7d38d4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4337 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 2, 0, 2, 0, 2, 1, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4338 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 1, 0] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4339 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4340 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 3, 2, 0, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4341 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 3, 2, 0, 2, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4342 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 3, 2, 0, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4343 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 0, 3, 2, 0, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4344 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 3, 2, 0, 2, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4345 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 3, 2, 0, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4346 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 2, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4347 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 3, 2, 0, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4348 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 3, 2, 0, 2, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4349 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 3, 2, 0, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4350 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 3, 2, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4351 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 3, 2, 0, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4352 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 2, 0, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4353 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4354 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4355 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 3, 2, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4356 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 3, 2, 0, 2, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4357 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 2, 0, 2, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4358 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 1, 0, 3, 2, 0, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4359 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 1, 0, 3, 2, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0108
