module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1057

private def images : List Nat := [
  0xa45840592674d63b458404d267556364d4405a22451e7bc544051e2449a7b4544051e2449a7010c243aed82eb385c8013aaa64ce9120c024aee8556dab00480952321f6012ae4de035b6469d98a13aa0241272026c4d5c35de063400243aca23275128c0222d0951af201cc4c2435de86201954ba035de460104aa1a0d44aee8580461a4a121f5010c2441d495d6cb4d8a13aa024127b408013aaa64ce901194b88d25220e231d3a8150309167408015aaa64ce9011d6a89503224c008d0a9153732c84194205a8464e2f41942052e464e2f128c02424c75e885440460a8e32257140803290e65a9290a06056e47256d04c467119042a96809c605aa464d2b010c243aad82e760104692a8d43e36120c0242ac74d77128c024a8e85da84ba5025160359a350880332b07267600a464560dbadc49028613da88957774ef55c0c56a040b3004709503225410106a3e376966a201424467679eac00a06955cbba5847a14205a64654f10126c4c6c33be8a012cc9d1478bd02a214205a2464cef9b0047095032296638048095232296028c244a0da5dc45300470a90322570110234a906ddea009c4656095de46202ae4cd833c6ca2026c4c6c33be8a83af55c8c56a04000984555d34de0664c047095032296202ce9b1478d102202cc8d1477c90233840242ea449b57540461a0a12257128c02228e849b6010c243a8b85a6c202ac4ba035de4643d4205a64654f1010c2442ad95d6e6548015a2853cf3a350205a2454cef5500460a4e322171208032a8e65a320110235150959ec0110234a8e85daa2394cb020811a555500470a50321b71200682ace23274202cc9b8cbac1024514205a2464cef102067490dbd1448380461a4a1229723156a01c811a13b3e88149a034165030467129042a56918402520a459ae5300470a9032256140067224c22a970380461a0a12255128046224e342f4408c024a8e85daa8184024aea451ae1200682a8e232d222802432d033a7401848911d4532d0102468214fa59843010254a0da59c40104aa19d2442cc1010454a0da59c6008c02424c75568bc902051e4544eda4902059e4544ed342c0111c853293b46646014e3091464ea4701503091633ac20220454aad01146141c86deb3011823224e5c2b711812855ae4dd6560086141c895aab3004c2526a7de294094604244756ed4cee4601ca11a157d2c850a4401a0d91a020290465a8f10090356ee9a56d409460424475aad100ca256cc4ce2f819c202244552ed9b2a470150309169090603a0465aab8da646014e3091461013b452aa3ce37101564d2ab44e38d2e450188119d37009034ae2451ab,
  0x656d38a8457a0c0012ae9a6e71adb00194243e8d2c67675404608d65225000a06936ef2ad354cc8cb01ca11a1583804608d652292b248ca01ca11a139a48ea819030956120c023a0c9d577120803314eace36b45547c8456a0c00248ca01ca11a138cd566090401a8f64e978a8457a0c00548e9b1478d902718801326ab45350588c4ba035d646040469214fa5984a3d1650a4401a0d120c023a0cb4d750448aa0188119d301880131caa4533045546090401a4f120c023aec9d5702018e4cec33c68a202cc4c6833be4a010c2441cd5d676010c243acd5ce3434002411d453276120c023a0cadd72128c02424eadda801046722576c28a338402224ab51b001046922cd7d22a010468228b6c9f601046822976c9ea95d02051e4544ed202cc4ce833c5ea9c48ca814e309160128a15e286bcf31024643ef12b57510206936ef2ad3520142446cf3ceac012cc4cdc35d6061018474ec93c68a1010693e8d2c6ca102468368b2bec851040322906c9f610144646d33be88120068115673292228024199283ab63380460a14522560588c9b8558190a7248cb020a11a5522802419d4942ec0408eab053b290603804608d452250120069119583aca1480681155732c80088ab31d34d606102468350b2be9675a155c8c56a040752d35c0c56a04065a938a8457a0c055a917c8456a0c0320025121663ab2b448c9814e3091464c8ea81503091604c8cab8cbbc1028cc8ca814e30916546977c8456a0c0010c2441d26dd75011023424e5d5b700984546af3cd370448c9814e30914b448aa0188119d3338402220aa49b7010c2441cbada6c010c243a8b9da2c01046822cd951ea64c8ab01c811a156548012a28b3cf3ab656819040094f9b2978a8457a0c0120c023a6cb4575b308aa01c811a13100ce5c2456de880308012a28a3cf37308ab020811a55b308012a28a3cf3a588a90188119d1120803314eb52321208032a4cb51f0011023424eb55aa0104682157951ec408c02424eb55aa81840222eaa49ae101068494fbd18495d546090401a0f808c023a4cb55689511650a04019cd101446510fbca061380661214522561300471956822546588aa01c811a13128046191674254140067111662a9295d1450a04019cd0508a90188119d10491450a04019cd018402220aa49ae1200451a1663ab21010454a0dad9c6008c023a0ca4d68138c02326ab4535100ceac10dbc94404902051e4544edab80461a0a12257b51481322023a674b98405a62552279b14405a22451e79b1c40552685d637258405a625522764dc405926855631200682a8e2327764dc40552685d639a58405a22551e7,
  0x110234a905b5f7120c023aac8cd77202aeba66b19e2c010c2441d26aeb601046722135b6b6010c2441cdaae76010c243a6daae36010469228b6be3601046822555b5f7010468228b935f66588012a28a3cf31288033990bd5332026caa62b19df6b4dd55c0c56a040128c02424eb55a85088033990aa676bc5546090401a4f508803326eaa636010c243990aae76008803314e9a6340126c8a6a71aeee10286935f759628009c682ead2a676810c0152487b57751040322926be360588e9b1478d1027c6c8151a034965bc246051a243cab9a48cb01ca11a1501942459919d5c41280461a577428800acaa4d913a5c4ab804608d65225004dd55c0c56a0409c48ab0188119d5012ce4d6035b646756175c8c56a04074ed55c0c56a040a45566090401a4f0588c9b8cbac10205048918978398a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x5eb3902d9dc015de480a139204c895c2644b2129eb108ebdf040b2801f4da60eeadf07757103590d405d2f807319d008d8c02ad0d81dd6200d63a8065b8a82dac440236340acf71036efb027aac410605808302d0398d101b6f9c0db7cc05b1a00265fc0132fdc023ab8011d7f01e30200b4fa4023b06004e38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 1, 0, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 5, 2, 0, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (53, 0x36c6ec1aa6dd8d2becc6712c4325d0618e92a8b99a3060baf02fe33a1733338b99a2844609c27d4f213f4f788fb2d44460981edc0416c8420b1bcd042a9822b4e0615a71989f530455ef5e1c53a014c3c38a0e8c44fa9de27d4d513f4f588553bc4c1ea82075f912826f893400047d162222a1510aa19081d7a83fa87e1ec3e20eb9da8713fd43618c41a826c0c8d91064762c323640181db60c8d8d0607688303678181dba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (13, 0x36c69020ad7e9012b107e4df43e63e01ef4b98f085cc60ae923beb421d393c0e5aa04716dd237418a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (11, 0x12289b085df8442efc823f6b391980188aa17844deba2177e090bbf1c876c6c42efb6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x42ef622177b096bb3f07cd2da5d22602e75260dd05fc85debc5bc79c1f34b4961b35cb5b83a5978432c2d478f9a5ecaee5b85661cd2b30e915719acab9f4c4ced802ae9b4133b5f8a9ce5653f533297b619450a90a0e5584f653126b30c139ae709acbf44ced8525f9b392fcd9894e7ce4a73e324e94112749f858e4082c7201)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x32b571191aac47cd2f863b02d3163991853dc4c2686c49d28430758897e1e50bd633a5eb1a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (51, 0x1e88f18b9d49a79f4f72177ae9e35b9c7cd2e44ced7c27b29f133b5eca9ce527574f03bfa3a93d951cefe8e876ee6b3aba7d933b60893a5002c72052177e010bbef885df7a42efb31b63518f98fa4e9c63273bd861f31f29cbcf407842443057471df6fc1c7d29472d4aa70eedb37b7008c9741c63a4ae6c7500182eba1b9c614dada066c74ff34e7b79afd3c8d4c6ce2b4e2234e7b89a3d3cccfc964663eae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (63, 0x21fac090fd5a889696f43f55c22112711088fe87eab940aefc20397d502bc62815e433f276ba0578bd0fe1b6855e0c4360471dbb6690d82f0855e5440af180c15d9c63a4a884f1aa182bda213c68909e34a84f1a9182ba00efb54d09e172396a1e412b130c7494d06b5d082567f40adee2056fa502b7c22b48434071f3a038f8901c7cc80e4694072358ad211cfe95647e4bf63f25fa1f70554fb82d47dc1a03ee0a99f705a0fb83247dc19e3e4eae9f27604f93ab67b9db63e4eaf9ee7988f73cae7b9db5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 1, 0, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 5, 2, 0, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (93, 0xb22efe598bc72b8fa3d645198b121a25890d22c07a4d5f6728adb8685719e0ab6e1515b70c6adb865549db22b1ce8556e174aac5314645b68dcfc2d524688373f0952dac2aa23fd86e7e5ca5b5931b9f968dcfced4c7e2e373f3c1b9f908dcfcd54f0606373f1852dac78dcfc5d4c69f6373f1a52dac80dcfc646e7e26373f1452dac4a88288148287ea30f1251049fa8621854310c6a186cc49d73ca82c5992b965c9fe8744f143624eb9e1275cee9ab3484ee9fd273a0c12ba08e9baade4dd56e26eab81275ce09ba64e4d59a3265410d30161c97e9204b0e51a5871f91f14e695cbe54ad52124eb9d92854e893ae7548c15824803f12304a690025346c0fc23607e91f18268e0bca46c0c6a322e41191728181e440c8e15a2e3c1d1402c88a0162)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x6d0e32b687191b438a6da1c526d0e2b3633da5b2d432b217636c67b33633d89aa87b2d7d0da6b39bbb550f9d77bbfcd4f73f69e434b4f21999feca8c1d45560ef573034d2573a3bcd26daa64b51ab25a8c1799d5ebbde595e67502ef79457be0c8cff6515def0b2ef7825a3e69ace76c0686217b4310957be5aecff655671c3e338e2019acf12c96a6666a973331d899289d1a9431de4a086632da43595ca2095a88b64b535325aa4992d4c6c96a8f5ef89bb11703190eebec7755c5a41e8b1814a18ae6f0c443ea61e8863031959818caec2c36560e85630742b5819f1cc0cf8f28392e2fdc2f49aca744d653926b29daf98b789aca7abbdbd35dedfb2f7aa49799810bbdc0c5dedfd2eba56d73a366944e8e4a18efae18b8970c5da95a8365b96d2ada4e116b7146b483bb),
      (63, 0x122bb0c915d8ab22f075e67612ef78fd6451aade3a085e6761aef7975bc7094e1abc870d5e62ef7865c1d732bcce7123f6b5b9e8151bc66dcde3a055e67632ef7971bc708ce656b7732b5cb951df1ca8ef4de336c5917812f33b1577bc7ab228d17211673908b41c63dcce2af7a5e675faef78ed64528ede3a145e67602ef796dbc70e4e1aff570d7fcaef7861c1d74c43b7df21dbec37e7d81bc674eddc3266e5208b6e8c3d5b7078adb85556dc1bab6e1295b70beadb83656dc24ab6e1795b7076adb853)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x4ad40441e0daa0f07aeae3f4e797a71c1879260bd842f2f4cf571fa1c137b2607a6c4ecb86d765c3640bba7a05dd3ab31c4228a15440bb98a05dcc25072807fb916bbbacfc9acb464d657280f1a9c00f338a0e53eff722c26b2efbfb7365fdbc98f463547a31a9bd18d49f6b7f6fc6f4f7ef88b3f1bd35f6b812fa65397d329c3e5d39df2e9c4c97148782dfbaf7a9a9f0c618c9713776eeb5aeba571efea769431bb4ad40e3dac715ea5382f463557982422b8fd15e5e9c4f171ab571f84ab8fc1de0b814f05c0977f4a73bbacc1d97410ecba14598e292cc7145d97094ecb872622f2eb11796dd97092ecb87176ef26bb77931db89a8edc4d3765d03bb2e84d75c842bae4204a18e0a50c6fd2821809410be75c789baeb4ddd71e2aebad397500b13a80581d309a4e88526),
      (96, 0x8e31e2ac85e1d663418fc6f68590baebe99669f4cb40fc6f527cba72be9976e32d7731bc6638de33246f3e7a379f3e5661ce2b30e7ab8fc1a32868917268f765c1f3b2e109d970831ad7f281774c46560696638e2b31c438c7742463ba15bc7c9102ee588ba5513b2e8156638a0ecb846622f2e3b2e115dbbca6edc4da8b9356c5c9ad92863809410bf8b0434c5821a9d402bf1501fe7d3320421ba7229999714cea389f0bfc4f8629f4cbb3086e9b890826448425592e0e71177e082ec3341761a221eefd04d46d826f6540f4d8e1eb5dd0f5afc77759cbdfd50210dcfec9708464b83fc3bdec61aef250c62dc85f9fe2f7cbda15ed6abdea357c3153b25c19188bcb2eddd6f76ef293b7136603d12b01e3917bfaa13dfd4d9f2e9c2f974df84f8aac21b9f92863749410b4),
      (44, 0x945725ca2b931c1d6dce0eb70863285bf1bd89bc66d4f6a3617b51b2c9e7d69c1d704e0eb86863230c99bc89bc674b252edc92976f49279cdd980d71aeb58598d05bf1bda9bc66cd2321fa9190fdc887b5a4384dd20a1408fd5eaab6e16d5b6ca6adb64d8f5ac0c7ad5f5b4388eadb85a56db292b6d93218ca18fc6f60590bb0c31918a38c8a31d69b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1057
