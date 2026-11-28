module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0084

private def images : List Nat := [
  0x114c11a6e82192890c05090e7498430142441d2808c05112c01186122707a848928048b1c6019c412a326a002428048b1c603a261018452002820047a98612a48019b071004638465c2480124c1196e821d3610c05091073006848ab1a5d3301848a46b50a4c0112e81804119d05cd2c849c610184521d09984061148001c2301444b000408c06116e001c6101845204803a502b4ea12808940af3b0c07088a9c52c10106232327a84803a132b4ea0104a730f34c080638465c2480114261a6e4c4d070102928ad00948019b071002440065b984008c4429f26c04880144930ef00904332335b802401448b0ef0322430142438003088a7c52c02202301845b800208c86c16e1214081a6d2bd849b8065c102748c0612291ac50401c69acad730069c0ab1a502940065b98480a4e0192c51002838064b14463a643014244006111cc4cd7001046639734c45070104928ed7180c84c6b2a002510ce4cdb0038c0612291ad10908c06116e03a02301444b080509c66c133849af120ea20102502069b4af74006648ab1a6706bc483a880000826196e4c44a401849b8f1011825226f3c6487c44a3b0802018a309e8940043098a7c53312010548af3b1f2434d01ac80819c040a6a2b44802a123bcad9410d3386b20006209c86c1730094041a2d2be0e301849a46b01850239734b080609489bcf1011cc128f1920c0111cc4cd70100c4429f26c0801198e5cd310104c549313bcc08088a7cd2c10144339336c004129923c52e00888341b35b8022190e5cdb00410d3386b20000730043a902000c0611e91ac80131524c4ef2004a648f14b8c2021d05cd840184c229f28200a230469ba08008ca7112c9c144048486c1c60100a121b07188c029d31a60600886441b37a880530469ba086100e548f1408c0238486c24a0008c1196e820403208a7ca2c10088339738b080609c65c133010cc129f28200001840611480000d120ea20000020cc1ac803080e2313192846038886c24a0100c1196e82040321d02ae6c0104c428ef9c004128cc4c66e0000b330692024e6c0ea01123000825222d3bc023118a9bd312014261a6e4c5f26c0ea011230104a332334b800101047a8ed,
  0x1220071a6b2b60e988c05112c40810338ab9b00450a089b4ef30808740ab9b046031d32ae08008c8229f28b00f3c12c01163000c4129f06a0061388c4c64a8090071a6b2b406038482b60a00808338ab8b040311c86c1730090071a2b2b446039102b64a30808848ad5b80a248486c1c60308e34172409d199840611481180e84cab6a046049d12ada8909005122c3be08908c06116e83a6610184520c013a505b4a8149100196e6114020a487c4ec1490a0122c7192b1ce2e0118714a08011ea618c013a135b4a88a4737b00451c023118a8cd2e8bcf24b00458c00209487c4ec03cf14b00458c0e888c05112c024717b00451dd3818406114803a0610184520d2820027a98474262301444b110918407118a02052228ef8b044029123bdb033a0040a4a2b44a801069b4af019c0612291ac10708c05112c9360f120ea2004a402069b4af30812740ab4b0ce801029a8ad12a4041a2d2be4f434d01ac8071a00612691ac0020a085b4ef11008848ed5b8023124a6bd31008c4629f14cc48801449b0ef100ca44a2f2b5c4048d01ada850082921af3c446021522be2c11810448ad7a8c2041d32ad2c100c8849ed2ac00209486bcf10004a0112c718003bd2c01163000697b00451e6f3c5aa009050008a121b0719420124c3c5e80094c0112e818041198e4ce2a01048548ef8b0001188c4c5ea12806920af8b24e62cd02a04000048228ef8b000120065b9840018b338a810000018482b5ea01046531317c8041218a3c66e001cd120ea20000434ce1ac8020046531317c8000104a3bda801882821b25b902928048b1c683a42301444b080728488c9a682266101c462880628487ca068ba661018452080928486c1c620152121b071a6e808c05112c010ce64c698aa6e8984061148]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3360 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3361 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3362 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3363 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3364 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3365 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3366 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 2, 1, 0] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3367 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3368 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3369 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3370 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3371 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3372 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 0, 0, 0, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3373 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 0, 0, 0, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3374 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3375 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3376 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xc17a41787c82409a0303bc04181c061bc003093)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3377 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x3b08a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3378 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x344e40640c60be3a0141508245f68449cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3379 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x20c2303f84607308e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3380 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x1abaca312be0625838ccbed18857c2e6dec5ad170af11514939026273048eb2889a2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3381 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x1c054a380af87015790147f1f018c36c4547a1528ed47f1c160e382be07057a8db1d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3382 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x6257a8c42af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3383 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3384 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3385 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x22116d43a4ea0607800c0f22152c603149c06294904cd8a0526b3f621a7c8c8cf617f1e6cc43b3a62756a94e69b89c2c7737525c6c4db8d53819a1a2633e7066562d4c51e1984b583096ba5ea8d0bad231689c22c3576562f58ab1f394ea1e2897be4e2fc49a4df92b3d524615e47c2e4885ec90cbe5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3386 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x3448ac67d2b6686891408230c4ad51895bcc9221d9ad1832899c6491106c4d7d8f29fb1518b28a106517148a2844945c5614b8d2c229318149119f3825f689abcc910f95941ecb545d14f6b867716e542ad33065968cab1cc69178a9abf41d56662aab82f9570662ad2c55132a0a9bca54ec0e2943e549b2aaa2653d40e49281e144f06768fcb753988326aeb34cb570966add2801da4d95648a9528fcb351b48022f154)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3387 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x303c4062940f617c984b5623e170d7c261ab86934b0a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3388 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x126c99289948754728e91719ce10ea4d93351328ee4baf126c9a38999e49b25e9364c1570532ae0b255a574a26519bf1cbb858215287c893663d44ca2b7eb654cbc38dc8dd92801ea4d9905132888fcb311b480a2f1556c1028d82055b442db607f7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3389 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (58, 0x22a2d5c305c4830528c922962aea3c59c768aa25b1545ce188c4c4c66664914d0ea4ee2110543a93c863b030c7612143ed3608446c108b08086cd89a8418ad2828c926c4d2a04e41c007d87546f8ea8e2dfe14cae19d07e5d52fabae9f231fa368f67bb496f578d51b4762ae09f55a562a50f8d814919f2b275c1cae99726970cea25003c7934e4f1cd11e39a3bc724645e2acafd06db0408b608126c1026d81fd9dd8c0bb7108)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3390 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3391 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x1895c92117318a8c8b14cd0998541330ae57da278af1cd98639b2f8e325b75caf334c9105412bc7365186049f0d592e181210e4e44581484cd08fe1431cc34e3415cc630c0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3392 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x2182e64182a08305730c464668668418b028315c9332c09d51c63fc2a09edd72f1cd32758e6baa396748b98e90e4e711c637e3966fc7193417326fa27cd0393)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3393 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x312c086215cc303938619a143c30281869cff0a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3394 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3395 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (71, 0x16647ae9edcddf6c23afb0994f3f329081753db96a6d74f4b45d2f632252102fbc52914b42def14a053db9fa79fa14f6e66ee558dd1ce2ba21d1698319840e75ca90db8c10ab4c4e6ae13eae19bfa946e73dbaad6990c5bf2b1b6e2af45cce15fa0fd1851ead05596b4a529e7e55ad289b5a5196b4a2ed69455a60c76103a1665456c948b58e089a7b7434f6e76c166057d84da79fa74f3f3abb87dad313bad0721590272ae13f5519c1a4290b528f06a34c853db9aa7b72f4d8f8e962d62d321aa58a8b48521a8c28fd17339)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3396 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (73, 0x520bb3a7b729aea92abebe56b0ab6bd8c91482ed2f14a56add09a5b99b78a50b503ece78841cf1085a705df4a03753db95d11c7f78a52743481e78843cecfa99987571547dd7d84bcd0b5352856f330ea62a8faafaf977b1916a50b6e3c825c790758f20e71e411e3c826c790777b19031e41263c827c8cf058f21232ef0b656946c9867b8f215ebebe4e3c856bd8c8d7b191f233c1e3c849b4c15cc2072f154825c6084c686d2b86702a512762a8f25a642b6fcac2db8ac6273b1c3683983c6270b8a5e0f18aa30883801fd7003fa5fb18b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3397 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0x1b171a376415f18adae313c1c5030b76416169c68e194fb8f20b31e415e3c82dc7909f95a4f71e4276cf182e06833becc47078c160f184c1e30a5d2b6b7642721693dde14fbb13b38b4288eec84fdd905bb3c61373988edb1c2da01845d2783678c2ec4511)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3398 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3399 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x1cf1fbf1e3f763c7efc78fe1cf1fc392090ae04c75c1c627b6e397026163c7e9c78fd5cd19a31e3f5e3c7ece4826bc9049570263728abce51809c904e79209b724126)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0084
