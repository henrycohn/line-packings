module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0517

private def images : List Nat := [
  0x114c1193374192890c07a848749843022a121d2808c06a889011861217383c48928043c58e019c41293193402428043c58e03a261012c22802820043bd4c12a48018ad83804638464ae120124c1192b741d3610c08a848730068490558dd3301845452350a4c010e974004119d06ae69849c61012c229d0998404b08a001c2301aa22400408c07b08b001c61012c2284803a50595a712808941a579cc07088a6ce29101062317193c4803a13595a70104a732279a480638464ae120114261a13724d0701026494500948018ad83802440062adcc008c442a2f93448801447498700904331f19ac02401447458703224301ea120003088a6be2902202301ec22c00208c87b60b12140819d3695849b8061ae08748c06115148c50401c664d65730069c10558d02940062adcc80a4e018a962802838062a58a63a643022a12006111cc8a66b0104663a0b9a45070104649477180c84d2359402510ce8a66d038c06115148d10908c07b08b03a02301aa22480509c6936098cd8e1a406595025020674da5740066490558e5163869019650008261a0b7244a4018484dc7011825221379e697406b019a52018a30a2f448043098a93e2912010549a579dd34b0f100945819c0409935144802a1261de59c52c3bc0251406209c89360b00940419d16960e3018454d2301850239ab9a4806094884de7011cc129278c8c0111cc8a66b100c442a2f934801198e82e690104c549c989cc08088a6be691014433a299b4041299279e2900888341ed9ac022190e8ae6d0452c3bc02514007300419d48000c06114f48c8013152726272004a649e78a4c2021d02ae6c0184c2292f9400a230464cdd0008ca7122964d44048483b60e0100a120ed8388c029d338d30008864416d9bc80530464cdd06100e548678a0c0238485b6120008c1192b740403208a6be5110088339ab9c480609c692e09010cc1292f94000018404b08a0000c1a40659400024ed009453080e231698c846038885b6120100c1192b74040321d0695730104c42a277cc04128cc7a6330000d3a8402264e6c0ea1008900082521d169c023118a84de92014261a13725f26c0ea100890104a331f19a4001010463d47,
  0x449e23022c22c0e600c254105201c650a6d445426010684de5018828224f6ad424018484dc7100c4532698bc403110a9c5ed200c262a4f8a4041399382d270104c74e274ac40410cc7c66b10106239ab9c404608c88be4b7c5b23a8402260f6c8ea100899bdb03a8402262f6c8ea1008903db13a8402264f6c0ea1008903db03a840225f06c8ea10089001ae3a84022400209867456912200719935960e988c06a88940810339a55cc0450a0874da730808741a55cc46031d349570008c8229af9440f3c12c1008b000c41292f834061388c5a63280900719935940603848595b000808339a55c440311c89360b00900719915944603910595b230808849e56ac0a248483b60e0308e3406b921d1998404b08a1180e84d255b446049d14956d90900511d161e08908c07b08b83a661012c228c013a504ada514910018ab7314020a486be271490a010f16392b1ce2e3008c14a08010ef530c013a134ada58a4737b0c0228023118a7c6698bcf24b04022c00209486be2703cf14b04022c0e888c06a889024717b0c0229d3818404b08a03a061012c228d2820022bd4c74262301aa22510918405b88c02052229a77c4440291289ded33a00409925144a8010674da5019c06115148c10708c06a8899b22e1a4065944a4020674da530812741a55a4ce8010264d4512a40419d16966e4b0f10094571a006115348c0020a0872da711008849e76ac023124a835e9008c462a4f8a4488014474d87100ca44991795c4048d048d6d500829220d79c4602152695f111810449656bcc2041d369569100c88494f6940020948835e70004a010e9638003bd2c1008b000697b0c022a6f3c5aa200480008a120ed839420124c49e2f0094c010e9740041198e5a67101048549a77c4001188c5a62f12806921a57c66f6a8f10112300048229a77c400120062adcc000ef6a8801200001848595af01046532698bc041218a79e33001ec1a406594004b0ef0094520046532698bc000104a49ded01882821ed92d02928043c58e83a42301aa22480728483c64d822661016e23080628483be508ba661012c22880928483b60e20152120ed83a6e808c06a889010ce64d634c66e898404b08a,
  0x1f23c5aa2004810106231738bdf33c5aa20048819c04099251542920062b60e93cf16a880120023110a9c5ed8bcf36a8801200f3c5aa20048011c650a6d444c074048595b2008c4532698bc40520d0795b3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20680 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 4, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20681 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20682 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20683 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20684 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20685 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20686 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 0, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20687 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 0, 0, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20688 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 4, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20689 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 4, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20690 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0x305e902f0f902409a0181de01060700c378003093)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20691 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (1, 0x3b08a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20692 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x689c80640c605f1d0050542048bed0449cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20693 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (3, 0x8308c07b08c07708e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20694 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0xd5d650c4af80c4b070ccbed0c42be0b9b7b0b5a2e0af1150a49c80989cc091d65089a2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20695 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0xe02a50e02be0e02af10147f0f80c60db1150f42a50ed47f0e0b070e0af80e0af50db1d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20696 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0xc4af50c42af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20697 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20698 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20699 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (41, 0x22116d2192750181e00181e42152c6018a4e018a522099b120126b1fb10d1f23231ec2fe1e2cc41d9d311d5aa51cd3711c6c771ba92e1b136e1ae7031a1a2619f3831958b518a3c3184b58184b5d17aa34175a461689c2161abb158bd61563e714ea1e144bdf138bf11349bf12f3d51230af11f0b9110bd910cbe5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20700 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (57, 0x3448ac33e95b1a1a242810460c4ad50c4ade324887335a3032899c3248881b135f31e53f31518b145083145c52145089145c560a5c69308a4c30292219f3822fb44d2f32441f2b281ecb542e8a7b2e19dc2dca852d33062cb4652c731a22f1532bf41d2b33152ae0be2ae0cc2ad2c52899502a6f2929d81c2943e524d95528994f281c92281e1427833b23f2dd27310626aeb3265ab8259ab725003b24d9562454a923f2cd23690022f154)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20701 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (8, 0x181e2018a501ec2f9184b5611f0b835f0983570d234b0a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20702 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (34, 0x24d9322899483aa3943a45c639c21d24d933289947392ebc24d93438999e24d92f24d9302ae0a62ae0b22ad2ba28994637e3973858212943e424d98f28994537eb65265e1c37237625003d24d99028994423f2cc23690122f15536081436081536885b3607f7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20703 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (58, 0x4545ab4305c44182943248a5455d47459c7645512d45517343118944c6663248a643a93b44220a43a93c431d81431d844287da36084436084542021b1b1350418ad24146491b134a409c834007d83aa37c3aa38b3fc2992e19d03f2ea93eaeba3e463f2368f63dda4b3d5e352368ec2ae09f2ad2b12943e33029231f2b272e0e57265c9a2e19d425003c3c9a723c73443c73473c724622f1562bf41b3608113608123608133607f63bb1813b7108)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20704 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20705 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (24, 0xc4ae44845cc315191314cd04cc2a04cc2b92fb44f0af1cd4c31cd4be38c4b2eb92f334c4882a04af1cd4a30c049f0d54970c0484393488b02484cd047b0a14770d34682b94630c0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20706 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x4305cc4182a04182b94311914d0cd0418b02418ae44ccb023aa38c3fc2a04f6eb93c734c4eb1cd3aa3963a45cc3a43934e238c37e39637e38c4d05cc4df44f4d0393)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20707 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0xc4b020c42b9430393430cd050f0c05030d34ff0a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20708 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20709 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (71, 0x5991eb53db9b5f6c2357d84c53cfcc52102e53db96536ba752d1745ec64452102f5e294852d0b75e294053db9f53cfd053db995dcab15d1ce25d10e85a60c63081ce5ca90d5c60852d313955c27d2e19bf54a3734f6eab2d32185bf2b15b71575173382bf41f51851e5682ac5a929453cfca5a92895a928c5a928b5a928a5a60c73081d059951559291658e08953dba153db9d586cc057d84d53cfd353cfce5770fb2d313b56839056409c55c27e5519c152148554a3c154699053db9a53db975363e352c5ac2d321a52c54552148651851f517339)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20710 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (73, 0x520bb353db946baa4a57d7ca6b0ab65ec648520bb45e294a6add0952dccd5e29426a07d967884167884269c17769406e53db95688e3f5e29496869036788436767d46661d562a8fb57d84b6685a954a15b6661d462a8fa57d7cb5ec64554a16d63c82563c83a63c83963c82363c82663c83b5ec64063c82463c82764678263c84865de1665694664c33d63c85757d7c963c8565ec6465ec64764678363c8495a60ae3081cb62a9045c60846343692e19c054a24e62a8f22d32155bf2b05b71586273b161b41c60f18961714b60f18a5184416007f56007f45fb18b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20711 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (35, 0x6c5c686ec82b718ada7189e07140c26ec82c169c6870ca7d63c82c63c82b63c82d63c84f65693d63c84e6cf1827034196fb31160f18260f18460f185174ada6ec84e21693d6f0a7d6c4ece1685116ec84f6ec82d6cf1846e73116db1c26d00c21749e06cf1856c4511)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20712 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20713 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 6 46 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (23, 0x73c7ef63c7ee63c7ef63c7f073c7f07241212e04c72e0e311edb8e2e04c263c7e963c7ea73466863c7eb63c7ec7241357241252e04c6728abc728c04724139724136724126)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20714 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20715 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 4, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20716 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (28, 0x77871b77871a7787197787177887ac76071c76071d77075975b17275b17175b17078072278072377871877075277075875b16f75b16e76b1767607952943d875b1780181d20106831ec2fd75068574b0997430e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20717 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20718 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (41, 0x2211652192760181d50181dd2152d5018a43018a4a7edb0a20126c6cf12b1f231a1ec3001e2cc51d9d0a1d9d0b7e65e21c6c781ba92d1ba9321ae7047da3a819f3841958bf7d2b1f184b5b184b5f17aa367caa237c0c387bea077b2a4d1563e814ea247aea527a4c3e7994ac12f3d61230b011f0bc791e37792a32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20719 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (57, 0x8657818657828657852810470c4ac40c4acc85577f8557808589d885577e84a91b842b6931518840ab9e40aa0540ab9f40aa0782d7f8308a4183d7868272c78272d32f324182d7f71ecb55830cc582d7972dcafd8272c58272c88272d47f31788272c68272c92ae0c42ae0ce2ad2d481db092a6f2a29d8662943f43029208163a2281c93281e1527833c23f2e4273107282f4180aa151d6a052500353c9bba8014af23f2d47fecc17f316e)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0517
