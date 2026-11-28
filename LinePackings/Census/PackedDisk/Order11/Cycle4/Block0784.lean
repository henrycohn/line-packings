module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0784

private def images : List Nat := [
  0x1228a300927b22674d82012ab4c5239b97581d8404c71626ae3a8801220e200d26aea403274544ce48cd092080155aa7b810aa88c349230088e91a0a655206284e20248340d07304024d2aa19d1608049a55433a6c100954aa2074ea234189595cc50a0405106900d0a91d34356370215232665a47403a64644cb48d94509c40490680a085180493d9403984818545224a6504e202483418e50a04051069547372d303b080a9d2e8cd8359000a308e30a4a441d5012061314895660238c262910038048184c522409808e3098a44080a4d4c899c91d5c0240c2629129d0047184c5220ea00903098a44ab301206131487900c91848829d4121d4200d15b24022a0811a4c7528f48e7161d44049e91c68c3a880a2880849e662471abced92869201f569e1250d240190204254229ed1d2297c98559803a3d30930ab300c8101d0911546c00452046931d450910200d36ba90121c401a6b651d469e1250d240008a818489b5d46d1e78494349015934ee828692014023102351d09c00452046a31d350910200d56ba601198a2228e84eb279db050d240000452046931d10090e200d15b24a0118233a299d4757a612615660098604692229e9030c29522872cb333282011e95404885404534ef901840424f32d23100cc411528beaa61012a44ce48e0a202b279989181440424f331236d5e7849434900e3328201229549d569e1250d2400004508cc7a6331100642a4c8d5e20198822a4f854c2011c882a556b8488180492994628808d24243ce23008e651528a4f2ab62f5150201e156be4a2a0403c9ed8d14540803acd2f8b0ab300738a5f46156600e2f4ca8c2acc004902342aa7b4a2718088508c9ac4c3020ea115348eb35a62e2b4c005650229e869c702004e3310aa4e040190253992a8e557a62c3a880828483009263a8d9c4f47a869200cc750402452a902b0708cb9a4ad04dd411971495a09d1c46260b19e602322a138c8a41440399412267830ce100934aa917a473a30ea2020a20275799891b62f3ca8a1a480331d0100954aa60ac1c234989594cc7504024d2a8b00474d4281914728809b282444f401191509c644a0a120c02518e9b8048314291914929028d180238f48bced92869201f389db450d240562f3b64a1a480008ce9b09042a949c4ed7a8692001389daf50d24000c24288c83a93045e76c943490157b4f0928692028f69e1250d24001ed3c24a1a480,
  0x920322aa08ce4d04f680d2895697027511a0c4aca243da034a255d410aac466cd2578a8f680d2895699b1427101441a005522464d0f38c807554c99a0919a0e60804aad33]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x22995d924de50926f3a4937cf2393ba114be003acbb41d65ce212eb190097503acb7e3f69041491170f48b8052445829222d1e916f8a488c852446029222f1491188a488cc7446582923be1491e00a48efc7237b43718621111fd0cd9a2866cd083366760fa1aa07d340866cd2e345c9310bc7f87d340066cd261f43520db4ad065ed6462a73016542e1711370b889b4582d4e2a0a1d1490648a4831c5241902920ca028fc58147e280a3f0a222268131272088913c4a9c961d65d30eb2e2885e8243e86a61f4d01111075875970842f40c1f4cff0eb2de86da56c32f6cc16542d09909184c84902a41841520c50a906304482e42241621520c3089059054831022417a13212508905e04482cc1e36d60d211f0580e00206cf00e036e0701b8018fc60147e10063f1a01018f),
      (29, 0x5a550f2d2a87161515cb0a8b05655182c2a2c961516cb0a8b858545a2b2a8c9542530a6126053093117113794423944c49c61d65d40eb2e4885e82c84bac44264c026aeaa07596f89cbc924e64f31fb48193592e0962a784532ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 0, 4, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0x6f218e360fc59bc8668f83e9c6f237c3791bb1bc8decd8409e6c1f8a3791c79bc8e20de471c6c200e2f951a98495ecc24af45f2a343610079f07d40f83e9e2c169d3d84bd1d068fce4146e7800fc3b07591c828e4e83492720a383800171c000c8de3ff46c1f85358faa1ac7d54d63ea66b1f523480199983de8c814b66228313092bf18495f4be54665d0f88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 4, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x851a5041846898495f0f83ea27c1f323f052e2042378c24afe7e0a5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0x97219748864ba78662938124a9c08e54b90d925c86cd2219329e19884e048b25c8e1d3c33069c09244b91cfa5c8e812e47429e19812f951297ca8b91c6fc45f2a2048864d238665922196e8e19ad4e048ba702454582d382c169b3d84d11d068f4582d582c16a9160b550b05aac541438741a4c3905211d0691d0c000497200448864c27866313812469b1f584d8faba547d3530143a8600094b900825c80452a3e9c951f4f4a8fa82547d444444ec935ce92f951097ca8bcbe54588e37df2f950f244326d1c33228e19a346855ca2c7fe11200b2860005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x1381278a508d25419bda84330d42190a8e199553848627024614a11a89c093b51179ea88ae59421988a10c86470cc827024514219a0a10c87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 7 78 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x16a18e2b608db5b0477ad431d16c11a6b608c25a8639ad823696a18f22a0a161505158a828b9642d76b01693580b4a2b828a95a4170ad20ba56905daac7e19563f10ab1f87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 0, 3, 5, 2, 1] 7 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xb808f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 3, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 1, 1, 0, 0, 3, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 1, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 1, 1, 0, 0, 3, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 1, 0, 0, 3, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 1, 0, 0, 3, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 3, 5, 2, 1] 6 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 3, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 2, 0, 0, 3, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 1, 0, 2, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 0, 1, 0, 2, 0, 0, 3, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 0, 2, 0, 0, 3, 5, 2, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 2, 0, 0, 3, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 2, 0, 0, 3, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 0, 3, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 2, 0, 0, 3, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0xca167064092f30059fd802cdec600e9600ae431803dd880184c016805f090a30059c5842018bc14fc600ae4af83e51782b04ba133f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 0, 3, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 3, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0xea3bbd751ddf3a0e421cc77e2e54ac27146c63820d69b50e4eda872a6f1d8d370d6bdb86b60da872c6ca1163585651a8e16ecf8b126946c83422cb59f1640cc0f4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 2, 0, 0, 3, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 0, 2, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x1024d14802b01bfce1a1f8aadefa7a9a7d3d46b786f71b830dadc186e7d3d48be07c01ac2a0cd46f82683d4b34a3521a0f53acf8b26660731bd89a15e85900da866e79c0cbb6a19b5ac2a08d615086b0e5cbc14d6da8df06f0535a6946a3bc13921def17aec0836)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 2, 0, 0, 3, 5, 2, 1] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0xe8347a863e4f41a260e163e26e63a5d843eaa38a34f20d13090584fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 2, 0, 2, 0, 0, 3, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x891732c41f4ea245ccd0f5cd589173243cf5ea20fa790f5cd6879ebdb5852a1ac2a06d61591)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0784
