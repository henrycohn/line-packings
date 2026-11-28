module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0034

private def images : List Nat := [
  0x8c92b1b9a6012327a46c5980402882321af8c9c061a022a24a8cde91b166010091c5eb019a5008866392b9c000300447a56c000697ac06694000090051186200c2521b09b98402a627a20630082429f19b040219cc4c64a2004663973820c20410e5cd84008c4429f19b00a209069ba2c6008e34c698a8023114c4c66e6100e99970408402220a3be4c01844629f2820c203a0c4cd4411008541b371804508c86be32000824196e8b000208c86be2a30050720ad92806111486c26e010024196e8b080508c86be320000b1b106010000246c59804011423226e6c0488100a93ced011481426d3bcc20410e2ae6c30808540ad9b846021d02b64a1180e640ab920c0130924c56e00082321b07a840328907cda8100c8241b35b8c01308e4cd7041a0202a4f2b5802184e5cd31819c20224d2ac00208c85b9b0100c8239b35c444021503b66e74e22401446191280940611c611810748ab6a1d0989005118650088149af3c44a400869b9b01220021a4c5b9ed3c64901163141003126c7a92b1c66e0118713a003126a6a1e91ca2c01147008ca249f14b0ce8080a9b4a80114613a714b0091be2c01147009040322f3a846022122b5ea74e066012450844041133b56e50904032713bc045184c9c52f341c01124a4b00c208c85c1f2322001124c5b8061118a4c5f211008548ef6c0024100a8bced008ca249af4c4c203a132ad2c000881416d3bc80608c89c1ea000c0111ea4b0001bd2c01147000c2029ed2a0000184e2ad2c2014241a6e8b0041290c3c66e0090021a2c5ba4e641662a040009402192e6c002020903b56e000c2021ed2ac48040d22b5ea34008148ad5b806209486c26e2018a909e8818043090a7ca2c30202429f2610022198e5ce081200a248ef6c212308087b4ab0104a448ef8b004509069ba2c1008a621f281802500868b9a8300504397361004608c89c1ea008c4629f282040221506cdc6009003122c7a80d3c1ea009051214021a6e6c2121180e4acad5080c248f17a04a400c49ba2c019c020a2a6a04a020d22be2c341001126c5b848800c49b1ea2014c93869818061114c4c66e01046439738b0025118e4ce060080a240ef6a004130d24c5ea,
  0x40a0021a4c5b902500869b9b0341c20224d2ac04608c85c1f2748c4032291ac504180e9acad50a402192e6c0805184c9c52f71a001124a4b080608c85c1f2008ca2492f6c048518109b4af038c4032291ac805184e6cd3100086141ab4b8002184e6ad318cd891b966011928900a79c697c4f36a40458dcc9900a89c69200c2521ed9c0046285179d3330082429af8c942400869b5f04c64b1b9a6011f19246c598044080e818ab9b1f28246c59804200466392b9c1919bcea408043080e44cab8b044029923be0864dd13a90201040328928bda8610125386981840320927b57093e2d3a9020126f8b4ea4080450082321af8c800208c85b5f0008c4429af8c8c01114c4c66e1180c938ab82040311486c26e33a0020a6a6a1c99ac7069804646491b966011802285179d3371a00112695b22c9100a79c691290021a6d7c0023114c8a66e03cf16a40458c0c8900a79c698bcf36a40458d4404a0c1a5c64ac736c00471c0402a0c1a5c65100c93869818040314e1a60663a6402a271a40a209066c26e9a62b1b9a6010c203a0c2a66a11810720ad928c4039901ae480204a810ec93a4f8246c598048be491b16601048800869adae019c0112295b00f8246c59804018446292f9c0c2031d32a62a201823226f8a8003bda9011638c9ed3a902012717b4ea4080400002320ad7a8043090a7c66c63a713a9020122c9bcea408040322f3a9020124c8bcea408048180e2486b6a004119cc4c64a00184029e71a4000114c1a5c601048828ef93000100864adae5098021a6f8a16d1cd2f01a2501882521ed9c08a031d319e282018a989e881804138d35a62c4ac738b406794c08090a7cd84008867416d9208a0499119de820182521f28180433a0c1a66a838c0112695b2516100a79c69010cc74c698a9ab1cd2f01a258a4737ac0669404608c89be2a008c462a2f920024114c8cdc602c714b4067958e980828a16651012644677a0040299119de81214021a6d7c00471a026a24a341c020a6a6a26e4ac7069804008c473131929937100a89c6903886141ab4ce6c8a46e5980420142419b09ba517a46c5980433a00112695b004508c89b5f0008c4521ed9c002400868adae,
  0x1634b66f01a25740c4032691ac8062a5119de893da68012450806811cc1a66a030861426b4b98a1100e9a4f148df192c06695634ce2d019e500944638e99c00c2184e9ad312014613a714b0024180e8acad9c1a67012450800600827a16620146141b34b9ed3ca2a0090510106839736122f3b66a0090593220209e859a067080a9b4a86bcf28a80241406700448292c122040326f3a802328928bda803220209e85980f3b62a00905009c03122a6a004909065ba2c1298021a707a1d33100c8a46b71a6020a2a6a00c1100e5a4f12014e64069918ce800449292c229820226f3c4007118a3c502941a24014471a48789406120601146141b34b804708c86ca2a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1360 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1361 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (38, 0x1050dd0fab9b0f1a2c0523f90e9c460e5a61000a6d0de3a60d49c5000a730c90cc0c10ed0bca7f0bca8d0b0a7e0aaa560a730d09a3a1094a6e0889c4080be907b31607746306d0c706511605ab700523fe026f0804b4310463fa03eb8f0310d502db7a025a2b019a60016a5700b30c000226)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1362 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (19, 0x138245138a8c094227164a7415f0a715709e14b0bd0bc2461430aa138237135194135d8a12f1100523fd126ebd11f3490bc23811311310b0b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1363 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1364 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (79, 0x1b9d7c1b91811acb6f219c8e19e9ea1d5c941b916e25c877244896244897170bb223dd6b25696324c2531d5cd723d1611b919623dd8523d18a24489523dd6f23d1662216692350c022c20d1b9d492047c41b913e1ad46a1b00bf18310a1acfd82190d622166f2216701b00b21acb702047b2219cd421693a20824a2047c61b9d442047c51b91261830ff1fc17b1f18491e81341e717e1db12d17102c1c98e61c98e51d50de1c98de1890c316f10e17c0c31c021617c0c417148216f10f1b9d891b91931b91981ad4671b00c51831141acfd51a4adb19eb8c190adc189d8a18919418311017c0c717147e16f116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1365 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (35, 0x2d0c06280ad62ca9ed278fde278ea72b499d280ad42c5a162bc2752bc0db2b499e280adf278ea8280add22166b22c1ee2169382047b52af1412982002047b72a1a062047b61e71791e717c29809d294adc280adb28ab8c278fd5280ae1278ea52770ef268085260238)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1366 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (16, 0x2ec0cb2ec0a82ec0d02dc2312e02042e022a2e020e2dc21f2e01ef2dc1d72dc1c32dc1e12dc2332e02032e02292dc237)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1367 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1368 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1369 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1370 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x2f708b2f708d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1371 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1372 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1373 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x31d4823100c430b10f304b6b3043082ff090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1374 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0x1381ed138a6133430732b1cc304b6e30430a3271df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1375 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (17, 0x3a9a283a1cc239da3f3909ce38c9d138149a32711d37c0df370a60369e013649be35dc7f334b6c354bec3489c3340529338bf3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1376 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (1, 0x138a5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1377 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x3b708b2ff08f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1378 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1379 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (20, 0x1381c31381d7429166429d6f42489541d84941413440817b40712d3d317e3fe94c3f48b23f48b13ed4503e59433dc8ce3d317c3cc2263c70bd3bb09e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1380 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (71, 0x4e0b3552e5e34f92ab522cc851a3aa5111be4f92a705231b509caf509cb0444ee34353124e0b474e0b42502a1b4f92a94f63e94ed4a64ed0c148079a4e0b4d4e0b4b4d9e364d23ec4cd8c34c48de4b9a384b9a3c0b0a454782d54b25d14782e241d84a4a83a6444ee13ed45648b37d3d312141d7c84782dd4a4b5c052b20498c3a444ede4782ee494c3f4782ea48b37b4731194807604782f347311b46d2d7465b0f43531445a930456ce3444ee4444ee23ed45e439d8843532b02db8a44a9ef02db8c444ee0444edf435313016a63439d8643532a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1381 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (1, 0x4731dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1382 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0x550a8853ca6555024154f0ad5470a853c2165370a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1383 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (30, 0x104c41571f8c0f1a27571f8d509cc1585aa6000bf0571f8a0d49c9000bf51354a84cd8ba0bc9ca0bc9d20b0a4f57a58f56b36d571f8b4a4b590889c1080bee56b36c46d2c8465b3e55e3eb561f7302db88025a19019ac655e3ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1384 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (11, 0x1381e5138a534a42ff5acb5e5a30b51381e11350c35998de32b10e5918dd58f0aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1385 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1386 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (60, 0x69a933696cfe68d2f767d8b36748dc686a33696cfd68d2f6686a315f5e0467d8b46748dd5f5aa05f5a3c6496d566d2c461cee65d43e164411963e5cf664bcf41496261cee55d484d65b2a36571a36496da61cedd64411720806663e5d56271426370f762c2f362711b61c7602c49bb5b00dd2609d22d1cd7611161611d6b60e9636002535dc8965dc8975fcbb25e48775f5c815ed3485e48785dc8b34149665dc8b45d484c5cf2dc5c71975b899e5b00db260a8d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1387 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (75, 0x41413841412841413b7696ec7696e67696e777d3167696e27696e477d3177696e37748df62d44a62d44c77d3156449497748e07696ea62cfc562cfc762cfc3755e3662cb4b62cb4d76479a71cbf5759a76755e3974da127348987460d973e9587348997288a972487671ca732d0c426cdb9e711f7a67d8516ccfcf7089b86cdb982c5a172bc2792bc0dd7089bb6cdba26ccfd4701ac46496b50b01d16fa5846ecb3707b13c37c27f6ecb3b6f23c06ecb3207b21b6271dc6e052c2d10de6d98e66d98e55fd02c6d18f86ccfcb6c70fc6bc09d2602466b49a46ac0984071876a00c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1388 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1389 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1390 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1391 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1392 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1393 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x78b11d783116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1394 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1395 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (28, 0x7fc22a7fc2041382317f51967e946a2ec0bf12f10a7e94687e94690305307e429a0523ce7de9b77d454b7cdc5b7a63e54385cb11f34811f2477c00cb7bcea87b4adf7831417aaf087a63fe79f4317902bd790b06)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1396 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (90, 0x8c56978c569c8c56bd8c569b8c56bc8c56bb7e946d8c56bf8c56be7bc9ac8c56998c56a08c56988c569f8c56c18c569e8c56c08b949c8a88df81d31781d3168b56e38b56e48b56e78b56e28b56e68b56ec0942214d255a7bc9e54b9dff8a88dd8a18b44b9e040b0a7789d6dd7e946f0945017d4549077293834fe31e8e9b094a6b8349e8494c328971bc077295077294480ee588884d880bcf1e896287b1a38772a386b10106d0e2860ad085eb747e946e7e947003054a8045c90523d58569bc7d454a84a9bc7a63d54385c979f43084344e834fe0834fe2834eaa80518e83e4cf0310d402db7d8349e7016a5f82ef147a63994385c779f42f823327480ee4480ee281d32b816ce380945e805d88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1397 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (8, 0x8e81388c8fd48c9ba28e713c8d9f738d30ad8c830a8c8b6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1398 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1399 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (18, 0x9020699020679425cf912b74912b7293e930930b3792a5849223eb9182ff9087c406dd4906d13e912b769087b59029388feb708f0227)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0034
