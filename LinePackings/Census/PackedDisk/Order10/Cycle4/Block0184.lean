module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0184

private def images : List Nat := [
  0x138c024e295b40e232661ae08838c024d235b4734c5cb019a51ce2f62406596716100953ce311006831697480c22a4e38d30008d0991af42a337b5470112361002449e7544081009079dab1288034a297b4c40090c7c553138c02412b9b4c8100907b64b3100253a2964c44019ca4c592008cc8926e42940232229b8c884942035277940233a646c10a11006621f254044019888bd52100ce9a22c228c20114e9b510310024326f545f19b547011236288014de78a4460114e8a593130c024de98ac808494f48ced2024a645233bd235ce2e200cd3388012a4d8a448200cc9ae2f0110233a335b404408ce9456d1218403d7389c049204f82da7009c602d91494ed7ce0a10089011cc54ce34c0ed8be491008b40a06035d35940271913695718c86972c06694809284f834e96c1f251c0448e407184b834a9989c602d914946f4c64c200cb71880129b38a46f4c64b200cd6188012a137a6027180b64d2569e4f8a88012050019c44cd8a8024a23d233b41222a2c1a5c604848818ab730e98cd8f009459448c4816e30993239205c0c27026c226271ae428180d725654194203d93894076be2a200480020a23d233b4026115179d3301880129af8a4064080d545e51200451a336380e11a08595b27b63251c0448d862004a93e290188012a0d7a4046185174d693b62f92840224697c66c3008a1ae299b8c023213019c41a58a50984045d349d92100883be0b89daf9a880120ce2004a6ce2979db38a8801204e200ca4c64d33040221f382c53019c44c58a9a48c881ea1180e5119219e28130c02412b9bdd3011823c548338402293193404818537b56904002410ef530483008c7c66b128c023a299b406611d358d31120c02324f8accc100888be4b011c614e0d5a44e3008c9452b148c02320f4ac04408d25b5f112080331738bc48200ca9c5ed011023426b6bc805323219de81200671271629e784daa10089010c2439ab9c404119c85b612010466226b741e79c14d0090589df253402414807315338d302018a944e34b8807315038d3258d336c0c0239e78cda91008b2018a938e34c26c239205c0c212880339b34c5d261009544e333840222336ae0d7c94701123,
  0x450a0869df2300448b12b9b846039702b648100c4921ab83846041a82be4a50082821a77c80620a486ae0e2300a8cce34b80430a4a7a62c008869b96d8208063a065c9020114281a69731840393319e2a008c4929ed82040222706adc60008281969730c20426e5a58400082821a77a8023124a7a62c2014281a697300002802230c8328801464d7a4537180b645253c9f153402415cc2005389d2b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7360 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7361 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (60, 0x14054e2809642a66185516c168b9c2a4654542e80a0281140562270a844e15109c2ba1385762808ec5010509c2421209f02214f84039b84ca5e0f15cc023a903a2a906c0e20b8e22171c3c2e3880646c10b8f20171e202e3c484c4f80a86f8151688260f601a3d404caa61117541617901a3d707cba80c5b4c18b688316d2062dc00c5b7818b6f82c567011356068f34132a801a3d002d328005ce800b9e00173b011354005dcc00bba801774)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7362 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 8 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x620c28c418118830431060c620c20bc071)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7363 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7364 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7365 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7366 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x9c4961608d22bb18e5526a4a6c4194d88229b1085526aca6b6f94d6de29adc04e25c8a00a9940183271cfe4c1414685898d0f3e255440486c38854dd11eb6022535e44a6c0854e910ab771a1718343fbc802b40ff1c71e85603d0ac476e718ed0ea1db9c83b43ac642a88c85521c540c38a800642aa0c85551b81943427c4687570c8556)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7367 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7368 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0x310de2610ff0bf06b969e0f2d3c2e5a7840b4f0c0d0b8b2e37583b729876e53969e1e2d3c3e5a788cb4f13169e242d3c4e3427c0b4f128edac7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7369 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x200612320adc6415c0c82ba190576320af07a1cb0f43971b8456640334c80671900cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7370 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (77, 0x1a4b802711ae8f5d50d25bf9a4b8e2712528f5d70d25c314d84029b07e536104a6b6914d6d129ada64e25bd1eb491a4b88349716500548a00c123d7ae4623088c16f5144a92289532609f8693fa9125b1a18abb34971e693fc4685888d0f3d3eca5285a4d8d25c39a4fed41b74e486cf5032789fdd822253327f75b4854e89fdd6c1a1712343fb8fb2969ead7a349712693fb8d25c61a4fef3ce5c276c6e87a1400f42811db9ba3b433476e6f0ed0ce3ab57e756af8e791c9cf23a3864ea70c9d8de1a09a4b8d349fe0370280684f70d0eac36a8686a6248d25c519f1bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7371 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7372 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (63, 0xac1a2cc43791886f3560d42ab0ded06dd620dba641b7548193c14f1e89843ef4ba8c25f81d8bf03b90a9d053c7a4610eb52ea320d0b88542d249325bd264b920dba41db942a78f892ea2f8edca253c7c897518906dd1a91a4e22568ca469354504d8ede2350de123b7891264b98d09ed4f2ede9325c13cc00279801488b4c91168d222d22445b9488b749116f5222d2a445bb488b809b13f93827ca6c4fc4d8a0a9b14112ea3026003f4ba8c6940e7d264b8a44548)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7373 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x7a1c38f43881b840aafc4f95f89fabf140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7374 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7375 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (32, 0x600278be15a17826e2f85675f1fa4402db4542970a853f5e1c82553a90645800c8b01191606323b3c4e2aa0c8b04191da0271554500588c8b055d9d5ab814356e073adc0e85a8148b2214962661ac4cd15899a4b133516266b2c4cd5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7376 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 2, 0, 0, 0, 0, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7377 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 0, 0, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7378 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7379 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x729552e52aa9c675eb65ac36e39cadc43b18e852b1d0a77017fcd96ad18e615b80c006fd3b0c730b5c054eb7eb7c63985ed208c9b60463542436e3592d96b059c287b403986d8114d50909b2d63b59801670a1ad50901a40663402b5670a18cc26b9964ccb216dc639852c730c58a0c930c0af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7380 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7381 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x3980ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7382 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 2, 0, 0, 0, 0, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7383 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (33, 0x371ca66e39c6dc43a9b2f0f3f6a067db758d9785db2f07be20d77b07f8dfa6e9eb5103cab6078b61cd00e59b6066b542ba6e3c4cd9788daa2aa3542b7778612d00ac1aa2a8bbc568661352ec631dd6469321884643104c8620d8a0a9ba31c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7384 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7385 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7386 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x7293e0e527c5ca757371ca76e39c8dc43adb2f0fbf6a00729716d97861b2f08394b8c6fd3a501a6bdca7f7b7eb7780d360d208adb6067b542bc6e358ed97895aa2ab3403976d819cd50aedb8f13b65e246a8aaad50ae1a40653402b16a8aa4cc26ad964b93216e0642dbcc85b7d8a0c1bfc505)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7387 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7388 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 5 19 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x40c6f1729626e53cf99649632ce7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7389 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7390 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 2, 0, 0, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x20e4ea414553)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7391 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 0, 0, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7392 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7393 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7394 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7395 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7396 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7397 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x220a4143f10f8681890a0c22145b5c27090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7398 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x92347f23730a42d1447c9ce8ebc031a2db230e3fc589be8a17d90a0c2a145b744b11d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7399 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x13107b65e4e1cb45298963bf2a037e4e53049ca618d060f0fc73252a4d49ca5f)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0184
