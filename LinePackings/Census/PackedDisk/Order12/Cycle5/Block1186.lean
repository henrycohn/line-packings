module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1186

private def images : List Nat := [
  0x809c604eaa23137ab80461a1650912b514813226011d3010c243af26c17585c8013aa853267120c024aec742abab004809579190f9d98a13aa601209202ce4d1833c64a3400243ad4511932026c4d5c71aef0128c0222ce84a8d201cc4c2471aef4201954ba071aef20104aa1a0f6a257bae1233aa2011898580461a545090f010c2441cda4aebb4d8a13aa60120901a15b888f9214c011d3a984dbc10a71156a020d408d2232d38a80fa2046009148a8879d98e01848a11d1b2993019d599051b3148231d3a815781848b408013aa8532677408015aa853267011d6a894d81912008d0a91499b99601194b88cf929104b98405a6612a91012ae4de071adb29b14405a261228f9b1c405522342eb625c405a62342ab7258405a6612a9164dc405922342ab1200682a967119364dc405522342eba3e4815da0341658a58405a6233aab9a58405a2612a8f23156a01d2408d0a45840592233a6bb458404d2233aaba3d4405a223326964544052e61224f64d4405a261228f7c544052e61224da3d4404ae61220dbbd4404aa61220db4544051e61224dbc544051e61224d72584052c612a515458405a6233aa964544052c61224fbc9d0332a20114963804809569191463944052c6122514194205a8e2327141942052ee23271128c02424963af45440460a96719121408032913732d490a06056ec2392b04c467119782154809c605aaa23269010c243ab76c1730104692a976a1f1120c0242b663a6b00a46456056dd6e128c024a89742ed4ba502516201acd50880332b7839339028613db6444ab7cad4544e023123b3004709558191200a06955c55dd2c10106a3e2bbb4b3201424466db3cf57a14205a70232a70126c4c6cb19df4012cc9d1433c5e8a214205a2e232679b0047095781914638048095791914028c244a056d2ee5300470a96819128380461a56509140110234a8b836ef89e96549e0121a5009c4656074aef2202ae4cd8b19e362026c4c6cb19df48bed454ce02312364c047095681914301b2bbe835962800984555c79a6f064c04709578191448ed375560341a533840242f45224d7540461a1650912202ce9b1433c688202cc8d1433be48010c243a8d5c2d3128c0222977424d202ac4ba071aef2010c2442af6caeb43d4205a70232a76548015a32429e7a350205a2e22a675500460a56719101208032a93732d1011023514d84acf0110234a8b742ed612d38a80fa20462394cb0214408d25500470a568190d1200682ad571193202cc9b8c35d6084514205a2e23267]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] 5 19 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x9c6ed109b721ebeb84e376084dbb0f5f661a258822e8503d2560acd0e0975dc0333d00666600cd0c1174181e92a80668c04baf0078ce80333380668a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (16, 0x2a7a3e54f68c893b189c690284df44d8f8092d7e914ac42042e63fa5cc12ba48eeb421ad50231c9e05db748a418a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (16, 0x3f44d87b4a38b77d896efc22ddf9077b59ce2ffd9c600636a178697ae8cf7d598e2182ddf825bbf1cbdb1b16efb6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (44, 0x2ddec45bbd849b4b6b1ecfc6a44c0d3a930520bf96ef5e678f384da5a57b66b93697b64e5b8c7707583c21af5a8f5cc390b98735730e92d466b5a9f4c93b6016a9b424ed7e59ce56ad0a9157a99a9f6c350e5589d94c52b30c266b9c4acbf493b6151f9b0a3f36047e6ce8fcd99139f3a273e343a5048749f903902207201)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (16, 0x7ad5cef5ab89e355893697f26d2fa4da5f1dd816bac732729ee2e4d0d90e94238eb116f0f28dac2f1b58ceb6b1a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 8, 6, 2, 0, 2, 0, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 6, 2, 0, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x1030879ff9afbebd63)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x21f3acc3e7588443b708b92a0d523c1aa4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (86, 0x292f18565234aca45d5948f2b2919d6522daca44d5948ec12bb383d254abe354095ed012ba055f1a21ddaa757c696af8d48d6a1eabe1734d58981e929d45ae8a6acff496f7292df4d25be1a31fa9083f4a8c7e9c20fd7841fa3083f1e8c7ec50468fa08d45411a3a82350ce48439fc7cf3f8f8a7f234cfe3e69fc8d739211e6a5594c4bf69897e92c279658554cb09e49615512af48a55ea94abda6957a432af54655ecccabda59382ab2705aa4e0d049c1539382d127064a4e0cf46969f913b2b1a59d234b3bc6969d8d2d351a59ce34b4cc89d69913b272276463cb854696708b3b6d12757624eafc49d818b3cc516795e2cedac49d5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0xa4bbf13f97d692f18d25e43989daf4978bed786dd75e0cb1811d67b66ac60bc575e54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (55, 0x67beb0b77e016efbed7c16c5bbef4b77d989c6a426c7d5c99d184e351f1bd8626c7ca4d8fa78718c902122dfe7a0095d1c776fc0d6a55dde94bb7bb6f63700825d0607a4b0159a3012eb9ea7184d2da05afce7822e8383d257d0ea000975d3538c2e96d03d0e9ff833d633e5556451e7c8a3cb6da12b371b9e555e6c8cd1b8f068f1670f614bd19c9c45833dbf067b8dff4f2bde9e77792cae1f575b6367)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (19, 0x1dc8f19a7526f6f4f72ddebbd75b9c9b4b924ed7c4eca7c93b5ed67394f374f0e9e8ea9d951fa7a3a59ee6be6e9f693b6090e940207205)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x16bac0ad756a79696fb5d571e11273c223fdaeab9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 6, 2, 0, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x9b4c0fac856)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 8, 6, 2, 0, 2, 0, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 6, 2, 0, 2, 0, 1] 9 382 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 6, 2, 0, 2, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 8, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1186
