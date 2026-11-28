module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0165

private def images : List Nat := [
  0x1046bc94e6522912004ada0c549e71dd337c68b61804a01847184a442d313016819caa4d25981847184a442f5701848184a44af5b01847184a442b3001847184a442b3a9db07de4b408049021722a8d79c69756066100812ad381aae1008b626765b46985ea79b88081af22004b435f440a92200cf8357783a466100812ad53021250917a34af010469d9c8855ab50acc9180e2413501046aba0895dab00886bca0c7552b2280c8d2c674d23201cc40955b4cf171aac1008954e3679db28de8b40804010d0abac89356358db79a6af81804010d2742c8a356389df44cecd5080420154732d289c6958db54cecf81804010d063ac895563639428100834af56514271008342d31011271a14bb4ab010ce9d98885563010d0ab1c895d63010ce9b2c8855637ac69936e7ac0806ac6985ea79b88089db2b3e8b4080488d779a6ad7180479db0a5e4b4080478d3195e8b61804bac69756678b08048d778cead7180448d758cecd7180488d337de8b61804b8d317d64b6180405e446184a43a9100d758a66d718041228a3008f646763008e942ccaa46b33ab02004b436f212250200cd72eb6552426100833ad19a471652e77a880aac6975a678b08075a066100812a93100d0a224ebacad3008ea4a0cba46b0091461152b3cf1032847184a442f39ac69756e78b080039848184a44af591a142004b435f69a47165ea77a8804ac73756e78b0809a471656e77a88002c69756678b0800090ab3894644f3b100c8aa8674d231228a8180c23a77aac69836e79b880039849184a452376ac6993ee7ac0800118e408d385577018449d9ca65229aa47372ee78b080008c4bd14e64d3101844ac1ca65a695100c8d2c674d236100e9aac685523bac69836a79b8800008e91a0caa46bb9db28be8b40804a8d778a66d71804a8db74ae6f818042500c8aac674d2379db49c6cb40804502967119289c690404a71188a5e677027511a09bacad1aef04d5d23008c33a6c10089546f479d33a46cb6100258d336d6d17100603ab711a09595b2052ef22a2d38d3333aac1008954e361d6ce5a60c200d2731428100834af5b314271008342b303af52326b48cf16514271008342f3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (9, 0x5344f08e9e60dce281b9c5811da204cf7a04c928033e70067cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x5e8a50a215d13c9602792bc429d08853b60f68661e798834e1a869d95)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0x2038d64c877880e3412a97c2038d4479d5880e348cc8541e843c3af58c6f9af8cc856)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (65, 0x300bc86748d2c02f297a821b22e70628b1ac02f257a8212ee3ec5b38f25c3160b862d2cdcfd2e18aaaea4d12062f294fb74818c290317d50399a94fb8501dcc9031893dc74a60d5f4aa2429545d52a895a40c604607b05c3570b86af22c02e2e1a787d7c80b86a3155f902c22867d7ca0b08a3170d572e1a0258452508622a0d9e53ebe4e784524b86ac970d0b2c2296557e50eb1481ccd7e379292684578c68949a117d2e1aa464f044c6cca970d542e19dc584520aafc9948451)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x1ad77534d99b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (58, 0x1e28130a215e78a04af140917a7fb2f4ff70f68681e798c34e1a069d940a68a1098a3e0afa1415f7b023b41057d740992434d4b769be2d006341e281f3fce257c23c828857dec39e07beac78a07af140f17a803300c176748d4c03065de7a7323132628b1cc03061d6698bace90759974e61d69cc563b8873a6e0b3abd401dad453a40d4a529f98903535206a5aa0737529f9aa03ba1206a72551284aa2fa4b2d41206a63683ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x289a268f3ecaa075a33d4f6e76d6f4d612098e1fd2e3d32569624953d690e7131d9eee229f24345ff8c9d0715181a229f5c34601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 9 510 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (60, 0xa635e744d14479a3a8f34731e68e940877e810ee5021dda635f131ac8129bab4c6b2198d6454c6bd2eb6e925374298dbb931b775d58703ab1e1975ac494db52f71f94ae76aa635d775ac5129b8ddc6f6db8de6a94da61771f6c767c1a6367b4c6cdadd57a531b3fa6367569b30e98d9a531b0ab3de8894dc42c766646312da63b774c76b6bb48bd31dbda63b615d900e98ed1d31d9cade70d4c769698ecfd57209a93ad54c766a98eb7526ccf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 9 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x406fff00f59df9f1b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 3, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x630c3bcc0e298c30eb1861e6786cacc0e2d8c30f73038ae58c08c8157b8c31031038e630c3ec8159d902af3203b0630c41c6187f881c771038be1005c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 3, 0, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x3489286818df)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0165
