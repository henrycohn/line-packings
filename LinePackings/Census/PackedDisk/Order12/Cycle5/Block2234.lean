module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2234

private def images : List Nat := [
  0x1a0e232c34ce8a056061009373148742ac011479d902a49f6121478b080a21b734a035b88075530610179184a011d011a4bbb688040c222acf4526cb4d2e610158184aacd2e610178184a008d023aabba66cb266c71014508d003a6c011478d10204d2e610158184a7de8a3c660231231008a459f389db403e8a3c66023123a5e4a3be2023123bd64a3be202312398ece5d600321a515806521f5934b115006521f6934b10388a30917a49b00284623a778552c802d5349a3595e80388a30911b51b215806449b582caf1a66e5d6e0341a53c6ca7d240121a58beca3cea023123552cc011c34ce06342480094fa598412250019cbbd58495d0230094531d0b56061009373148726ac81016508d2aa66c71016508d09510230096531d0bd60610093731487566c011478d90250804b3275724f17d2ca3c660231239d6cc1a620229e701046a327672d3185aa2300924298e84ae61009573148011825224e342d4011429220c33ad5122405119033ad4b522c51013718481cd2e5d6e0341a50288f952e33b6080288f95ea33b6081da2c4cea0339651ce2c4d6e033965bc2a6100937314888082619d242eb6942f5339834a880b326e51015818481cd2c8da80229e70309375aa34ae06942e610095731480185075aa55a66c0184ea5a655a62c008c8942e56be8a84af4121477b08030044a322f526763004473271526b6bd22c5101371848a0082619d042e768004433276526ae02052b51e569e2a02052a5de569e2a8d9f45204d918048da6c51015718481100c55a2999df40118a1224fa5e0665a345204f91804042a610093731480114c119d3b560800906232d37468a1424e01989ad944b51f25204d8180490900819ca232d5100c48224f536b600900819ca2329310086442ab736f2100c442a9163ef2a5a2c51013718486008271a1242eb630044732345267685ab3339834a8801100c42a3599df61100a459f389db400082619d042e74051f25204d818040004433271526ae100c472212536b678a4041150332d490a004114e332d4b8a004114e3329200a004114e3329248e6e5d6e0341a5a59f25204d818042014f95ea33b608a5e2c510137184801151652c34cdc6a5df25204d818040008f54aa33b60885e42300944298e1a66c8da80229e7b45f45204d91804b466c5101571848b5602300924298e01052342ed5a6ae05602300924298e20151652c34cdc60105445a2d79e6a48e6c8da80229e701052451eb69e360522c510137184800091652634adc60005033aa55a66c85dc03090c22a92b55c03090c22a500105033aabba66c00052451e569e2a0022c5101371848,
  0x20191552e33be4888ecc4cea033965b4e2a61014408ceb3e2aa204c200d248eac8cec0229e71011033ac55d66c0104663aab85d3301046b326b755310088c819c9add72b51ea9204c200d0a5a2a61012408ce9da2a61014408ce01048b2a2da3cf37da2aa204c200d27de2aa204c200d2011521220dad9c6addea9204c200d00118e11a0bada48bd5ea9204c200d00091222a877de2c1008a44aa77ddb00522a61012408cea5dea9204c200d0051ea9204c200d0a5e2a61012408ce100d044ae56d5ea055ea9204c200d00104653277755310104862a37a3cf3a3eca3c6602312301048a29f6934f189eca7d240121a52020963aab19e76201c96566b19e3695177341c34b0800188c12a93b45e80088e342e9aadb201046742ed92d3530217a49a3595e83021595da3595e80088cb52678a56e12806a21f7934b1a2236129879b880b3a6c011478d10212006a49b782caf0088c75aa79a570bbe8a3c66023123b3e8a3c66023123ade061009373148aba6c011478d90212004a2a3664cef01048bc9f55b4f10104855a2da3cf301048b51eb934f112004b2a3564cef01048551f7934f10114f95ea33b6081c6cc4cea0339651cece5d600321a53c6cc4cea02396301a12122856beca00912342e56aeae008cea5a655a62c451b734a035b88075a6c011478d10230048951b179577011d5342e35b6489d52e610178184a0091455a2579e6c00912a5de569e2a1008aa59e989db21008c55a2999df41228a01191b4dc6011d034a8bbb50295e06100957314815a080114f95186342ae011899d94212a8801a0d95dc41291201a0dbd5c40184a232b1b4d2e35a080094f95184038c222ad24522c14910019cbad984142ae019899d944019d3232c34c68a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 3, 0, 3, 0, 6, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x1d0d3f1d0d401c0bc31b09c51c0bc21b09c81a008e190f0f1708ad182d3617140b16b1bc1588ad142d281300d712bab3118f0f1039a60fbab30eb1bc0d117b0c82df0b940b0a917b09ad36088d760782df0680d70501690439a6032d28020d7601816900802a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x35b97935b98e35b9902ca674363a8535b99e389e37379c1b379c1c2621bb2621bd363aa8363ab435b9a73437683244742caad127b12727b1f027b0e7330f8127b110332d9d27b1f227b1eb27b0e432447e32449b2caae827b12827b12927b1f127b1f327b0e827b0e90782cf0782e13102351430ee2d34092d340a2d3253142d76280f661430ed3094462f144114310a1431092d34232d34242e0d3d2d34222d327a2d32792caae7142d95142d94142d53142d522a81f72002d007829a2002cc20029e20029c1430e01430df2b07a21431d01431e11431d11431e01431cf2a819d2a81fc2002d42002e029a71827ad6228277427ad6307829b07829d2591de2618742421a92421a8259eb62421bf231177220d702100c62002d51f81291e05aa),
      (79, 0x3244812621b62ca66a3244a93244bd3244d527b12a27b1ce27b24327b24427b25027b25127b1f42ca66844a6fe44a6fd45c49a27b2ac27b2c244acc244acc144acbc439b1b27b426439b1827b43627b0ea439b0f422a2b411d63411d664016713c987d26186d2d34252d32812621ac2ca6692d316d2d320a2d320b3ca1c42d2da12d2db62d2db72d2d6f2d2d70142d542d31123bad982d2d613f9f1d3d91c62618653eaa293c987e26186b2d34353eb0d92d32c12621aa2d324d2d31ee2d324e3d9ea63ca1c527ad713bad5827ad72379d7b379d7c379b152621be3a11c32ca675363a8a363a8c363a973998cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0x4b16984b169c4b167626214c2d30902d316e2d320c2d2da22d2db84d27b84d27614d27604c14674b13d04b13d426214826214a2d324f2d31ef27ad743bad592621502d324b27ad734a0968490bad490bac35ba8335bab64827072621584711e7363a38363a8b363a8d363a983998d235b97a35b98f363a33363a8635b99f363a7a3639ab3639a9262151262157363aa9363ab535b9a835b9aa26215946353a463539)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (28, 0x4eb1304eb2464eb24c4eb1f64eb2524eb2ad53a7ec4eb2c35230ec50885f4f0f584ead104ead1d518f642d2d75182daa182d6d2d2d44182d6e5087a25088654f0f1b4f0ede4ead3f4f2d105088744f0f1a4ead3e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x746cbb7302ce728516712b41712b3f712b62712b63712b40712b3e712b61701e4b6f02816e1fdd6e1fdc6d1fbb6c465b6c465c683b2a6bf3376650c665c36e6241046241066241036af3316947c1683b6367de7f6650c765c36d6448ff6424b7583416576e46563cd163e35f592d1b583414576e7d563cd260e6105b6fe25eec545d2d14583ea15c749a58340d5b6fdf6243f26243f161c1ed60e61160e6125f4c7a5b6f7f5b6f27576e595eec325aece55aed235d2d135d2d12583ea2583ea3583ea45c74835c74da576e6c58340e58340f5b6f7e5b6f25576e5a576e995aed1e592d1a583410576e9a562c58562c59562c55562c5d562c5e562c5f562c56562c57562c54562c5b562c5c562c60559ff1559ff2559ff3559ff4559ff5540ac8),
      (96, 0x9a466563e35e63e82963e823592cef9430f791f00e713c7d9969959968bb99682399671511a70011a6fc11acbe93602d5f4ddc935c3c77ec2c98cde6935a979765e977ec319626c5943d40943d4493602e9573bd9430f3935c3d92e9998d65dc91f00991f00a91f00b91f00c8d65f790e60490e5e98f99318e1a338d66428ccb658ca9298bdc1e77ec548a370b8989c48868fe77ec5360ef3b876a02866c7a5f326f76ece377ec2d76ece185da9776ece577ec3284e8c98224dd83cdc860e61682488c5f4efb810a9476ece2746cbc8049dc76ece4746cbd7f585f7285147285157e02977d415a7d41597d415f7cc45b7cc45c7cc45a7b74377b73e57b74357af45c7b74367af45b6655f05c746579dcab76ece778d6f477ec2576ece6755b96),
      (96, 0x60e61476ed215eec535d2ce47d415e7cc45faaf3ab7af3fc7af3ff7af4027d3a8176ed2576ed2976ed2ab4615bb35c31b35c1e5d2ce3943d42b461679430f5b35c4ba63c7b624108624107b24410b2440f61c1eeabf3517af3f67af3fa7af3f9a8c44776ed1db16c29b0e5f7af417a76ed1e60ef3a866c2876ed2276ed205eec3176ed23aee020add860add85f8a3982aca7257d415b7cc45e7cc45dabf352aaf3577af3fd7af4007af3fb7af3fe7af401a930ffa8c44876ed2676ed2ba7b74876ed2476ed2776ed28a52b95a62b60623940623942a52b9462393f6239419e365da42d1ca334139e365ea2359ca198619e3879a0c17a9f9de89f9ce49e387a9d9c446449da644b026427bf6426fc9c136b9430f877ec24713c7c9b098863e35d),
      (6, 0xb5e2dbb5e2dcb5e2ddb5e722b5e723b5e715)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x58340cd236fed1c11dd236fdd1c11cbeb154beb05abeb155beb05bca2d0fca2d06c2ac64ca2cefca2d1cca2d1bd0a690d0a84309a4b60b93780b936b09a4b709a1eacbb2b5cbb42bcbb401beb156beb05cbeb157beb05dca2d0dca2d01cf1542cf1931ce1de8ca2d1acd1730cbb427cc9a28cbb2b2cbb428cbb3febeb149beb054ca2d0bc7ba5cc6b966c93982c8b985c7ba59c6b964bc2cf8c513ddbc2ce3bc2d14bc2d11c4ac66bc2ce4beb15abeb159beb05fc3ad90bc2cf6bc2cf7c2ac63bba6c5bc2d12bc2d13beb059c19414c02725bd82c5ba8283bf0297beb052beb14dbeb14bbeb057beb14ebeb14cbeb058beb053beb056bd82c3bd82c4bc2cf0bc2cf1bb8e33ba8282b91811b89121b72c5a9d8cd36f027f6f02806f027eb68c29),
      (29, 0xd1c42ed1c42fd230c7193113d42d7b192cbed1c42ad1c424d1c425d1c42bd230c5d230caa63c7a624105d230c49e34d81921eaa334159e34d9a23492d30986d30987d30985d1c124d23703d2370b5d2d11583ea0d1c122)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2234
