module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2562

private def images : List Nat := [
  0xbbe2022a871a66c33988100938d9548be6022ac71a6ac332c8100938d14fa204dbca0a200ce342440090b6de8f142c4019cd5d669332c8100959c54fa3e2022ac71a66ca9011bc98a408ce61a0a2004ebc9147c66022ac71a6ac54660232c71a6ae156c4019cd5ce29030967185492910b4d834c6860114fa2a20232c71a66ebc9e022a871a62c61ac8100938d14f941477de820118992a077d2e0121a5331ca20055bc11292a077dea0121a57d22022ac71a66ca32e022a433be08a49e022ac71a62c0309471857929101390c30095bc152146cc30095721521220a200d59b9961220a200d5b399301150408d7a31d31220a200d7ab9931220a200d3b39945100fb52461220daae13b38cd4080412204019cdaae761220e30097929948d9834cea033965121c40198b9da341224e30097a2991011481198fa46d34081784a8c229e712204019cd5d6d3121c40198b8da92445f3b284da1804848cbad9c201189819c40090b6ca96b44ea951834b880849b6a204b71804b3920232833c64a73276510158184852051a5986011d3936efa204b818045101165a861224f64ed1510157184891a040090b6d2cf8100963ac234aab836f49204b71804646d45101371848200d2409567329101191a28567191230094509167424d5091030097a31d3451f1b284d918041298e200d79221571a08100959b156951477de00121a5819c40090bbb65441a040094dbbe54951afb204b8180412a4c200d5821d665a71510157184871a0810097ab153a31478da40121e591a040090bbb68f71817942aa23123732b3510178184812a4c200d7821d564eb15101771848b45834cea033965b322022a833be4864676510157184833ac8100938b154619c2011498da9265a34510137184833ac810091a31529090a200d583996]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x41500082b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x2a77209f9cf089be110459f1f37d84e95994f0561137c0208b403e6fa871f732a749c157dcc25168c44ef20cb54453c20c2afb904a2d3889de251533c9f9d11314cf1045ba052c5e0a59a8fdbe125673c4977202517102cbe305980b082bb238fb90f3083223544128b44826de865aa1a34525446a8686f07104dbc9fb7c03cc1587495984a2e19c9522392b34725758da8421ad07b33a73644ded8c6a5d976fb2226f6e594dbc7cddc153b91298b2a44ded0a62ca0f9beb274bb64b9cec89bd91045a11f37d238fb9c6e9950abee5128b4822778c65aa40bd0c8157dc62516a044ef08714ce0e299a1c533038a658714ca052cd21896c8312fe0625fb0c4bb0165f142cc050415da062cd00a58b814b34011226),
      (49, 0x3a06bf6c0d3edc20d9c83e73a06fa6e142adc20d1c83e6370a136c0e56e21e01d03603606a06e106ee41f3dc4375370a166c0eaaca7b9994f71b29ef05f3ed2047b997cfba041f74023de0b082d57cfb4011ee55f3ee4107dcdac952a0a2f56b2558d28044e4fb8330ddd653dceca7b9188a87b005e55f3ed4047b9d7cfbaae85e5083eeab4543d6105b2b0597)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 6, 7, 6, 4, 1] 9 30 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x3b85a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 3, 0, 6, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 3, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 3, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 3, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 0, 6, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 1, 3, 0, 6, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 3, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 0, 6, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 3, 0, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 0, 6, 7, 6, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 6, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0xf21d01e439fbc8745)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 2, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 2, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x3d07017d0c9ef41bf9e83863d0747)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (24, 0x911b6d2236d63c6dac88db4911b671e36b63c6d6478dab8d0bc31a1781f43113e86217d0c41144f21f8f78c41ef1873dfb0e7bfa14953419ed9833db5067b6e04331bf1ef2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 4, 0, 6, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x490723)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 6, 7, 6, 4, 1] 7 119 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (91, 0x15e1f3ebc3e74f88379f106d3e20d67c50b4f8a159f14295859b6ac5a44b8fa5971f492e3e725c7cdcb8fa7971f3d2e3e3e5c7c74b8f919f14073e280a7c4bf4f897d9f140f3e2602a09e2d2a824a7544b2eb7ba956facbadf09b33bb2eb73e5d6e8cbb0849761072ec21a7c5afcf8b5e9f16c32e416e5c82d4b905d971f5b2e3eb25c7d7d122efa245e3448bc2817004bb0899f17093e2e0e5c831cb9062971f6b2e3ed270981ca1ef29b4d212ec5565d8abcb90939721252e42565c7fbcb8ff6971ff3369a2e5d74c4bae999b50872ec16e5d82ecb904a9720932e41326464ccc8c989919233232426463ecc8c839918f932320a6464dcc8c7f99190b2ea0925d512ca1ef1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 4, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 4, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 6, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 4, 0, 6, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 4, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2562
