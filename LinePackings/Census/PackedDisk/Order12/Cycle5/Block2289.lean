module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2289

private def images : List Nat := [
  0x11429220675aad3080a9228cb45e520808542aeb4da71180c83aaab4d251180c75a6aa45251180cb522a93d25a094041a0474eedb1a004094464e8f1100e53270b55271100c5522eb4d27100c4532ceaa6713424e0119758d350008612250aadaf100c442a8cb4e2f9c4efad9456a040008c822a92bb5f191a0040944656cf100c45326eb553100900819c46526b1008683aacb4d2b1290c011d689e75028941225689ded700823224aa46ed3080a44aeca45e51180e942ecaa5651100e532d0aa6671100c552ee9a627008c822a50ab6ef300828224aa3eed0114c119d68a67500906232ceaae7110086442ce9aead3004483acc9a6ab0118a1225489df700900819c464eab000c412a8c9a62f0094801a12795b5000462328e9ae29000861220e9aead0090a0119479e330080a44aac89de50080884aaa79da53080a8224ca5de5100c442a4ca46ef6008271a0895eab90900819c465aab0205222a90bb5e701a004094464e8f000443328a93e29100c47220a95ead300447328a95e2900082619c88566b0309674d3489c6b922823008a645d7ac2c23008853d93942c61008e625541510a0119679e33942e61008e6255485aa61008e625529a46baddc56c0c0a100ab49e8834e31215201a14795b76ac6fade458a0c0aac6d9de057a0c0bc4ef9d1456a040042a23008853d9302c6d9d6057a0c050900611c685eb34ac6dade057c8c084ae23008853d95008ca232c8a3e3351012b51e8834e39a46bbd5c56c0c051012a5de8834e3a09005118675e717008684a82459ab6100ab522893ce301142619c885eb3bac6d4d6057c8c000900511867567101012551e8834e30246b9d5c56c0c00100aa49e8834e39090051186756d13081075aa8935656008674242452eb0389034af548d6d1181044aeeaada53080884aeaa3da51181475a6c8a5651180e85aac9a5653080ea5a68835655008292206756ed3100c75a6aa45231101454aec8a5e702052552f0695e71100a952ec8a5e750900611c6856d314910019d7695750184e232d0aae6934a0800954695f70114e11a0c9a6b71224051186756d1019c222a88936f11009044ac672ead1008854ac6836af011823220a93ef514a080115469df781a407118255aa91224a0119479e3784ac23008853d9544ac23008a645d5009043328a93ef1042823008853d93022461009072d9485a461008e62554042461008e6255430808742aa95da53080e65a68855651180e442acb4d651100a44aeca45e712a8041a0474eed10088542c674ead009005118674e910184e51190b566901142619c8856d3500829220675aad000825220674ead,
  0x18826390a95e15301c26114895e9100886521cca46d30104c42a8674ef10104a33988a46d32014c408d674e150104a3328893ef101142a30c8859d33008e5090c856573004e51188856d301182a290685a4f008c47214c95e1510088619ca856d3000826190a855d301142638c895e1512980a20c485a4f018444398aa46d32018a30916a464f019c44094cb4e9120142a30c8859d320182a290685a4f008c4a314885a4f0104a7198895e9100000408c4645cb142c04114664e8f30812442eaa3da51181465a2a93d25100cc22a969a62f3009012256aadaf1298801a54895f72004c75a7489d2b011861220e9aeb7aa46b9ddc56c0c000904332caa3e333008e122169aead1008833ad0ab66b12280819c464eeb019c412a8c9a6374081484aea79da52004a33292bbe2944ae23008a645d585aa23008853d9344a861009072d9684a861008e62556942e23008853d955101465a2893ce30114292206756ed300901224eaaeed1009033ac8936ab0118252246856ef10088342ca93ead942c23008853d95011c252286936f15081444aec89de520052652ea79e294081285aaa79da52004c33acaa4669]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0xa494801968e0894590905fc0892720196a907140f0716a90208b006d4d205f5c70080d6040397019685033c000208ae0196a70196890080d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x274cb02394492c497e28e4eb11b69b11b69d2b09b92a4de829e67728e418274b0e25998226923d2599842596dd2405cd23949b22ca1b20bbfd21125420bbf21f12741e5abb1d0fe71c498011b04106d40e1bf3b31abe1a19507f0ff59318c6dc17996016e4b115463a12d12a148c5b12d17413eccb12b70f11b04411b04310e89c02091606d4d40ff5bc0402370403ae0403980e822b0d04d90c264a0b0268)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x3bdacd47a9143ab0513bd9a93bdac5462af3451f9c368918378f22378f643689c0368919448f5c448f873688b1448f5b438788338c55352934345cfd338c5a338c58425b481d108339e6213ab04a40d2f940d3181abdd219507e40d2f818c6df3aaa1341e0f215464212d12b148c6012d17513eccc12b7103ab04f3ab05040d33332095906d4d53f70fb3002633003bd3003b93e822c3d83f60c264d0b026d3c5ad11d313f3bdc8e3ab04639dad2388940378f21378f63368ae23688c8378f20368b04368ae33688c9338c52352933345cfe338c5932092506d4d331db833002433003b32e80b42f807f2e80b22d805f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x2394b92c497d11b69a2a4e0e4aefd34bc9d149a6c04bc9d2482ad901942f2c497b11b6992a4e124aefd22394c72a4e3a2c49ed49a6c122d3c5482ada01949122c6fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x6bdc8e52ad9d6a4e7f28eed2272d9e6a4d1c68688769644068691d2727cd67b78825a79425a79525a0de52ad66665adc654af3654b1220bd4a6527aa6527ee5449456493276368d162970261135660c94b5fe9535e1b065d82435004e15c036f5b04085a05545983675883dc57049b56013a4d9322531b005569161c14594da073540d9c531b2e52ad69518f550708b0070ad84c00d65004e04f80d64e05cf4d924d4c00d9088de6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4bc9e74bc9ef27170808c980532d9979e9ee08cfc80a13277df59208c6b569644208c5f40a124e7c8d3b7b89d37b89e87a85d052ad6879e9eb22e3b722e3bb78699622e8d222e8da52ad6a7754e27646af7646be6bdacd52b12c716cd6755ad3462af2128f6437ad4437ad7544adaa44ad6e44ad6d6f6ccc37b71052b12d339b34746f44339b0a4aecc3339b3a339b3f339b3d462af4339b36725126709b0940e79f6296bf6116c212d121716f445e1b0a5d82635004df5c03db5b040c3d84c173840b5883d83d84c80b02232e82412e823e2d80da724cb152b718716cf570ccb070ad9e708f8237ad4362944261144b6f6ccb37b70f52b12e339b316e6953339b066e53e0339b39339b3e6d82375004de5c03a32e82cc2e829e2e829c6c8d4f),
      (14, 0x7e6621532d9b79e9ef6f6f34271b092c766d68638369644568640827199367d1a425cae225cae34bc9e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x97926e94a93440e7cb9345ff9b61269ae4d499c64d98a91498a91698a9153894ab36942136942236948836948936940c32149b32144998af8c97944a02149102142f96c5d895120194a9338364ba9345fd9219f381190581190691940f8a8959190f54192d6887ccc2878f7f87ad9b194caf8cb6a087cca690eecb19312d194e838cb6a284dc8d90eecc194d208fa6c38e68988d301d19312c8bbdbb8cb6a48bbd5f8bbdb33696b03696e73696b136968a7f8916190f52192d6687ccc7190f81192d9d8bb1f28bb0e48bb1108bb1eb8a8925190f56192d6a87ccbc878f7d87ad9989ca6b88198b87cc9f86636819312e194e8485b69e84dc8a8365218119678298d6811968811aef7f8ad87f88b0190f55192d69809b2e7f8ac37f8ad67f88ae),
      (3, 0x3214c73214b99cd3b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xa009ac9f12719e85fa2f81039d0df5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xa1f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xa385bda29685a28ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xb845f2b39dafb39dbcb5198db7c5f5b691ffb51999b4c028b38d5db2998cb29998b1198cb0c605af45f5ae998dad11ffac1200ab0552aa4028a70d5da9f243a71dafa8c5f2a71dbca64605a51998a49999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2289
