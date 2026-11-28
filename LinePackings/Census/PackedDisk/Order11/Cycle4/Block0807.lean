module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0807

private def images : List Nat := [
  0x6ceaf8204b300807184cacca98a8023308882e757c9d56c102598041100642a0f6d6736d5f0409660124dabe0812cc024a357a88061848118044426b6d5f56cdf0409660120dabe4812cc0201b37c1025980411006722126d5726d5f1409660100e3088c9ad31a08c0221d38aead7d20d9204b30090a39b240966012927360812cc02024e6c1025980493e0da204b300957c1b240966010043098e9ad31a0082329126beb1ac9cd8204b30080000823392b8b4482024a7c4eda808812a4f69e34000462220b6cde02184a646697d4041194884db579012509103b6ae8d1af9204b300802314234133abe558bd44030c243806132b32a62a049af8204b30094945ea201861204884806715756562d7c90259804010c263aab4ce202184ca4d698bdb47c64812cc0220528008c3beab851af9204b3008402982448efac2b26be0812cc020082431d45ce279d22f5100c30915945ea20186120041198aa3e334c64d7d1025980412080a2a333bda02204aa3da78cc48202547c4ed5b6af8c90259804855af9204b30080835f240966010136be0812cc0200824299474e27008883328f8cd60945ea20186121b37c68812cc020a003491453da5945afa204b3008e15600330a99a8043094c9d5317822d7c9025980412004942ae5b4e02184aa46697b68f9c544030c24364f8d10259804ac1af9204b30080035f0409660100411a8a941af480823315493e29ab5f19a04b30080100d04494f695b47c66812cc02024d7c50259804ac9af8a04b30080035f140966010801214ca3a7138006111935a62f83ead9204b300800104a43da78cc023118a8bd33a8000100cc2a5ea51012122076d5ceac9b040966010061308a925f580080509103b66e0288c11a099d5e02284c33aa99c40f9360812cc0255d26c10259804acded8204b300840298234133abe157b64812cc024eaf6c10259804ac1ed9204b300802184854a2fab50201150aba6d3800003502598040104662a50abd2021848541f59b448200cea367158186111524beb0100ce8224aa34ae6d65040966010460110ea2e3368082329106ceaf010c2532497d6040314234133abdb57ca0812cc023a8d9410259804039b28204b30080018445412f9b5b27d20812cc023a4da410259804010c2532498d5e2400907557369c0430950aa5f368082331527d6296c1f49204b300957365040966010002004871db1590024299275227]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32280 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 1, 0, 1, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32281 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32282 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32283 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 1, 0, 1, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32284 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 1, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32285 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 1, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32286 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 0, 4, 5, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32287 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 4, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32288 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32289 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 1, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32290 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32291 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32292 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32293 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32294 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32295 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32296 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32297 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 1, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32298 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 1, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32299 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32300 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32301 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 4, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32302 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32303 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (25, 0x24212e280b2e261b18242131230a6d210b731e0b7404213204212f1d132c1a24fe1821301601c10d099414002d1224ff1021340e0e670d09b80a0a2f090e740625010421330291170012e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32304 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32305 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (3, 0x2f0b8c2c0a7a2a0ce8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32306 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (1, 0x30910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32307 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (3, 0x2f0b8e340b8f331349)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32308 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32309 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32310 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32311 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (19, 0x4e0e834c1f214a0b314800944713124414e4420190401f223d132d361fa2361fa3361fa43e1f963d13313a1f9f3a1fa0381f94381f95361fa1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32312 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (5, 0x561f9d5500eb530be0361f9e50910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32313 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32314 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (55, 0x6e23136e23089216579823dd961ef495165a9215589025298e230f8e23108e23118c01fd8c01fc8c01fb8a01f2881525870f068501b08225417e23e97e23ea7e23eb7e23dc7e23db801dc27e23ec7e23ed7a1b907e23e57c09cc7802107a12a6780216771580740bbe73210d6912657025306e23146c91355a156f6b0b9c69126866253f5e23e16401626225435e23e35e23e46002185e23d85c91375a154b5a15a358016a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32315 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (69, 0xa91730c00e85a41ca6a222eb9d2063be23d2a6231ea6231ab219dcbd1311a6230da222eabb2067bb2068b8184aaa252ba6231ba6231d801db3a6231fa6231cb601f5b601f67713f9b520698501b17e23f0b21a177e23dfb023d173210f8225427e23ee7e23ef7e23f17e23e07e23de801db57e23f27e23f3ae1e5d78021777148bac1b3e73210e6e23186e230c7025311d133090252a8e23158c01ff8813e58501b28c01feaa252ca91783a62320a414e9a414fda222efa019189f20cb9d20659b14c07025326e23196c91365a147a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32316 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (21, 0xce1f25ce1f26de1fabdc1f31da1f24d80187d61fafd41faad21b7ad2126bd11203a41509ce1f28cd911dc30b89ca15a8ca154fc915b0c70039c40bb4c30b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32317 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32318 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (29, 0xf222e9ea230bec22e6ea2316ea230aea2309f422e8f12066f222ecf222eef222edf12064261b1bea2317e801f4ef1a58e801f3ea2307ec22e5261b25ea2312e801f1e10aefe60b9c261b26e423e2e423d7e21b68e10b83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32319 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (6, 0xfe22e7f81f27fc1b2ffb0ac5f81f29f60a86)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0807
