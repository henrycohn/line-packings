module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1233

private def images : List Nat := [
  0x45447de833b64831002655d3526f0b008e129903225470090129923229604d84addc34ae06a591162853710067599351011a2046040c2bd5c55a66cb51915100f92046656d3838c55a04065dd5940c55a040a4aef5100d820460388c81855b490a01848838979558a45a916285371006b51116285371006008d2231d442ad005111628537100655991a100f92046a59915100f92046659d351011a2046051915100f92046756cc940c55a040b55cc940c55a040008d0231d242a96055cc940c55a04055a8f9100d82046652d15100f9204695aaf5100d82046bd5c024d2c89c6b510024459679e75011d3b89503228c011d6a89503224c01194b094e32212b4d4405222435e7b4544051e2449a7a5944049e2441a7b20402468a99ded63af59901152046a594404a22435e7408045524fb3606b204023e8a89db220048a30d654dd0a204023e4a89db7011d3b09503228cb514204e24624ef01191b094e3225451002446cd79e7501194b88cf52250a308015e2a93ce945a71789543008cacdc405d2683563b3e8812a20232679c5840552675d63bc544051e2449a79204025deaa44ed452ef8a85361006459f19a85561006bcd4405222435e7a2040246ea99ded51002446d479e6c83ad55c8c56a040011d6a984d8490a83ab75c8c56a04001196998557410a9204023eea89db520048a2991b4dc6a204023eea89db2011d5b984d8490a01195b88cf5225001193a98577410abb5020522454cefa288015de8934f1a288015e286bcf3bc902051e4544ed9808cb18557410a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x655c00cab9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (85, 0xddafa0cd9da2f2adc6ed7c066cd917956a40fb18e5b368fb5730fb80c19b3b82e60107dc030cd9b4172ffc3ee04066cdc0b98081f7008db5de05cbfe0fb80e6b8d802e60187dc0532c4b01730043eda5185dbd237d621f6d1cc2ee291bebd0fb698617720b9b0987db462c9e0c5662143eda5964f0a2b3700593cb43eda4964ee22b30f85061886ecca13dc8923687837664c9712d11b44220689040d1647da450ddabf1db03e2f2c445e5678ddabc19b0882f2b3040c450a184c133a78206e203ede7066cec0b981e1f6f303366c05cc0d0fb79e19b36c2e608043f69057ec20463001cc630398a802326a0ad44815a8401186e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (34, 0x131f710fb540433a4eb6debd6699f2ce7e73b8b14af4ae0d71932ac539537dd2a6fba125dc9289dea513bd29e5f2131a68251179433a529290d0ee35e1dc6a93fa9d08ce6d910eee881b89433a50806f80fe99d9e649c3b8b120e64881cc9d839917)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 4, 2, 0, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 4, 2, 0, 1] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0xbb45f5768941dc58e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 1, 1, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 1, 0, 4, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 4, 2, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 1, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 4, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 1, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 1, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 1, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 1, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 1, 0, 4, 2, 0, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 4, 2, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (41, 0x3de0fa6015d8f78511ef093300ad96015f2c02be1805753de1197bc234c02bc98057bbfd9907cbac2f78a41ef149bce105772290ea11b9c85bc3710d67015d6dc3551b86a9b70d576e1ab2dc3561b0047b5a6506b4c9ed69939addf235bbe56b77c6d299359c770328223620c84c038798070daf062e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (17, 0x4ab44e93cf6923ce1e3710bc7b2498f3b431b8a2580579c50d558a1aad10798618574c292368332a306654a0d328c0062f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0x963b2d0c2ba20cca9cb1c36)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1233
