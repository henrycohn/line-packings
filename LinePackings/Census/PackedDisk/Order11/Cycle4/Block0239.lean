module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0239

private def images : List Nat := [
  0xe2020612152ab684038c242a136d27169dea49002018524114ca45e020206121527b4487288034592a808a72046a3233122125100e33282449ea202066500453e48130d0a9802ab98492a29110158214c93ce011a0a2228e9b400239023499158e697c68c5980430813a390a834b49440453c676a0c2055d042a4d288c0ac1cc54d25a808e408d264573a440453c676a18024dc6151105c00472046a326b50090408d474db01214401a6ca3c4ea100662d3190a8e019932a62a15260332254bd4694002450ad7a9949808a88cef409103008a6beb2331c810093546af48d92ac4ab302558808a78ced408069c104a29ed8d1834cdc032cb148d8faccab30048830c02494fa812363e332acc000090408d272da2438c0229b0ac84aa180463e299b0ce5100282255809157180a2326f48d948ccab3024024102351cb6a84861006aba719090a200d5645ef69d52ac0a810048730c024152a8048510069b22f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9560 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9561 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9562 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9563 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (85, 0x60bb80840581080a440d9e860bb708408c1081242102284204e084096107dc820fc1841f89641b30c040f5705802e0b051a4d40349621699938d26091035f8206d44305dc860b455462e034986c8948d8d258d5462ac349868692c591398a1a4c2c10803421005290f2e22525634964c89cc90d2620083f600c29580002204200608400e10802421004030a554c5b6e949534f1a801e34ff1a4c50349658894920d25953c69fc0000e0e93572229423a4d5a803b4cf1a441e348a3a4d5e6c3bacc813199025b2e02b2182ee820ff2841fe22a14ee4c6e38895788d25851e73943497f058d7e881b530c1776107e9c18530000046)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9564 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9565 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (66, 0x169993371a746815bad02dfa484a13a29ec225238a8c551b8d3191398b6e34eb242779a056811292c227326dc69eda0566262db6745ad678d3dc894929e34f610350f042f8a31402c6280488529110a5261179cba2d6a3c6903044688f1a401e347f2255e4dce811b8d3e340adf681700e42d45c85a5b90b4c72169ae42d55c85cdb90b9f68150afc2991f85401139967215d8206a01a0566b40a58745af644e641c8575881a7a785898e8b5e9b9d18ad370e7215e0dc6a05a0570340a69)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9566 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (13, 0x200ac8a2574ee8b5ccf1a3f1e347d745b00dce89e5801dcd0a639c1f033429a8f119d4b0045)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9567 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9568 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (42, 0x2d05185a0a17b414596429d2d05295a0a70b414d9642a06d0526d90b7bb215b16429d6d0529da0a73b414ef642e2aa0aa354159ea82ac14c56baa0aa2d4159da82abf4c540298a7653158da62b5f505442a0aa254159ca82ab7583b9ab07b5d60f85a62a174c56d2a0aa154159aa62b7f4c570298adad31552)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9569 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 2, 3, 3, 1, 1, 0] 7 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9570 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 3, 3, 1, 1, 0] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9571 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 3, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9572 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9573 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9574 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9575 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9576 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9577 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9578 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 3, 3, 1, 1, 0] 6 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9579 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 3, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9580 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9581 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9582 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 2, 3, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9583 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9584 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 2, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9585 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9586 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9587 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9588 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 2, 3, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9589 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9590 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9591 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9592 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (6, 0x320ad66415adc41ebd848b5af05f5dc00fb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9593 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9594 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9595 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9596 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9597 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9598 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9599 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0239
