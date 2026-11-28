module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2335

private def images : List Nat := [
  0x33a5540810b308a04cc2756eb2a62c931238de84019cb50ad161014920ce4cc80756eb19e2cadc048a6635b5c64dc048cea35b5c6012f58184e6291205db211a0eaa5658dc049a6a35b5c634c026de8f8a544054048a6635b5c6bc4047d6434ad869c480652e919dea9c480656e919dea012f37184ca291001291618579290e33a1540813b308a1229751012838cc012b79204a638d0012d582052530ce1225751015838cc71ab22005682d0d81a57408157308a7d40495e076ad0261ad22005472d107d40495a076ad024d4048cec35b5c6a82ed8184e2291280ad5718124288ca8ad3718104288c98ad5718104288c00a93718104288c15c065ce898bd848dc04a3e476ad02b9a702005472d0d044047d6434ad8604c468de855b5c812a3630092a3d89332f2100948a54f059b211a0eaa565041b411a4eba5658248075eab19e6c15aae0118a89e69059b21228a89de5ba4807566b19e2c61af42004e82d12122f4300909354f12a7630088a3d91b9a55408107308a01a55408107308a35c026d64f8a544024807566b19e2c122f43008e83552342f22004eaad0daa48075a6b19e2c9a480756eb19e2c332f21008e8a554142b6200c8935cb332f41008e9a5517c004a5e476ad0250ad361014440ce012f57184c5491088af56100a448cea02ed9204a238d0b0ab36100a440ce98a976100a440ce02cc285ead2a66e00ab36100a440ce150065cec98bd848c804b3e876ad027c40495e834ad86122b2300968354f012d3618545410e8cc047de834ad86122d23009473550122f4200d072d93012b7408cc74e0b122f2200d072d9433ad0100946255212af1200d2435d550a76200c8835d5012b63090a93e0d98ab6200c8835cb00a74200c8835cb012763090a835d58a4049d6e35b5c681af21008e6255480ab73008853d93122cc0115479e33bd48074d2b19e2ca9af21008e6255101ab21008e6255112c06acec98bd8415cc0652714956e34c40552f1795a80548074d2b19e2c98af43008853d9100a753008853d911228c0115279e37009f42224682eed3540285a4d7a544150c065a714956e03c04956076ad0214406a5e497b54433af210094625519a4048dea35b5c614aee01a14695698a404b4ea35b5c604e362312eaac6705a342312e9ac6712aae0119689e694c4049de877b54202c469d6e56be08012f53090c5464f012b7408ca645d335c4054ab1795a814cc065ab14956e024048cea35b5c614c065d6c98bd84012b33090c53e17abc0495a076ad028bc04a5e476ad02]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (46, 0x76588913aba1d97f4448448765880ecbf91d961e4345f08689390d17d21a2503d106c7a20d0ece881d9964352068623a70bb8911770d2299000532518a64a414c6f0298de4532138a6428131c52203bcc4168e8794950c77461638ac241e9830dec0c77441638a8241e1830ded00258e0062c800c580018b1041b120446bc00c2f801860)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (65, 0xec9f14997708c91e8764fa204a1346429a3b27c1265dba3246e1d93e63b27c90250922b2af45655c8acac10253a22aa9b4094e48c853902539a2aa9c4094e23b1b98763738ed0041da10281283502506218c6e1da0062ee301025058f43964094147c846ca46e41e01a13a1b426cef88e46dd9a03aa131c446cef90a46e09a03ab131c36669c54a46e1188248131bc6004b6c0096d0012d900258c004b1400c578018ac00315a0062b8bc5e8968c0e2b23de523730980629205a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 7 110 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (43, 0xb81e9d6d68bad8ee80f1254b019c558f3dab1e6d50290e0447c0862fbaa4590218d724341688682c90cfcd219f98432614864c20111f10223600446c54a5a1913ab71d9688a52c81025a7a04b501e883ea4a2a149430a928f65254b4812e31495172809174e4f9c7236dd3011c030deb0031565e307d282df80185e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 1, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (33, 0x3d4b428948d10d2d05ea58fc2498484930b0447960189f3f21e37a50c0f4a29de947abe11e67a97a8f4a8b5e04953abd0d766f22ecde41c93eebb379a757b26e49f95c138ab70de36c0490d43709a0c68b38708650df8c416f9845572f859c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 0, 2, 1, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (54, 0x2988e28ecbcf9930cd0d392aa62c70f4429a63d4b4af38e8e0a0cca1529942933286f2828e65051e61a8fb8351f6e7dbaa4e4171994296fc61edf90e14d4f2d9a9ee13261b2650d5c34e8f8699730d3a421a65d4b87a39597a92aa8b61a743c02a5b869d0d24841c2c6f748019e061bdd1eee882c6f6c603c3061c551eee8c2c6f64603d3061c560062ce2c2d5c111dd0030c200618800c32001863)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 2, 1, 4, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (59, 0xfc61defe3986191bd869a61353d361a698cd4f4ec942138c91aa5658fdfcb41c648d10d348e1a6915fcd23c423678846d3008d95db148bb626376c4caed89f6211b5c33cf3867a6f008f95fce86bb54b77f3a1eedb935e3d8dbc7a03729cfaf1e805db727b94e516e9f382c6f5da8238b21b6f6062d19c382b38706670e06c230558460b308c18611832c2305d9c382338700670e0ece1bfd94335b08aadaf3ccd5a0166ac2e52f858b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 4, 6, 4, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x1a479a1e0a4ae807a3cf5a3b9e3bcf3448be5066d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (42, 0x3ba2c7765128eca2fbd72d41843ad44a46ae99e9d7f34c6127e6424fcd806264fc857e1a80343500795514ef84792fe7485fccbae61dd1cafab38e712cd503e9aa07b3540f385df2370e1bdf0756d43705a0c6833873cdd0e74c22b1f6860bed0c19da1831b0352b606a6ec0d4bd81a9db035335839bea059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 1, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (38, 0x2fe725765127eca2f9d72d3d843acc350b2e99e9b7f34c201898bf215c86a1077f401a554306211bbbf9d1f7f32e5b8714f2be9d1a8f1d3542a66a8544d50a7e177c4dc388b7c1d5590dbbb0316ec231199c39db08ac6da188db4305b6860aec0d48d81a93b0351fc8327780bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 1, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 4, 6, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x3d1084c2505984a0b5ccb45f7439ce69487)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 5, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2335
