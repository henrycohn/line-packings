module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0018

private def images : List Nat := [
  0x10ce4094cace364d4736aeee200d09dc715a6ac200ce010cc409569c5f404ce97c68c2004aacce97c6cc2004a12900bd18474cf1011c2b3148a44f3201ca8184895db52018a7184885eb3019c48204a95db50090a8180474ead0018471848855732014e408d0addb29d4715a6ec200ce001426100674d31100c49214ca45f70088871a12bb575008869220eaadb701882bd1c8835730104ea29969a4f120182b38c885573509888100693ef550ac871006836b32018ea204692ef10104c819d69a575101069288ca45f720186a284895df10100a9b99489c6900082a38c88357330090b2848a35f3100cab388ca4533008c4b410a93db500904b38cca4573000c2a308a93d3112140bd246834af71010b299548cf301844b41cc9a575008c49214ca45f701882b3a08935752015471848836f3040c0ac9c46246b0008a8184893db52300ea2ad348cf12300a9bad489c690100ea299348cf12018e408d0aaef27100a81848936f5b100a71848836b330044821ccb4d750184c8208a93ef50100a71848836b3059d511a0b2b64898082b3148a3cf105e8f22a271a66c05e551220d2adc6b0082a314893cf105a932322919dea0288c92046856ef1180861152bbe340184c9208aa45f71181051112bb5f43004e92216aacad50082b328893cf1008c4b398aa4533100caac112bbcad510168184893db500082a314893cf1100c8aba12bb4ab754048184893577b4c047184883575a5c047184883573012571220d5d5c604c047184883575ab80481848935779d8047184883575b38048184893575b50047184883573758048184893575038048184893575050047184883573010469214ca45f7000047184883573b01d511a0b2b648b0eb25b606011c9b828f22a271a66cb02551220d2adc6b0a5501a0d5a5c4b82932322919dea01882b31c885573301c2b308aa4533008868290eb4db50104c92154bc4ef0104a819ccb4d352014c92046856ef0104a71994bc53301142bd18674d313008ea284895db13004ea288cb4d3101182bd14893cf1008c4b390a855b310088a30ceb4d7100082a30c874d7101142b31c68553312980bd10693cb101844821ccb4d752018a8184893ef5019c49204aa45b720142bd18674d3120182bd14893cf1008c4bd18a93d310104ab38cca4533]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x4b42808ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x185bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (27, 0x5917c88ced7919dbc26331a5717d4a48ff93199925805046357484cc61099981e33183b18146a2fa8c998d1623fe284800482a90840280a1aba1fc90c28ed786c5f20a3b7811181418ccc029999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0xe4d881beda13536206459bcc36d097166f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0x1506bbaa0d764219d2a42dc9506bda90b76541af4a42dd508675a808ac4a1aea9435d1385baa0009a4c012898024cf803ba50d794816e89435e1205b9a30cea44115a8433b10004d9f00783c2d0e463540f05629d0001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (34, 0x2006ad3f0b08801ab6fc2c29f49343d061b780120ee6c55dcd8bbaaa2b7597a2e66c3dccd88b81671702ce0de9c1dbe5553616766c2ceec32f9dac69f31bc01619660d34e3998547b28df9637806c32d397c4892e538d5a9e8ab208d5641d6ab0de5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (64, 0xaf73477117ac8ce42919ca8aa2413214f848cecf119da4b6c9de5717daa891cda46bd889af1658a4ec2ff357914a231a10463562226c3d6e4eeaaeb7b531c9ea6395c684061e32c747a6028748a8c99899e26973a4c1e9c1e3cd8361a406d63c65be8e9f550e40219331f3c63867491c4d855999804b3300b8286af4b5d620fe48a14cab6565794964030a3b6014cb0c28ede844728088c0d1136de425a64717a38d080f140cda226e243cd93879b87080f2a0e6e3854f2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0xc65b014ccb8319750533377cefa6f0ccedd999e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (41, 0x4853e0233672466cfadb22115c5f4aa249d691afb7ae7f118c59dcdfa5b4da676270954c6fe1e32dd474f8e872008c998e9e31c13a48df5c27fccc02ccc1621982c8357679673d31d2e417a300af398736616f392c959985c332a2ede48411c601038b38db09d180319740533355b331f00017e00026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0018
