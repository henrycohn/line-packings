module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2310

private def images : List Nat := [
  0x8d10275a6033165bc880542a2331e9121d4200d78ad929288085aa2331e901152408d6abd91ab902942e0331659b90285aa0331658b902ada6033165a288084ae2331e91221651013a38cc0115282057a30ce0115482052b30ce351cc85a60229238008a408d693d94151c88de60229a73204084a8c22acf90910200d4bb5cb9008a408d6a3d91130c075a8822a51130c08da8822a4f31002a314e44257ab9029da203316583902ada6033165a39029de203316582880ada42331e954102a4ae0339a582880bca82331e95410295aa0339a5039028526033165100cc82096a494f53080952c233a2994102552e0339a59288085a82331e90288084a82331e90308054a8233a29300487309095156a59c664a20121650008a408d2a3d91110068214e65257100cc72096a495011804b398854a9130804b390c54a15100cc8208eb5152a890e200d68ad925008c408d4b45d3331d4100969a551659c68d26012165619d4200579ad10651c68de601216550910200d6ab5d330048b30909514f3004873092a5951859c65ce8201189619d6200549ad108008a408d2a3d9650910200d2bb5d58090e200d69ad946008a71856a4910a19d6200528ad0d819d640813a308a628808da861224f155c88da60229a732040bc24c22a8f5008c92054b38d01560875a60229a7320407424c22a979091051015b38cc5091261014b40ce320409d9cc22a15130c09bac822a9132040aba0c22a57a808a82057930ce9008a82057a30ce]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (53, 0x8ae5011196021de8304398606d10c0ebc182b303055c0b058c1438f0022b8004463098ef00115c202231c043bb8087780c0f42182190403360606cd0c0eb42019b430557060ac70e380e022b9004465050f59010ef2182178303648607590c158c182ab410c8782144b0115c4022320287900386ed0824120864481c2fa82145801160c022c0804581808b05030e94022c10045718088c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0x6046bc942df9c8d89200b56741630d08d29811a1250b805c363c802d38f16551e2cba3a799068fca181e72391b1c4016ccccf351c8d87200b546646bcc0f351c8d91200b646c60e478b011a1e8d332342607a0cb86cc9694ea1e2bf6527e20ace6d0f1601293f2a527e1ca4fca149f93250ba84a174c942eb0c962227234a4e7a3464b011285c1221b2c4a1754886d01005a8200b4c3257b478b308f1619192cdc32587864b300c965d1d3cca32584c68fca8c9601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (61, 0x3285b3650b64a83639702ea2a0d915c0bacca16ad942d533858c541b12b816fd506c3ae05d3650b4aca1699942d43285a7630b12be3655802daaf8da05f1b2cb81755702e0ad8d8f5c0b80b63665640232a0e26500c82ac1aad5070f298dea500c84a017453802426009d1e2cc0347e1d2cb0b0f1613483cca90799064af40f166e192c3232598464b2a8d1f88192bf68e0121103aaa105973e244c3c59a064b170c9668410eaa8218ccf89139e0619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x3c9839770b6a443654802d2ba05891e2bd0285859c8e6d3786426f0ba2e037a8e470f0f15ed0e29d4de1904e47133686ab69244cd6165da4913838619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x220633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (28, 0x630b3912167a302c5b1858b8a0b3d12167d8c2c545059f8a0c611218ba282da45062e890c610e18ea142d64285ad830b1cfa1c9df439f4005d27e0d84fc1cea002df3e87427e0d82fc1ce5f43a63d8b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 0, 0, 4, 6, 4, 1] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x1221676442c6c7059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 4, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 4, 6, 4, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2310
