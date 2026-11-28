module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1405

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 8, 7, 5, 2, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 8, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 0, 8, 8, 8, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (12, 0x200d0b4d8b1a5d4678b011d3adc4b6c0c8efd12004895d8f3c554a18d9d9420122eab12763f29d1420122eb312763ed20048a5d8f3c553a1dcbd102011ec9aa271887bc902011eca2a27184abd102011ec9aa271b84200d0acd8b1a5d66795011959d8d17a848692720048a5d8f3c553ae51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 0, 8, 8, 8, 7, 5, 2, 0, 1] 4 7 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0xbd144009e68224d98bebd144009e68224d98a2bd144009e68224d98b0a5e48101e661151191fa5e48101e6611511926)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 0, 8, 8, 8, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 8, 8, 7, 5, 2, 0, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (9, 0xb4d2c202903094fedd1b4d2c202903094feb13b466a2028e3090db44cb4d2c202903094fedd2b4d2c202903094feb14b466a2028e3090db451bd1020122e62a673443bd1020122e62a673456bd1020122e62a67348c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (13, 0x11959d8d17a8486929aa66e202ea11a0d5a6b40804546933becd39f1b452c2028e30952e3179a62c202aa119d74a419a62c202aa119d74a42b3e2a2028c309129ddfa3eca2024c3091097c09a62c202aa119d74a719a62c202aa119d74a72a3eca2024c309109809bc902011e662a9118ada3eca2024c309109826)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (17, 0x2004aa4dd13a596edd6011d3adc4b6c0c8efe920048a458f3cd56b4642004ab4dd13a595eddc011d3adc4b6c0c8ef6d20048b458f3cd55b473bd1020122e62a673ebfb288012232a35e7b681b2880122326d1e7b633011959d8d17a8486928011959d8d17a848692640804546933becd39f3bcd8400a2642a8fe491bcd8400a2642a8fe4a2bcd8400a2642a8fe4a340804546933becd39c5a2040229ec9da271d32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 8, 8, 8, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 8, 7, 5, 2, 0, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 8, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 7, 5, 2, 0, 1] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 1] 9 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 1] 9 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1] 8 8 w = true :=
  ⟨unpackHints 5 15 76 [
      (42, 0x352ed10270711493be415a6b302904118f8dc1bceae0112253227d03e8d533202ea119cd4e258d1f62024c3090b98d031002a5d927c549a15fbceae0112253227d03cbceae0112253227d03d040c2936f4795693eac7d2f2202281198b073c11006b4d554c58f28a75008c8d853ab8c8c58e4da71202aa119cd4e904da71202aa119cd4cba3080495e147b50b246a4da71202aa119cd4d314d671202ea119cd4f4e11804b56134adcdb1329de8c01222429e78c179de8c01222429e78c189de8c01222429e78c194da71202aa119cd5007acece0112253227d006acd31202ea119cd4b504deae0126253227d17d4deae0126253227d128008d0adc8d7c90a8ee89deae0112253227cfcd9deae0112253227cfcc04d31202aa119cd03ab008ce9dc956c10a87379deac01222429e78d4b9deac01222429e78d4a9deac01222429e78d4c9deac01222429e78d4e9deac01222429e78d4d8d2ef202681198b075a8d2ef202681198b0ac7bcaaf202281198b073a008cc8d093b390a859d7caf42020c3090b91e4056f01196463a698e1b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1] 6 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 1, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 1, 1, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 0, 1, 1, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 1, 1, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 1, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1405
