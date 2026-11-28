module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0603

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24120 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 1, 1, 3, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24121 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 1, 3, 5, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24122 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 1, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24123 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 1, 3, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24124 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 3, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24125 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24126 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 3, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24127 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 1, 3, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24128 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 1, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24129 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 3, 5, 4, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24130 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 3, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24131 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 3, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24132 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24133 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 1, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24134 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 1, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24135 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 3, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24136 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 3, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24137 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24138 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24139 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24140 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24141 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 4, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24142 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24143 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24144 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24145 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 4, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24146 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 4, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24147 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24148 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 4, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24149 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24150 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24151 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 4, 5, 4, 1] 4 9 w = true :=
  ⟨unpackHints 4 14 65 [
      (5, 0x4030c243e4a8013e121ea20270330186890f5101381980c3080618487c950027e024948145867413e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24152 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24153 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 0, 4, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24154 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 4, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24155 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 1, 0, 0, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24156 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 4, 5, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24157 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (28, 0x40a00228ef93211a100a122076cdc081c80509103b66e045a24388032e2c90140740c81026c2283ea808a119898c9d029848800ce2ae6c0a16024846625717408b011823392b9c21220948200cd9ba26b2048710065c5920468a1480461d3175ac020146121b3744045a04a3008f8b27142c80818486add2014c8128c023e2c9cecc201823392b9c254580483008d7aa3c3b44a410066cdd135800231023456e9c207935477c40448d75180cc100897aa0c70c02700cc2a62a61daf8b069980cb287d52018811a2b74e116900a3090f6c26091080518487b6131516003069780cb2b09c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24158 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24159 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 2, 1, 0, 0, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (79, 0x3a664081161141fa20e320409b08a10a307190204d84508329384c3020a2262f98a08011477c99066a0e320409b08a1063370986041444c5fa341820113353c64699cc100898aa42b60ce608044c55215b22440067157360eb97404c3024a226321a202718126117a3b9d0130c0928898cba8809c6049845e8eb440ca1026e23149f0910019c55cd840c1d3320408b08a0fc6e9990204584507e7838c81026c2284283a0261812511318184e418046c9518182674002415b254ac813a60330a98a805eba02618125113197050700cc2a66a04ca2440067157361c05838c81026c2284184dc261810511317e44a410066cdd1349e24024a23a2c399ca64c8e3022a12175689c08208c928e0140c8708045cd91542228010a23a4c399d612146011f164ed5e81843090f9c1607d806700482b60ae338070986041444f1500204e3020c22fa0d01c6408116114c6180e130c082889e28cc74c0450cf140ca6141c4019696480cc31d3011433c503291d0130c0928898cb2c74c0450cf14111f63a60228678a08908910200cd5ba642fd8e9808a19e28221cc74c0450cf14111b63a60228678a088eba026181251131909d06008a19e682c13163869980cb2925f12810419d369704589009288e8b0e672e2961df200945cde62702082324a3805112146011f164ee4f090a3008f8b27788050418046bd5387082820c0235ea9c27012146011f164ee6d38c09b08a8a475e7448518047c593a192e80986049444c65a7404c3024a22632dc52c3be40128b9bdc0c8808a19de86390070986041444f14e031c34c40659592580c07308a8a47caf00e130c082889e29e04b0ef8004a2f3d474cc81022c2283ed81c6408116114c6000e320408b08a6306070986041444f145)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0603
