module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0380
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0381
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0382
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0383
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0094

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a15200 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0380.g15200 ⟨trivial, trivial, trivial, trivial⟩

theorem a15201 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0380.g15201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15202 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0380.g15202 ⟨a15201, trivial, trivial, trivial, a15200, trivial⟩

theorem a15203 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0380.g15203 ⟨a15202, a15199, trivial⟩

theorem a15204 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0380.g15204 ⟨trivial, a15203, trivial⟩

theorem a15205 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0380.g15205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15206 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0380.g15206 ⟨a15205, a15204, trivial, trivial⟩

theorem a15207 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0380.g15207 ⟨trivial, trivial, trivial, trivial⟩

theorem a15208 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0380.g15208 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15209 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0380.g15209 ⟨a15208, a15207, trivial⟩

theorem a15210 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0380.g15210 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15211 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0380.g15211 ⟨a15210, trivial, trivial, trivial⟩

theorem a15212 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0380.g15212 ⟨a15211, a15209, trivial⟩

theorem a15213 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0380.g15213 ⟨trivial, trivial, trivial⟩

theorem a15214 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0380.g15214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15215 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0380.g15215 ⟨a15214, trivial, trivial, a15213, trivial⟩

theorem a15216 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0380.g15216 ⟨a15215, a15212, trivial⟩

theorem a15217 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0380.g15217 ⟨trivial, trivial, trivial⟩

theorem a15218 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0380.g15218 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15219 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0380.g15219 ⟨a15218, a15217, trivial⟩

theorem a15220 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0380.g15220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15221 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0380.g15221 ⟨a15220, trivial, a15219, trivial⟩

theorem a15222 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0380.g15222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15223 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0380.g15223 ⟨trivial, trivial, trivial, trivial⟩

theorem a15224 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0380.g15224 ⟨trivial, trivial, trivial, a15223, trivial⟩

theorem a15225 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0380.g15225 ⟨trivial, trivial, trivial, trivial⟩

theorem a15226 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0380.g15226 ⟨trivial, a15225, trivial⟩

theorem a15227 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block0380.g15227 ⟨trivial, a15226, trivial, trivial, trivial, trivial, trivial, a15224, trivial⟩

theorem a15228 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block0380.g15228 ⟨a15227, trivial, a15222, trivial, trivial, a15221, trivial⟩

theorem a15229 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0380.g15229 ⟨a15228, a15216, trivial⟩

theorem a15230 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0380.g15230 ⟨trivial, a15229, trivial⟩

theorem a15231 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0380.g15231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15232 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0380.g15232 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15233 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0380.g15233 ⟨a15232, a15231, trivial⟩

theorem a15234 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0380.g15234 ⟨a15233, trivial⟩

theorem a15235 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0380.g15235 ⟨trivial, a15234, trivial⟩

theorem a15236 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0380.g15236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15237 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0380.g15237 ⟨a15236, trivial, a15235, trivial⟩

theorem a15238 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0380.g15238 ⟨trivial, trivial, trivial, trivial⟩

theorem a15239 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0380.g15239 ⟨trivial, a15238, trivial⟩

theorem a15240 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0381.g15240 ⟨trivial, a15239, trivial, trivial⟩

theorem a15241 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0381.g15241 ⟨trivial, trivial, trivial, trivial⟩

theorem a15242 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0381.g15242 ⟨trivial, a15241, trivial⟩

theorem a15243 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0381.g15243 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15244 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0381.g15244 ⟨a15243, a15242, trivial⟩

theorem a15245 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0381.g15245 ⟨trivial, trivial, trivial, trivial⟩

theorem a15246 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0381.g15246 ⟨trivial, trivial, trivial, trivial⟩

theorem a15247 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0381.g15247 ⟨trivial, a15246, trivial⟩

theorem a15248 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0381.g15248 ⟨trivial, a15247, trivial, trivial, trivial, trivial, a15245, trivial⟩

theorem a15249 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0381.g15249 ⟨a15248, trivial, a15244, trivial⟩

theorem a15250 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0381.g15250 ⟨trivial, a15249, trivial⟩

theorem a15251 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0381.g15251 ⟨trivial, trivial, trivial, trivial⟩

theorem a15252 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0381.g15252 ⟨trivial, trivial, trivial, a15251, trivial⟩

theorem a15253 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0381.g15253 ⟨trivial, trivial, trivial, trivial⟩

theorem a15254 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0381.g15254 ⟨trivial, trivial, trivial, trivial⟩

theorem a15255 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0381.g15255 ⟨trivial, a15254, trivial⟩

theorem a15256 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0381.g15256 ⟨trivial, a15255, trivial, a15253, trivial⟩

theorem a15257 : GoodAt (mkPar 10 4) tab10 [6, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0381.g15257 ⟨trivial, a15256, trivial⟩

theorem a15258 : GoodAt (mkPar 10 4) tab10 [7, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0381.g15258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15259 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0381.g15259 ⟨a15258, a15257, trivial, trivial, trivial, trivial, trivial, a15252, trivial⟩

theorem a15260 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block0381.g15260 ⟨a15259, a15250, trivial, a15240, trivial, trivial, trivial, a15237, trivial⟩

theorem a15261 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0381.g15261 ⟨a15260, a15230, a15206, trivial, trivial⟩

theorem a15262 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0381.g15262 ⟨trivial, trivial, trivial⟩

theorem a15263 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0381.g15263 ⟨trivial, a15262, trivial⟩

theorem a15264 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0381.g15264 ⟨trivial, trivial, trivial, trivial⟩

theorem a15265 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0381.g15265 ⟨trivial, a15264, trivial⟩

theorem a15266 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0381.g15266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15267 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0381.g15267 ⟨a15266, trivial, trivial, trivial, a15265, trivial⟩

theorem a15268 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0381.g15268 ⟨a15267, a15263, trivial⟩

theorem a15269 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0381.g15269 ⟨trivial, trivial, trivial⟩

theorem a15270 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0381.g15270 ⟨trivial, trivial, trivial⟩

theorem a15271 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0381.g15271 ⟨trivial, a15270, trivial⟩

theorem a15272 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0381.g15272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15273 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0381.g15273 ⟨a15272, a15271, a15269, trivial⟩

theorem a15274 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0381.g15274 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15275 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0381.g15275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a15274, trivial⟩

theorem a15276 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block0381.g15276 ⟨a15275, trivial, trivial, trivial, trivial, a15273, trivial⟩

theorem a15277 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0381.g15277 ⟨a15276, trivial, a15268, trivial⟩

theorem a15278 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0381.g15278 ⟨trivial, a15277, trivial⟩

theorem a15279 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0381.g15279 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15280 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0382.g15280 ⟨a15279, trivial, trivial⟩

theorem a15281 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0382.g15281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15282 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0382.g15282 ⟨a15281, trivial, trivial, a15280, trivial⟩

theorem a15283 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0382.g15283 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15284 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0382.g15284 ⟨a15283, trivial, trivial, trivial⟩

theorem a15285 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0382.g15285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15286 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0382.g15286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a15285, trivial⟩

theorem a15287 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0382.g15287 ⟨a15286, trivial, trivial, a15284, trivial⟩

theorem a15288 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0382.g15288 ⟨trivial, a15287, trivial⟩

theorem a15289 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0382.g15289 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15290 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0382.g15290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15291 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0382.g15291 ⟨trivial, trivial, trivial, trivial, a15290, trivial⟩

theorem a15292 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0382.g15292 ⟨trivial, a15291, trivial⟩

theorem a15293 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0382.g15293 ⟨trivial, a15292, trivial, trivial, trivial, trivial, a15289, trivial⟩

theorem a15294 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0382.g15294 ⟨a15293, a15288, trivial, trivial, trivial, trivial, a15282, trivial⟩

theorem a15295 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0382.g15295 ⟨a15294, a15278, trivial, trivial, trivial⟩

theorem a15296 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0382.g15296 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15297 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0382.g15297 ⟨trivial, a15296, trivial⟩

theorem a15298 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0382.g15298 ⟨a15297, a15295, trivial⟩

theorem a15299 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0382.g15299 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15300 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0382.g15300 ⟨trivial, trivial, trivial, trivial⟩

theorem a15301 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0382.g15301 ⟨trivial, trivial, trivial, trivial⟩

theorem a15302 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0382.g15302 ⟨trivial, a15301, trivial⟩

theorem a15303 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0382.g15303 ⟨trivial, a15302, trivial⟩

theorem a15304 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0382.g15304 ⟨trivial, trivial, trivial, trivial⟩

theorem a15305 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0382.g15305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a15304, trivial⟩

theorem a15306 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0382.g15306 ⟨a15305, trivial, a15303, trivial⟩

theorem a15307 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0382.g15307 ⟨trivial, a15306, trivial⟩

theorem a15308 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0382.g15308 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15309 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 4, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0382.g15309 ⟨trivial, trivial, trivial, trivial⟩

theorem a15310 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0382.g15310 ⟨trivial, trivial, trivial, a15309, trivial⟩

theorem a15311 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0382.g15311 ⟨trivial, a15310, trivial⟩

theorem a15312 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 382 Block0382.g15312 ⟨trivial, a15311, trivial, trivial, trivial, trivial, trivial, trivial, a15308, trivial⟩

theorem a15313 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block0382.g15313 ⟨a15312, a15307, a15300, a15299, trivial, trivial⟩

theorem a15314 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0382.g15314 ⟨trivial, trivial, trivial, trivial⟩

theorem a15315 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0382.g15315 ⟨trivial, trivial, trivial⟩

theorem a15316 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0382.g15316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15317 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0382.g15317 ⟨a15316, a15315, trivial⟩

theorem a15318 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0382.g15318 ⟨trivial, trivial, trivial, trivial⟩

theorem a15319 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0382.g15319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a15318, trivial⟩

theorem a15320 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0383.g15320 ⟨a15319, trivial, trivial, a15317, trivial⟩

theorem a15321 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0383.g15321 ⟨trivial, a15320, trivial⟩

theorem a15322 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0383.g15322 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15323 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0383.g15323 ⟨trivial, trivial, trivial, trivial⟩

theorem a15324 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0383.g15324 ⟨trivial, trivial, trivial, trivial, a15323, trivial⟩

theorem a15325 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0383.g15325 ⟨trivial, a15324, trivial⟩

theorem a15326 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block0383.g15326 ⟨trivial, a15325, trivial, trivial, trivial, trivial, trivial, a15322, trivial⟩

theorem a15327 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 3 Block0383.g15327 ⟨a15326, a15321, a15314, trivial, trivial, trivial⟩

theorem a15328 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0383.g15328 ⟨trivial, a15327, trivial⟩

theorem a15329 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0383.g15329 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15330 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0383.g15330 ⟨trivial, a15329, trivial⟩

theorem a15331 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0383.g15331 ⟨trivial, a15330, trivial, trivial, trivial, trivial, trivial⟩

theorem a15332 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0383.g15332 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15333 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0383.g15333 ⟨trivial, a15332, trivial⟩

theorem a15334 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0383.g15334 ⟨trivial, a15333, trivial, trivial, trivial, trivial, trivial⟩

theorem a15335 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0383.g15335 ⟨trivial, a15334, trivial⟩

theorem a15336 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0383.g15336 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15337 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0383.g15337 ⟨a15336, a15335, trivial, trivial, trivial, a15331, trivial⟩

theorem a15338 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0383.g15338 ⟨a15337, a15328, trivial, trivial, trivial, a15313, trivial⟩

theorem a15339 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0383.g15339 ⟨a15338, a15298, trivial, trivial, a15261, trivial⟩

theorem a15340 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0383.g15340 ⟨a15339, a15198, trivial⟩

theorem a15341 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0383.g15341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15342 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0383.g15342 ⟨a15341, trivial, trivial⟩

theorem a15343 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0383.g15343 ⟨trivial, trivial, trivial, trivial⟩

theorem a15344 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0383.g15344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15345 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0383.g15345 ⟨a15344, trivial, trivial, trivial, a15343, trivial⟩

theorem a15346 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0383.g15346 ⟨a15345, a15342, trivial⟩

theorem a15347 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0383.g15347 ⟨trivial, a15346, trivial⟩

theorem a15348 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0383.g15348 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15349 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0383.g15349 ⟨a15348, trivial, trivial⟩

theorem a15350 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0383.g15350 ⟨trivial, trivial, trivial, trivial⟩

theorem a15351 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0383.g15351 ⟨trivial, a15350, trivial⟩

theorem a15352 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0383.g15352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15353 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0383.g15353 ⟨a15352, a15351, trivial, trivial, a15349, trivial⟩

theorem a15354 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0383.g15354 ⟨a15353, a15347, trivial, trivial⟩

theorem a15355 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0383.g15355 ⟨trivial, trivial, trivial⟩

theorem a15356 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0383.g15356 ⟨trivial, a15355, trivial⟩

theorem a15357 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0383.g15357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15358 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0383.g15358 ⟨a15357, a15356, trivial, trivial, trivial⟩

theorem a15359 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0383.g15359 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
