module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0380
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0381
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0382
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0383
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0094

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a15200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0380.g15200 ⟨trivial, trivial, trivial⟩

theorem a15201 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0380.g15201 ⟨trivial, trivial, trivial⟩

theorem a15202 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0380.g15202 ⟨trivial, trivial, a15201, trivial, trivial, trivial, trivial, trivial⟩

theorem a15203 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0380.g15203 ⟨a15202, trivial, trivial, a15200, trivial⟩

theorem a15204 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0380.g15204 ⟨a15203, a15199, trivial⟩

theorem a15205 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0380.g15205 ⟨trivial, trivial, trivial, trivial⟩

theorem a15206 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0380.g15206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15207 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0380.g15207 ⟨a15206, trivial, trivial, trivial, a15205, trivial⟩

theorem a15208 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0380.g15208 ⟨a15207, a15204, trivial⟩

theorem a15209 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0380.g15209 ⟨trivial, trivial, trivial⟩

theorem a15210 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0380.g15210 ⟨trivial, a15209, trivial⟩

theorem a15211 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0380.g15211 ⟨a15210, a15208, trivial⟩

theorem a15212 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0380.g15212 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15213 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0380.g15213 ⟨a15212, trivial, trivial, trivial⟩

theorem a15214 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0380.g15214 ⟨trivial, trivial, a15213, trivial⟩

theorem a15215 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0380.g15215 ⟨trivial, a15214, trivial⟩

theorem a15216 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0380.g15216 ⟨trivial, a15215, trivial⟩

theorem a15217 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0380.g15217 ⟨trivial, a15216, trivial⟩

theorem a15218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0380.g15218 ⟨trivial, trivial, trivial, trivial⟩

theorem a15219 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0380.g15219 ⟨trivial, a15218, trivial⟩

theorem a15220 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0380.g15220 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15221 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0380.g15221 ⟨a15220, a15219, trivial⟩

theorem a15222 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0380.g15222 ⟨trivial, trivial, trivial⟩

theorem a15223 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0380.g15223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15224 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0380.g15224 ⟨a15223, a15222, a15221, trivial⟩

theorem a15225 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0380.g15225 ⟨trivial, a15224, trivial⟩

theorem a15226 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0380.g15226 ⟨trivial, trivial, trivial, trivial⟩

theorem a15227 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0380.g15227 ⟨trivial, trivial, trivial, a15226, trivial⟩

theorem a15228 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0380.g15228 ⟨trivial, a15227, trivial⟩

theorem a15229 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0380.g15229 ⟨trivial, a15228, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15230 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0380.g15230 ⟨a15229, a15225, trivial, trivial, trivial, a15217, trivial⟩

theorem a15231 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0380.g15231 ⟨a15230, a15211, trivial, trivial⟩

theorem a15232 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0380.g15232 ⟨trivial, trivial, trivial, trivial⟩

theorem a15233 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0380.g15233 ⟨a15232, trivial⟩

theorem a15234 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0380.g15234 ⟨trivial, a15233, trivial⟩

theorem a15235 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0380.g15235 ⟨trivial, a15234, trivial⟩

theorem a15236 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0380.g15236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15237 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0380.g15237 ⟨a15236, a15235, trivial, trivial, trivial⟩

theorem a15238 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0380.g15238 ⟨a15237, trivial, trivial⟩

theorem a15239 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0380.g15239 ⟨trivial, trivial, trivial⟩

theorem a15240 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0381.g15240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15241 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0381.g15241 ⟨a15240, trivial, trivial, a15239, trivial⟩

theorem a15242 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0381.g15242 ⟨a15241, a15238, trivial⟩

theorem a15243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0381.g15243 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0381.g15244 ⟨a15243, a15242, trivial⟩

theorem a15245 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15245 ⟨trivial, a15244, trivial⟩

theorem a15246 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0381.g15246 ⟨trivial, trivial, trivial, trivial⟩

theorem a15247 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0381.g15247 ⟨trivial, trivial, trivial⟩

theorem a15248 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15248 ⟨trivial, a15247, trivial⟩

theorem a15249 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0381.g15249 ⟨trivial, a15248, trivial, trivial⟩

theorem a15250 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0381.g15250 ⟨trivial, trivial, trivial⟩

theorem a15251 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15251 ⟨trivial, a15250, trivial⟩

theorem a15252 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0381.g15252 ⟨trivial, trivial, a15251, trivial⟩

theorem a15253 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15253 ⟨trivial, a15252, trivial⟩

theorem a15254 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0381.g15254 ⟨trivial, trivial, trivial, trivial⟩

theorem a15255 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 479 Block0381.g15255 ⟨trivial, trivial, trivial, a15254, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15256 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0381.g15256 ⟨a15255, a15253, a15249, trivial, trivial, a15246, trivial⟩

theorem a15257 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0381.g15257 ⟨a15256, a15245, trivial, trivial⟩

theorem a15258 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15258 ⟨trivial, a15257, trivial⟩

theorem a15259 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0381.g15259 ⟨trivial, trivial, trivial⟩

theorem a15260 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15260 ⟨trivial, a15259, trivial⟩

theorem a15261 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0381.g15261 ⟨trivial, a15260, trivial, trivial, trivial⟩

theorem a15262 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0381.g15262 ⟨trivial, trivial, trivial⟩

theorem a15263 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15263 ⟨trivial, a15262, trivial⟩

theorem a15264 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15264 ⟨trivial, a15263, trivial⟩

theorem a15265 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15265 ⟨trivial, a15264, trivial⟩

theorem a15266 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0381.g15266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15267 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0381.g15267 ⟨a15266, a15265, a15261, trivial, trivial⟩

theorem a15268 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0381.g15268 ⟨trivial, trivial, trivial⟩

theorem a15269 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0381.g15269 ⟨trivial, trivial, a15268, trivial⟩

theorem a15270 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15270 ⟨trivial, a15269, trivial⟩

theorem a15271 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0381.g15271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15272 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0381.g15272 ⟨a15271, a15270, trivial, trivial, trivial⟩

theorem a15273 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15273 ⟨trivial, a15272, trivial⟩

theorem a15274 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0381.g15274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15275 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0381.g15275 ⟨a15274, a15273, trivial, trivial, trivial, trivial, a15267, trivial⟩

theorem a15276 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0381.g15276 ⟨a15275, a15258, trivial, a15231, trivial⟩

theorem a15277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0381.g15277 ⟨trivial, trivial, trivial⟩

theorem a15278 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0381.g15278 ⟨trivial, a15277, trivial⟩

theorem a15279 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0381.g15279 ⟨trivial, a15278, trivial, trivial⟩

theorem a15280 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0382.g15280 ⟨trivial, trivial, trivial, a15279, trivial⟩

theorem a15281 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15281 ⟨trivial, a15280, trivial⟩

theorem a15282 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0382.g15282 ⟨a15281, a15276, trivial⟩

theorem a15283 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0382.g15283 ⟨trivial, trivial, trivial⟩

theorem a15284 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0382.g15284 ⟨trivial, a15283, trivial, trivial, trivial⟩

theorem a15285 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0382.g15285 ⟨trivial, trivial, a15284, trivial⟩

theorem a15286 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15286 ⟨trivial, a15285, trivial⟩

theorem a15287 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15287 ⟨trivial, a15286, trivial⟩

theorem a15288 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15288 ⟨trivial, a15287, trivial⟩

theorem a15289 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15289 ⟨trivial, a15288, trivial⟩

theorem a15290 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0382.g15290 ⟨trivial, trivial, trivial, trivial⟩

theorem a15291 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15291 ⟨trivial, a15290, trivial⟩

theorem a15292 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0382.g15292 ⟨trivial, a15291, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15293 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0382.g15293 ⟨a15292, a15289, trivial, trivial⟩

theorem a15294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0382.g15294 ⟨trivial, trivial, trivial⟩

theorem a15295 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15295 ⟨trivial, a15294, trivial⟩

theorem a15296 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15296 ⟨trivial, a15295, trivial⟩

theorem a15297 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0382.g15297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15298 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0382.g15298 ⟨a15297, a15296, trivial, trivial⟩

theorem a15299 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15299 ⟨trivial, a15298, trivial⟩

theorem a15300 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0382.g15300 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15301 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0382.g15301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a15300, trivial⟩

theorem a15302 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0382.g15302 ⟨a15301, a15299, trivial, trivial, a15293, trivial⟩

theorem a15303 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0382.g15303 ⟨trivial, trivial, trivial, trivial⟩

theorem a15304 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0382.g15304 ⟨trivial, trivial, trivial, trivial⟩

theorem a15305 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0382.g15305 ⟨trivial, trivial, trivial⟩

theorem a15306 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15306 ⟨trivial, a15305, trivial⟩

theorem a15307 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0382.g15307 ⟨trivial, a15306, a15304, a15303, trivial⟩

theorem a15308 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0382.g15308 ⟨trivial, trivial, trivial⟩

theorem a15309 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0382.g15309 ⟨trivial, a15308, trivial⟩

theorem a15310 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0382.g15310 ⟨trivial, a15309, trivial, trivial⟩

theorem a15311 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0382.g15311 ⟨trivial, trivial, trivial, a15310, trivial⟩

theorem a15312 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0382.g15312 ⟨trivial, trivial, a15311, trivial⟩

theorem a15313 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0382.g15313 ⟨trivial, trivial, trivial⟩

theorem a15314 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0382.g15314 ⟨trivial, trivial, a15313, trivial⟩

theorem a15315 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0382.g15315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15316 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0382.g15316 ⟨trivial, trivial, a15315, trivial⟩

theorem a15317 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0382.g15317 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15318 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0382.g15318 ⟨a15317, a15316, trivial⟩

theorem a15319 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0382.g15319 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15320 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0383.g15320 ⟨a15319, a15318, trivial⟩

theorem a15321 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0383.g15321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0383.g15322 ⟨a15321, a15320, trivial⟩

theorem a15323 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15323 ⟨trivial, a15322, trivial⟩

theorem a15324 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0383.g15324 ⟨trivial, trivial, trivial, trivial⟩

theorem a15325 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15325 ⟨trivial, a15324, trivial⟩

theorem a15326 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0383.g15326 ⟨trivial, a15325, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15327 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0383.g15327 ⟨a15326, a15323, a15314, trivial, trivial⟩

theorem a15328 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0383.g15328 ⟨trivial, trivial, trivial⟩

theorem a15329 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15329 ⟨trivial, a15328, trivial⟩

theorem a15330 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15330 ⟨trivial, a15329, trivial⟩

theorem a15331 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0383.g15331 ⟨trivial, a15330, trivial, trivial⟩

theorem a15332 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0383.g15332 ⟨trivial, trivial, trivial⟩

theorem a15333 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15333 ⟨trivial, a15332, trivial⟩

theorem a15334 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15334 ⟨trivial, a15333, trivial⟩

theorem a15335 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15335 ⟨trivial, a15334, trivial⟩

theorem a15336 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0383.g15336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15337 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0383.g15337 ⟨a15336, a15335, a15331, trivial, trivial⟩

theorem a15338 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15338 ⟨trivial, a15337, trivial⟩

theorem a15339 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0383.g15339 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15340 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0383.g15340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a15339, trivial⟩

theorem a15341 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0383.g15341 ⟨a15340, a15338, trivial, trivial, a15327, trivial⟩

theorem a15342 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0383.g15342 ⟨trivial, trivial, trivial⟩

theorem a15343 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0383.g15343 ⟨a15342, a15341, trivial⟩

theorem a15344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0383.g15344 ⟨trivial, trivial, trivial, trivial⟩

theorem a15345 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15345 ⟨trivial, a15344, trivial⟩

theorem a15346 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15346 ⟨trivial, a15345, trivial⟩

theorem a15347 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15347 ⟨trivial, a15346, trivial⟩

theorem a15348 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15348 ⟨trivial, a15347, trivial⟩

theorem a15349 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0383.g15349 ⟨trivial, a15348, trivial, trivial, trivial⟩

theorem a15350 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0383.g15350 ⟨trivial, trivial, trivial⟩

theorem a15351 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0383.g15351 ⟨trivial, a15350, trivial, trivial, trivial, a15349, trivial⟩

theorem a15352 : GoodAt (mkPar 12 5) tab12 [5, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0383.g15352 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15353 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0383.g15353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15354 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0383.g15354 ⟨trivial, trivial, a15353, trivial⟩

theorem a15355 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0383.g15355 ⟨trivial, trivial, trivial⟩

theorem a15356 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0383.g15356 ⟨trivial, trivial, a15355, trivial⟩

theorem a15357 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0383.g15357 ⟨trivial, a15356, trivial⟩

theorem a15358 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0383.g15358 ⟨trivial, a15357, trivial, trivial, trivial, trivial⟩

theorem a15359 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0383.g15359 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
