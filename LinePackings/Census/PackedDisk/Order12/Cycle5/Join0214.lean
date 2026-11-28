module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0856
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0857
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0858
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0859
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0213

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a34240 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0856.g34240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0856.g34241 ⟨a34240, a34239, trivial, trivial⟩

theorem a34242 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0856.g34242 ⟨trivial, a34241, trivial⟩

theorem a34243 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0856.g34243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34244 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0856.g34244 ⟨a34243, a34242, a34236, trivial⟩

theorem a34245 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0856.g34245 ⟨trivial, a34244, trivial⟩

theorem a34246 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0856.g34246 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34247 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0856.g34247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34248 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0856.g34248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34249 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0856.g34249 ⟨trivial, a34248, trivial⟩

theorem a34250 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0856.g34250 ⟨trivial, a34249, trivial, a34247, trivial⟩

theorem a34251 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0856.g34251 ⟨trivial, a34250, trivial⟩

theorem a34252 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0856.g34252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34253 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0856.g34253 ⟨a34252, a34251, trivial, trivial, trivial, trivial, trivial, a34246, trivial⟩

theorem a34254 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0856.g34254 ⟨a34253, a34245, a34223, trivial, trivial, a34217, trivial⟩

theorem a34255 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0856.g34255 ⟨a34254, a34209, a34154, trivial⟩

theorem a34256 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0856.g34256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0856.g34257 ⟨a34256, trivial, trivial, trivial⟩

theorem a34258 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0856.g34258 ⟨trivial, a34257, trivial⟩

theorem a34259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0856.g34259 ⟨a34258, trivial⟩

theorem a34260 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0856.g34260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34261 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0856.g34261 ⟨a34260, trivial, trivial, trivial⟩

theorem a34262 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0856.g34262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34263 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0856.g34263 ⟨a34262, trivial, trivial, trivial⟩

theorem a34264 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0856.g34264 ⟨trivial, a34263, trivial⟩

theorem a34265 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0856.g34265 ⟨trivial, a34264, a34261, trivial⟩

theorem a34266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0856.g34266 ⟨a34265, a34259, trivial⟩

theorem a34267 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0856.g34267 ⟨trivial, trivial, trivial⟩

theorem a34268 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0856.g34268 ⟨trivial, a34267, trivial⟩

theorem a34269 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0856.g34269 ⟨trivial, a34268, trivial, trivial⟩

theorem a34270 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0856.g34270 ⟨trivial, trivial, a34269, trivial⟩

theorem a34271 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0856.g34271 ⟨trivial, trivial, trivial⟩

theorem a34272 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0856.g34272 ⟨trivial, a34271, trivial⟩

theorem a34273 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0856.g34273 ⟨trivial, a34272, trivial, trivial⟩

theorem a34274 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0856.g34274 ⟨trivial, a34273, trivial⟩

theorem a34275 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0856.g34275 ⟨trivial, a34274, a34270, trivial⟩

theorem a34276 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0856.g34276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34277 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0856.g34277 ⟨a34276, trivial, trivial⟩

theorem a34278 : GoodAt (mkPar 12 5) tab12 [2, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0856.g34278 ⟨trivial, trivial, trivial, trivial⟩

theorem a34279 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0856.g34279 ⟨a34278, trivial, a34277, trivial⟩

theorem a34280 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0857.g34280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34281 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0857.g34281 ⟨trivial, trivial, a34280, trivial⟩

theorem a34282 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0857.g34282 ⟨trivial, trivial, trivial, trivial⟩

theorem a34283 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0857.g34283 ⟨trivial, trivial, trivial, a34282, trivial⟩

theorem a34284 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0857.g34284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34285 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0857.g34285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34286 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0857.g34286 ⟨trivial, trivial, a34285, trivial⟩

theorem a34287 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0857.g34287 ⟨trivial, a34286, trivial⟩

theorem a34288 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0857.g34288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34289 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0857.g34289 ⟨a34288, a34287, trivial, a34284, trivial, trivial, trivial, a34283, trivial⟩

theorem a34290 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0857.g34290 ⟨a34289, a34281, trivial, trivial⟩

theorem a34291 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0857.g34291 ⟨trivial, a34290, trivial⟩

theorem a34292 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0857.g34292 ⟨trivial, trivial, trivial, trivial⟩

theorem a34293 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0857.g34293 ⟨trivial, trivial, trivial, trivial⟩

theorem a34294 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0857.g34294 ⟨trivial, trivial, trivial, trivial⟩

theorem a34295 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0857.g34295 ⟨trivial, a34294, trivial⟩

theorem a34296 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0857.g34296 ⟨trivial, a34295, trivial, trivial, trivial⟩

theorem a34297 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0857.g34297 ⟨trivial, a34296, trivial⟩

theorem a34298 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 86 Block0857.g34298 ⟨trivial, a34297, trivial, a34293, trivial, trivial, a34292, trivial⟩

theorem a34299 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 1 Block0857.g34299 ⟨a34298, a34291, a34279, a34275, trivial, trivial⟩

theorem a34300 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0857.g34300 ⟨a34299, a34266, trivial, trivial⟩

theorem a34301 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0857.g34301 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34302 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0857.g34302 ⟨a34301, trivial, trivial, trivial⟩

theorem a34303 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0857.g34303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34304 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0857.g34304 ⟨trivial, trivial, trivial, trivial, a34303, trivial⟩

theorem a34305 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0857.g34305 ⟨a34304, trivial, a34302, trivial⟩

theorem a34306 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0857.g34306 ⟨trivial, a34305, trivial⟩

theorem a34307 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0857.g34307 ⟨trivial, trivial, trivial, trivial⟩

theorem a34308 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0857.g34308 ⟨a34307, a34306, trivial⟩

theorem a34309 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0857.g34309 ⟨trivial, trivial, trivial⟩

theorem a34310 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0857.g34310 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34311 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0857.g34311 ⟨a34310, trivial, a34309, trivial⟩

theorem a34312 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0857.g34312 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34313 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0857.g34313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a34312, trivial⟩

theorem a34314 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0857.g34314 ⟨a34313, trivial, trivial, a34311, trivial⟩

theorem a34315 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0857.g34315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34316 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0857.g34316 ⟨a34315, trivial, trivial, trivial, trivial⟩

theorem a34317 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0857.g34317 ⟨trivial, a34316, trivial⟩

theorem a34318 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0857.g34318 ⟨trivial, a34317, trivial⟩

theorem a34319 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0857.g34319 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34320 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0858.g34320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34321 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0858.g34321 ⟨a34320, trivial, a34319, trivial⟩

theorem a34322 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0858.g34322 ⟨trivial, a34321, trivial⟩

theorem a34323 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0858.g34323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34324 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0858.g34324 ⟨trivial, trivial, trivial, trivial, a34323, trivial⟩

theorem a34325 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0858.g34325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34326 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0858.g34326 ⟨trivial, a34325, trivial⟩

theorem a34327 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0858.g34327 ⟨trivial, a34326, trivial, trivial, trivial, trivial, a34324, trivial⟩

theorem a34328 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0858.g34328 ⟨a34327, a34322, a34318, trivial, trivial, trivial, a34314, trivial⟩

theorem a34329 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0858.g34329 ⟨a34328, a34308, trivial, trivial⟩

theorem a34330 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0858.g34330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34331 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0858.g34331 ⟨a34330, trivial, trivial, trivial⟩

theorem a34332 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0858.g34332 ⟨trivial, a34331, trivial⟩

theorem a34333 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0858.g34333 ⟨a34332, a34329, trivial⟩

theorem a34334 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0858.g34334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34335 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0858.g34335 ⟨a34334, trivial, trivial, trivial⟩

theorem a34336 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0858.g34336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34337 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0858.g34337 ⟨a34336, trivial, trivial, trivial⟩

theorem a34338 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0858.g34338 ⟨trivial, a34337, trivial⟩

theorem a34339 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0858.g34339 ⟨trivial, a34338, a34335, trivial⟩

theorem a34340 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0858.g34340 ⟨a34339, a34333, trivial⟩

theorem a34341 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0858.g34341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34342 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0858.g34342 ⟨trivial, a34341, trivial⟩

theorem a34343 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0858.g34343 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0858.g34344 ⟨trivial, a34343, trivial⟩

theorem a34345 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0858.g34345 ⟨trivial, trivial, a34344, trivial⟩

theorem a34346 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0858.g34346 ⟨trivial, trivial, trivial, a34345, trivial⟩

theorem a34347 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0858.g34347 ⟨trivial, trivial, trivial⟩

theorem a34348 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0858.g34348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34349 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0858.g34349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34350 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0858.g34350 ⟨trivial, a34349, trivial⟩

theorem a34351 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0858.g34351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34352 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0858.g34352 ⟨a34351, a34350, a34348, a34347, trivial, trivial, trivial, a34346, trivial⟩

theorem a34353 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block0858.g34353 ⟨a34352, trivial, a34342, trivial, trivial⟩

theorem a34354 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0858.g34354 ⟨trivial, trivial, trivial, trivial⟩

theorem a34355 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0858.g34355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34356 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0858.g34356 ⟨a34355, trivial, trivial, trivial⟩

theorem a34357 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0858.g34357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34358 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0858.g34358 ⟨a34357, trivial, a34356, trivial⟩

theorem a34359 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0858.g34359 ⟨trivial, a34358, trivial⟩

theorem a34360 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0859.g34360 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34361 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0859.g34361 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34362 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34362 ⟨trivial, a34361, trivial⟩

theorem a34363 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0859.g34363 ⟨trivial, a34362, trivial, trivial, trivial, trivial, trivial, a34360, trivial⟩

theorem a34364 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0859.g34364 ⟨a34363, a34359, a34354, trivial, trivial⟩

theorem a34365 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34365 ⟨trivial, a34364, trivial⟩

theorem a34366 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0859.g34366 ⟨trivial, trivial, trivial, trivial⟩

theorem a34367 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0859.g34367 ⟨a34366, a34365, trivial⟩

theorem a34368 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0859.g34368 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34369 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0859.g34369 ⟨trivial, trivial, a34368, trivial⟩

theorem a34370 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0859.g34370 ⟨trivial, trivial, trivial, trivial⟩

theorem a34371 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0859.g34371 ⟨trivial, trivial, trivial, a34370, trivial⟩

theorem a34372 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0859.g34372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34373 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0859.g34373 ⟨trivial, trivial, a34372, trivial⟩

theorem a34374 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34374 ⟨trivial, a34373, trivial⟩

theorem a34375 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0859.g34375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34376 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0859.g34376 ⟨a34375, a34374, trivial, trivial, trivial, trivial, trivial, a34371, trivial⟩

theorem a34377 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0859.g34377 ⟨a34376, a34369, trivial, trivial⟩

theorem a34378 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34378 ⟨trivial, a34377, trivial⟩

theorem a34379 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0859.g34379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34380 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34380 ⟨trivial, a34379, trivial⟩

theorem a34381 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0859.g34381 ⟨trivial, a34380, trivial, trivial, trivial, trivial⟩

theorem a34382 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0859.g34382 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34383 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34383 ⟨trivial, a34382, trivial⟩

theorem a34384 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34384 ⟨trivial, a34383, trivial⟩

theorem a34385 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0859.g34385 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34386 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34386 ⟨trivial, a34385, trivial⟩

theorem a34387 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 318 Block0859.g34387 ⟨trivial, a34386, a34384, trivial, trivial, trivial, trivial, trivial, a34381, trivial⟩

theorem a34388 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0859.g34388 ⟨a34387, a34378, a34367, trivial, trivial, trivial, a34353, trivial⟩

theorem a34389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0859.g34389 ⟨a34388, a34340, trivial, trivial⟩

theorem a34390 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0859.g34390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34391 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0859.g34391 ⟨a34390, trivial, trivial, trivial⟩

theorem a34392 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34392 ⟨trivial, a34391, trivial⟩

theorem a34393 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34393 ⟨trivial, a34392, trivial⟩

theorem a34394 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0859.g34394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34395 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0859.g34395 ⟨a34394, a34393, trivial, trivial⟩

theorem a34396 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0859.g34396 ⟨trivial, a34395, trivial⟩

theorem a34397 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0859.g34397 ⟨a34396, a34389, trivial⟩

theorem a34398 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0859.g34398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34399 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0859.g34399 ⟨a34398, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
