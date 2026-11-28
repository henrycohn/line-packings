module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0556
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0557
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0558
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0559
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0138

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a22240 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0556.g22240 ⟨a22239, trivial⟩

theorem a22241 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0556.g22241 ⟨trivial, a22240, trivial, trivial, trivial, a22235, trivial⟩

theorem a22242 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0556.g22242 ⟨a22241, a22234, trivial, trivial, trivial, a22217, trivial⟩

theorem a22243 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0556.g22243 ⟨a22242, a22212, trivial, trivial, a22172, trivial⟩

theorem a22244 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0556.g22244 ⟨a22243, trivial, trivial, a22145, trivial⟩

theorem a22245 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0556.g22245 ⟨a22244, a22103, trivial⟩

theorem a22246 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0556.g22246 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22247 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22247 ⟨trivial, a22246, trivial⟩

theorem a22248 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0556.g22248 ⟨trivial, a22247, trivial, trivial, trivial, trivial, trivial⟩

theorem a22249 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0556.g22249 ⟨a22248, trivial, trivial⟩

theorem a22250 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22250 ⟨trivial, a22249, trivial⟩

theorem a22251 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0556.g22251 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22252 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0556.g22252 ⟨a22251, a22250, trivial⟩

theorem a22253 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0556.g22253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0556.g22254 ⟨a22253, trivial, a22252, trivial⟩

theorem a22255 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0556.g22255 ⟨trivial, trivial, trivial⟩

theorem a22256 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0556.g22256 ⟨trivial, a22255, trivial, trivial, trivial⟩

theorem a22257 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22257 ⟨trivial, a22256, trivial⟩

theorem a22258 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0556.g22258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0556.g22259 ⟨a22258, trivial, trivial, trivial, trivial⟩

theorem a22260 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22260 ⟨trivial, a22259, trivial⟩

theorem a22261 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0556.g22261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22262 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0556.g22262 ⟨a22261, a22260, trivial, trivial⟩

theorem a22263 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22263 ⟨trivial, a22262, trivial⟩

theorem a22264 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22264 ⟨trivial, a22263, trivial⟩

theorem a22265 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0556.g22265 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22266 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0556.g22266 ⟨a22265, a22264, trivial⟩

theorem a22267 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22267 ⟨trivial, a22266, trivial⟩

theorem a22268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0556.g22268 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22269 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22269 ⟨trivial, a22268, trivial⟩

theorem a22270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0556.g22270 ⟨trivial, a22269, trivial, trivial⟩

theorem a22271 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22271 ⟨trivial, a22270, trivial⟩

theorem a22272 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0556.g22272 ⟨trivial, trivial, a22271, trivial⟩

theorem a22273 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0556.g22273 ⟨trivial, trivial, trivial, a22272, trivial⟩

theorem a22274 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0556.g22274 ⟨trivial, trivial, trivial⟩

theorem a22275 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0556.g22275 ⟨trivial, trivial, trivial⟩

theorem a22276 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0556.g22276 ⟨trivial, a22275, trivial, trivial, trivial⟩

theorem a22277 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22277 ⟨trivial, a22276, trivial⟩

theorem a22278 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0556.g22278 ⟨trivial, a22277, trivial⟩

theorem a22279 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0556.g22279 ⟨trivial, trivial, a22278, trivial⟩

theorem a22280 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22280 ⟨trivial, a22279, trivial⟩

theorem a22281 : GoodAt (mkPar 12 5) tab12 [9, 5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0557.g22281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22282 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 238 Block0557.g22282 ⟨a22281, a22280, trivial, trivial, trivial, a22274, trivial, trivial, trivial, a22273, trivial⟩

theorem a22283 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0557.g22283 ⟨a22282, a22267, a22257, trivial, trivial, a22254, trivial⟩

theorem a22284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0557.g22284 ⟨a22283, trivial, trivial⟩

theorem a22285 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0557.g22285 ⟨trivial, trivial, trivial⟩

theorem a22286 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0557.g22286 ⟨trivial, trivial, a22285, trivial⟩

theorem a22287 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0557.g22287 ⟨trivial, trivial, trivial, trivial⟩

theorem a22288 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22288 ⟨trivial, a22287, trivial⟩

theorem a22289 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22289 ⟨trivial, a22288, trivial⟩

theorem a22290 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0557.g22290 ⟨trivial, trivial, trivial, trivial⟩

theorem a22291 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22291 ⟨trivial, a22290, trivial⟩

theorem a22292 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0557.g22292 ⟨trivial, a22291, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22293 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0557.g22293 ⟨a22292, a22289, trivial, trivial, trivial, a22286, trivial⟩

theorem a22294 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0557.g22294 ⟨a22293, trivial, trivial⟩

theorem a22295 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22295 ⟨trivial, a22294, trivial⟩

theorem a22296 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0557.g22296 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22297 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0557.g22297 ⟨a22296, a22295, trivial, trivial⟩

theorem a22298 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0557.g22298 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22299 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22299 ⟨trivial, a22298, trivial⟩

theorem a22300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0557.g22300 ⟨trivial, a22299, trivial, trivial, trivial, trivial, trivial⟩

theorem a22301 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0557.g22301 ⟨a22300, trivial, trivial⟩

theorem a22302 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22302 ⟨trivial, a22301, trivial⟩

theorem a22303 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0557.g22303 ⟨trivial, trivial, trivial, trivial⟩

theorem a22304 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22304 ⟨trivial, a22303, trivial⟩

theorem a22305 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0557.g22305 ⟨trivial, trivial, trivial, trivial, a22304, trivial⟩

theorem a22306 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0557.g22306 ⟨a22305, a22302, trivial⟩

theorem a22307 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0557.g22307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22308 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0557.g22308 ⟨a22307, trivial, a22306, trivial⟩

theorem a22309 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0557.g22309 ⟨trivial, trivial, trivial⟩

theorem a22310 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22310 ⟨trivial, a22309, trivial⟩

theorem a22311 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0557.g22311 ⟨trivial, a22310, trivial, trivial, trivial⟩

theorem a22312 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22312 ⟨trivial, a22311, trivial⟩

theorem a22313 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0557.g22313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22314 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0557.g22314 ⟨a22313, trivial, trivial, trivial, trivial⟩

theorem a22315 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22315 ⟨trivial, a22314, trivial⟩

theorem a22316 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0557.g22316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22317 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0557.g22317 ⟨a22316, a22315, trivial, trivial⟩

theorem a22318 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0557.g22318 ⟨trivial, a22317, trivial⟩

theorem a22319 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0557.g22319 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22320 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22320 ⟨trivial, a22319, trivial⟩

theorem a22321 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0558.g22321 ⟨trivial, trivial, trivial, trivial⟩

theorem a22322 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22322 ⟨trivial, a22321, trivial⟩

theorem a22323 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0558.g22323 ⟨trivial, a22322, trivial, trivial, a22320, trivial⟩

theorem a22324 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0558.g22324 ⟨a22323, a22318, trivial⟩

theorem a22325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0558.g22325 ⟨trivial, trivial, trivial, trivial⟩

theorem a22326 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0558.g22326 ⟨trivial, trivial, trivial, trivial⟩

theorem a22327 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22327 ⟨trivial, a22326, trivial⟩

theorem a22328 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0558.g22328 ⟨trivial, a22327, trivial, trivial, a22325, trivial⟩

theorem a22329 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0558.g22329 ⟨a22328, a22324, trivial⟩

theorem a22330 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22330 ⟨trivial, a22329, trivial⟩

theorem a22331 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0558.g22331 ⟨trivial, trivial, trivial, trivial⟩

theorem a22332 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22332 ⟨trivial, a22331, trivial⟩

theorem a22333 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0558.g22333 ⟨trivial, trivial, trivial⟩

theorem a22334 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22334 ⟨trivial, a22333, trivial⟩

theorem a22335 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0558.g22335 ⟨trivial, a22334, a22332, trivial⟩

theorem a22336 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0558.g22336 ⟨trivial, trivial, trivial, a22335, trivial⟩

theorem a22337 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0558.g22337 ⟨trivial, trivial, trivial⟩

theorem a22338 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0558.g22338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22339 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22339 ⟨trivial, a22338, trivial⟩

theorem a22340 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0558.g22340 ⟨trivial, trivial, trivial⟩

theorem a22341 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22341 ⟨trivial, a22340, trivial⟩

theorem a22342 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0558.g22342 ⟨trivial, a22341, a22339, trivial⟩

theorem a22343 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0558.g22343 ⟨trivial, trivial, a22342, trivial⟩

theorem a22344 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22344 ⟨trivial, a22343, trivial⟩

theorem a22345 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0558.g22345 ⟨trivial, trivial, trivial, trivial⟩

theorem a22346 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0558.g22346 ⟨a22345, trivial⟩

theorem a22347 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 255 Block0558.g22347 ⟨a22346, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22348 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 110 Block0558.g22348 ⟨a22347, a22344, trivial, trivial, a22337, trivial, trivial, trivial, a22336, trivial⟩

theorem a22349 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0558.g22349 ⟨a22348, a22330, a22312, trivial, trivial, a22308, trivial⟩

theorem a22350 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0558.g22350 ⟨a22349, trivial, trivial⟩

theorem a22351 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22351 ⟨trivial, a22350, trivial⟩

theorem a22352 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0558.g22352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22353 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0558.g22353 ⟨a22352, trivial, trivial⟩

theorem a22354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22354 ⟨trivial, a22353, trivial⟩

theorem a22355 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22355 ⟨trivial, a22354, trivial⟩

theorem a22356 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22356 ⟨trivial, a22355, trivial⟩

theorem a22357 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22357 ⟨trivial, a22356, trivial⟩

theorem a22358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0558.g22358 ⟨trivial, trivial, trivial, trivial⟩

theorem a22359 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0558.g22359 ⟨trivial, a22358, trivial⟩

theorem a22360 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22360 ⟨trivial, a22359, trivial⟩

theorem a22361 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0559.g22361 ⟨trivial, trivial, a22360, trivial⟩

theorem a22362 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22362 ⟨trivial, a22361, trivial⟩

theorem a22363 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0559.g22363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22364 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0559.g22364 ⟨a22363, a22362, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22365 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0559.g22365 ⟨a22364, a22357, trivial, trivial⟩

theorem a22366 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0559.g22366 ⟨trivial, trivial, trivial, trivial⟩

theorem a22367 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0559.g22367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22368 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0559.g22368 ⟨a22367, trivial, a22366, trivial⟩

theorem a22369 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22369 ⟨trivial, a22368, trivial⟩

theorem a22370 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0559.g22370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22371 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0559.g22371 ⟨a22370, a22369, trivial, trivial, trivial⟩

theorem a22372 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0559.g22372 ⟨a22371, trivial⟩

theorem a22373 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0559.g22373 ⟨trivial, a22372, trivial, trivial⟩

theorem a22374 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22374 ⟨trivial, a22373, trivial⟩

theorem a22375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0559.g22375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22376 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0559.g22376 ⟨a22375, trivial, trivial⟩

theorem a22377 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22377 ⟨trivial, a22376, trivial⟩

theorem a22378 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22378 ⟨trivial, a22377, trivial⟩

theorem a22379 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0559.g22379 ⟨trivial, trivial, trivial, trivial⟩

theorem a22380 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22380 ⟨trivial, a22379, trivial⟩

theorem a22381 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0559.g22381 ⟨trivial, a22380, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22382 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0559.g22382 ⟨a22381, a22378, trivial, trivial⟩

theorem a22383 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22383 ⟨trivial, a22382, trivial⟩

theorem a22384 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0559.g22384 ⟨trivial, a22383, trivial, trivial⟩

theorem a22385 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0559.g22385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22386 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0559.g22386 ⟨a22385, trivial, trivial, trivial⟩

theorem a22387 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22387 ⟨trivial, a22386, trivial⟩

theorem a22388 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0559.g22388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22389 ⟨trivial, a22388, trivial⟩

theorem a22390 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0559.g22390 ⟨trivial, trivial, trivial, trivial, a22389, trivial⟩

theorem a22391 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0559.g22391 ⟨a22390, a22387, trivial⟩

theorem a22392 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0559.g22392 ⟨trivial, trivial, trivial, trivial⟩

theorem a22393 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0559.g22393 ⟨trivial, trivial, trivial, trivial, a22392, trivial⟩

theorem a22394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0559.g22394 ⟨a22393, a22391, trivial⟩

theorem a22395 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22395 ⟨trivial, a22394, trivial⟩

theorem a22396 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0559.g22396 ⟨trivial, trivial, trivial⟩

theorem a22397 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0559.g22397 ⟨trivial, trivial, a22396, trivial⟩

theorem a22398 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0559.g22398 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22399 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0559.g22399 ⟨trivial, a22398, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
