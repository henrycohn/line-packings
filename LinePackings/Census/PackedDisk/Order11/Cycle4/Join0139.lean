module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0556
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0557
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0558
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0559
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0138

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a22240 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0556.g22240 ⟨a22239, a22238, a22221, a22220, trivial⟩

theorem a22241 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0556.g22241 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22242 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0556.g22242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22243 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0556.g22243 ⟨trivial, a22242, trivial⟩

theorem a22244 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0556.g22244 ⟨trivial, a22243, trivial⟩

theorem a22245 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0556.g22245 ⟨trivial, trivial, trivial, trivial⟩

theorem a22246 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0556.g22246 ⟨trivial, trivial, a22245, trivial⟩

theorem a22247 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0556.g22247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22248 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0556.g22248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22249 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0556.g22249 ⟨trivial, trivial, a22248, trivial⟩

theorem a22250 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0556.g22250 ⟨trivial, a22249, trivial⟩

theorem a22251 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0556.g22251 ⟨trivial, a22250, trivial, a22247, trivial⟩

theorem a22252 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0556.g22252 ⟨trivial, a22251, trivial⟩

theorem a22253 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0556.g22253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22254 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0556.g22254 ⟨a22253, trivial⟩

theorem a22255 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0556.g22255 ⟨a22254, trivial, trivial, trivial, trivial, trivial⟩

theorem a22256 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0556.g22256 ⟨a22255, a22252, trivial, trivial, trivial, a22246, trivial⟩

theorem a22257 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0556.g22257 ⟨a22256, a22244, a22241, trivial⟩

theorem a22258 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0556.g22258 ⟨a22257, trivial⟩

theorem a22259 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0556.g22259 ⟨trivial, trivial, trivial, trivial⟩

theorem a22260 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0556.g22260 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22261 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0556.g22261 ⟨trivial, a22260, trivial⟩

theorem a22262 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0556.g22262 ⟨trivial, a22261, trivial, trivial, trivial, trivial⟩

theorem a22263 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0556.g22263 ⟨a22262, a22259, trivial⟩

theorem a22264 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0556.g22264 ⟨trivial, a22263, trivial⟩

theorem a22265 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0556.g22265 ⟨trivial, trivial, trivial, trivial⟩

theorem a22266 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0556.g22266 ⟨trivial, trivial, trivial, trivial⟩

theorem a22267 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0556.g22267 ⟨trivial, a22266, trivial⟩

theorem a22268 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0556.g22268 ⟨trivial, a22267, trivial, trivial⟩

theorem a22269 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0556.g22269 ⟨trivial, a22268, trivial⟩

theorem a22270 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0556.g22270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22271 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0556.g22271 ⟨a22270, a22269, trivial, trivial, trivial, trivial, a22265, trivial⟩

theorem a22272 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0556.g22272 ⟨a22271, a22264, trivial, trivial⟩

theorem a22273 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0556.g22273 ⟨a22272, a22258, trivial⟩

theorem a22274 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0556.g22274 ⟨trivial, trivial, trivial, trivial⟩

theorem a22275 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0556.g22275 ⟨a22274, trivial, trivial⟩

theorem a22276 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0556.g22276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22277 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0556.g22277 ⟨trivial, trivial, a22276, trivial⟩

theorem a22278 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0556.g22278 ⟨trivial, a22277, trivial⟩

theorem a22279 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0556.g22279 ⟨trivial, a22278, trivial, trivial, trivial, trivial, trivial⟩

theorem a22280 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0557.g22280 ⟨a22279, trivial, trivial, trivial⟩

theorem a22281 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0557.g22281 ⟨a22280, a22275, trivial⟩

theorem a22282 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0557.g22282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22283 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0557.g22283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22284 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22284 ⟨trivial, a22283, trivial⟩

theorem a22285 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22285 ⟨trivial, a22284, trivial⟩

theorem a22286 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0557.g22286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22287 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0557.g22287 ⟨trivial, trivial, a22286, trivial⟩

theorem a22288 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22288 ⟨trivial, a22287, trivial⟩

theorem a22289 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0557.g22289 ⟨trivial, a22288, trivial, trivial, trivial⟩

theorem a22290 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22290 ⟨trivial, a22289, trivial⟩

theorem a22291 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0557.g22291 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22292 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0557.g22292 ⟨a22291, a22290, a22285, trivial, trivial, trivial, a22282, trivial⟩

theorem a22293 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0557.g22293 ⟨a22292, trivial, trivial, trivial, trivial⟩

theorem a22294 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0557.g22294 ⟨a22293, a22281, trivial⟩

theorem a22295 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0557.g22295 ⟨trivial, trivial, trivial⟩

theorem a22296 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 1, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0557.g22296 ⟨trivial, trivial, trivial, trivial⟩

theorem a22297 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22297 ⟨trivial, a22296, trivial⟩

theorem a22298 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0557.g22298 ⟨trivial, a22297, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22299 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0557.g22299 ⟨a22298, trivial, a22295, trivial⟩

theorem a22300 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0557.g22300 ⟨a22299, a22294, trivial⟩

theorem a22301 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22301 ⟨trivial, a22300, trivial⟩

theorem a22302 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0557.g22302 ⟨trivial, trivial, trivial⟩

theorem a22303 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22303 ⟨trivial, a22302, trivial⟩

theorem a22304 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0557.g22304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22305 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0557.g22305 ⟨a22304, a22303, trivial⟩

theorem a22306 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0557.g22306 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22307 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0557.g22307 ⟨a22306, a22305, trivial⟩

theorem a22308 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0557.g22308 ⟨trivial, trivial, trivial⟩

theorem a22309 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0557.g22309 ⟨trivial, trivial, trivial, trivial⟩

theorem a22310 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22310 ⟨trivial, a22309, trivial⟩

theorem a22311 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0557.g22311 ⟨trivial, a22310, trivial, trivial, trivial, trivial⟩

theorem a22312 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0557.g22312 ⟨a22311, a22308, trivial⟩

theorem a22313 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0557.g22313 ⟨trivial, trivial, trivial, trivial⟩

theorem a22314 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0557.g22314 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22315 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0557.g22315 ⟨a22314, a22313, trivial⟩

theorem a22316 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22316 ⟨trivial, a22315, trivial⟩

theorem a22317 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0557.g22317 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22318 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0557.g22318 ⟨a22317, a22316, a22312, trivial⟩

theorem a22319 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0557.g22319 ⟨trivial, a22318, trivial⟩

theorem a22320 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0558.g22320 ⟨trivial, trivial, trivial, trivial⟩

theorem a22321 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 4, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0558.g22321 ⟨trivial, trivial, trivial⟩

theorem a22322 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 4, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0558.g22322 ⟨trivial, a22321, trivial⟩

theorem a22323 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0558.g22323 ⟨trivial, a22322, trivial, trivial, trivial⟩

theorem a22324 : GoodAt (mkPar 11 4) tab11 [7, 4, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0558.g22324 ⟨trivial, a22323, trivial⟩

theorem a22325 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 9 382 Block0558.g22325 ⟨trivial, a22324, trivial, trivial, trivial, trivial, trivial, trivial, a22320, trivial⟩

theorem a22326 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0558.g22326 ⟨a22325, a22319, trivial, trivial, a22307, trivial⟩

theorem a22327 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0558.g22327 ⟨a22326, a22301, a22273, trivial⟩

theorem a22328 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0558.g22328 ⟨trivial, trivial, trivial, trivial⟩

theorem a22329 : GoodAt (mkPar 11 4) tab11 [1, 4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0558.g22329 ⟨trivial, a22328, trivial⟩

theorem a22330 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0558.g22330 ⟨a22329, a22327, trivial⟩

theorem a22331 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0558.g22331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22332 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0558.g22332 ⟨a22331, trivial, trivial, trivial⟩

theorem a22333 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0558.g22333 ⟨a22332, trivial⟩

theorem a22334 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0558.g22334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22335 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0558.g22335 ⟨a22334, a22333, trivial⟩

theorem a22336 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0558.g22336 ⟨trivial, trivial, trivial, trivial⟩

theorem a22337 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0558.g22337 ⟨trivial, trivial, a22336, trivial⟩

theorem a22338 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0558.g22338 ⟨trivial, a22337, trivial⟩

theorem a22339 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0558.g22339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22340 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0558.g22340 ⟨a22339, trivial, trivial, trivial, trivial⟩

theorem a22341 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0558.g22341 ⟨a22340, a22338, trivial⟩

theorem a22342 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0558.g22342 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22343 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0558.g22343 ⟨a22342, a22341, trivial⟩

theorem a22344 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0558.g22344 ⟨trivial, a22343, trivial⟩

theorem a22345 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0558.g22345 ⟨trivial, trivial, trivial⟩

theorem a22346 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0558.g22346 ⟨trivial, trivial, trivial, trivial⟩

theorem a22347 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0558.g22347 ⟨trivial, a22346, trivial⟩

theorem a22348 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0558.g22348 ⟨trivial, a22347, trivial, trivial, trivial, a22345, trivial⟩

theorem a22349 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0558.g22349 ⟨a22348, a22344, a22335, trivial⟩

theorem a22350 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0558.g22350 ⟨trivial, trivial, trivial, trivial⟩

theorem a22351 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0558.g22351 ⟨trivial, trivial, trivial⟩

theorem a22352 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0558.g22352 ⟨trivial, trivial, a22351, trivial⟩

theorem a22353 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0558.g22353 ⟨trivial, a22352, trivial⟩

theorem a22354 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0558.g22354 ⟨trivial, a22353, trivial, a22350, trivial⟩

theorem a22355 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0558.g22355 ⟨trivial, trivial, trivial⟩

theorem a22356 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0558.g22356 ⟨trivial, trivial, trivial⟩

theorem a22357 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0558.g22357 ⟨trivial, a22356, trivial⟩

theorem a22358 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0558.g22358 ⟨trivial, a22357, a22355, trivial⟩

theorem a22359 : GoodAt (mkPar 11 4) tab11 [2, 4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0558.g22359 ⟨trivial, a22358, trivial⟩

theorem a22360 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0559.g22360 ⟨trivial, a22359, trivial, a22354, trivial⟩

theorem a22361 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0559.g22361 ⟨trivial, trivial, trivial⟩

theorem a22362 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0559.g22362 ⟨trivial, trivial, trivial⟩

theorem a22363 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0559.g22363 ⟨trivial, a22362, trivial⟩

theorem a22364 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0559.g22364 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22365 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0559.g22365 ⟨a22364, a22363, a22361, trivial⟩

theorem a22366 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0559.g22366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22367 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0559.g22367 ⟨a22366, trivial, trivial⟩

theorem a22368 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0559.g22368 ⟨trivial, trivial, trivial⟩

theorem a22369 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0559.g22369 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22370 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0559.g22370 ⟨a22369, a22368, trivial⟩

theorem a22371 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0559.g22371 ⟨trivial, a22370, trivial⟩

theorem a22372 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0559.g22372 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22373 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0559.g22373 ⟨a22372, a22371, a22367, trivial⟩

theorem a22374 : GoodAt (mkPar 11 4) tab11 [2, 5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0559.g22374 ⟨trivial, a22373, trivial⟩

theorem a22375 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0559.g22375 ⟨trivial, a22374, trivial, a22365, trivial⟩

theorem a22376 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0559.g22376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22377 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0559.g22377 ⟨trivial, trivial, trivial, a22376, trivial⟩

theorem a22378 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0559.g22378 ⟨trivial, trivial, a22377, trivial⟩

theorem a22379 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0559.g22379 ⟨trivial, a22378, trivial⟩

theorem a22380 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0559.g22380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22381 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0559.g22381 ⟨a22380, a22379, trivial, trivial, trivial, trivial⟩

theorem a22382 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0559.g22382 ⟨a22381, trivial⟩

theorem a22383 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0559.g22383 ⟨trivial, trivial, trivial, trivial⟩

theorem a22384 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0559.g22384 ⟨trivial, a22383, trivial⟩

theorem a22385 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0559.g22385 ⟨trivial, a22384, trivial, trivial⟩

theorem a22386 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0559.g22386 ⟨trivial, a22385, trivial⟩

theorem a22387 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0559.g22387 ⟨trivial, a22386, trivial, trivial, trivial⟩

theorem a22388 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0559.g22388 ⟨a22387, a22382, trivial⟩

theorem a22389 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0559.g22389 ⟨trivial, trivial, trivial, trivial⟩

theorem a22390 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0559.g22390 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22391 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0559.g22391 ⟨a22390, a22389, trivial⟩

theorem a22392 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0559.g22392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22393 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0559.g22393 ⟨trivial, a22392, trivial⟩

theorem a22394 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0559.g22394 ⟨trivial, a22393, trivial, trivial⟩

theorem a22395 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0559.g22395 ⟨trivial, trivial, trivial, trivial⟩

theorem a22396 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0559.g22396 ⟨trivial, a22395, trivial⟩

theorem a22397 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0559.g22397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22398 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 7 Block0559.g22398 ⟨a22397, a22396, a22394, trivial, trivial, trivial, trivial⟩

theorem a22399 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0559.g22399 ⟨a22398, a22391, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
