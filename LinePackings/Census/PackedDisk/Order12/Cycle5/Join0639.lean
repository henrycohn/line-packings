module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2556
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2557
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2558
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2559
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0638

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a102240 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2556.g102240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102241 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2556.g102241 ⟨a102240, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102242 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2556.g102242 ⟨a102241, a102239, trivial, trivial⟩

theorem a102243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2556.g102243 ⟨trivial, trivial, trivial⟩

theorem a102244 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2556.g102244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2556.g102245 ⟨a102244, trivial, a102243, trivial, trivial⟩

theorem a102246 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2556.g102246 ⟨trivial, trivial, trivial, trivial⟩

theorem a102247 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2556.g102247 ⟨trivial, trivial, trivial, trivial⟩

theorem a102248 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2556.g102248 ⟨trivial, a102247, trivial⟩

theorem a102249 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2556.g102249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102250 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2556.g102250 ⟨a102249, a102248, a102246, trivial, trivial, trivial, a102245, trivial⟩

theorem a102251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2556.g102251 ⟨a102250, a102242, trivial⟩

theorem a102252 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2556.g102252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102253 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2556.g102253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2556.g102254 ⟨a102253, trivial, trivial, trivial, trivial⟩

theorem a102255 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2556.g102255 ⟨trivial, a102254, trivial⟩

theorem a102256 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2556.g102256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102257 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2556.g102257 ⟨a102256, a102255, a102252, trivial⟩

theorem a102258 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2556.g102258 ⟨trivial, trivial, trivial, trivial⟩

theorem a102259 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2556.g102259 ⟨a102258, trivial, a102257, trivial⟩

theorem a102260 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2556.g102260 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102261 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2556.g102261 ⟨a102260, trivial, a102259, trivial⟩

theorem a102262 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2556.g102262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102263 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2556.g102263 ⟨a102262, trivial, trivial, trivial⟩

theorem a102264 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2556.g102264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102265 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2556.g102265 ⟨a102264, a102263, trivial⟩

theorem a102266 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2556.g102266 ⟨trivial, trivial, trivial, trivial⟩

theorem a102267 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2556.g102267 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102268 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2556.g102268 ⟨trivial, a102267, trivial⟩

theorem a102269 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2556.g102269 ⟨trivial, a102268, trivial, trivial, trivial, trivial, a102266, trivial⟩

theorem a102270 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2556.g102270 ⟨a102269, trivial, trivial, trivial⟩

theorem a102271 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2556.g102271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102272 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2556.g102272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102273 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2556.g102273 ⟨trivial, a102272, trivial⟩

theorem a102274 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2556.g102274 ⟨trivial, a102273, trivial, trivial, trivial, trivial, a102271, trivial⟩

theorem a102275 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2556.g102275 ⟨a102274, a102270, trivial⟩

theorem a102276 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2556.g102276 ⟨trivial, a102275, trivial⟩

theorem a102277 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2556.g102277 ⟨trivial, a102276, a102265, trivial⟩

theorem a102278 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2556.g102278 ⟨trivial, trivial, trivial, trivial⟩

theorem a102279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2556.g102279 ⟨trivial, trivial, trivial, trivial⟩

theorem a102280 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2557.g102280 ⟨trivial, a102279, trivial⟩

theorem a102281 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2557.g102281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102282 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2557.g102282 ⟨a102281, a102280, a102278, trivial⟩

theorem a102283 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2557.g102283 ⟨trivial, trivial, trivial, trivial⟩

theorem a102284 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2557.g102284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102285 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2557.g102285 ⟨trivial, trivial, a102284, trivial⟩

theorem a102286 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2557.g102286 ⟨trivial, trivial, a102285, trivial⟩

theorem a102287 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2557.g102287 ⟨trivial, trivial, trivial, trivial⟩

theorem a102288 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2557.g102288 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102289 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2557.g102289 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102290 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2557.g102290 ⟨trivial, a102289, trivial⟩

theorem a102291 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2557.g102291 ⟨trivial, a102290, a102288, trivial⟩

theorem a102292 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2557.g102292 ⟨trivial, a102291, trivial⟩

theorem a102293 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2557.g102293 ⟨trivial, a102292, a102287, trivial⟩

theorem a102294 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2557.g102294 ⟨trivial, trivial, trivial⟩

theorem a102295 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2557.g102295 ⟨a102294, trivial⟩

theorem a102296 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2557.g102296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102297 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2557.g102297 ⟨a102296, a102295, a102293, a102286, a102283, trivial, trivial, a102282, trivial⟩

theorem a102298 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2557.g102298 ⟨a102297, a102277, a102261, trivial, trivial, a102251, trivial⟩

theorem a102299 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2557.g102299 ⟨a102298, trivial, trivial⟩

theorem a102300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2557.g102300 ⟨trivial, trivial, trivial⟩

theorem a102301 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2557.g102301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102302 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2557.g102302 ⟨a102301, a102300, trivial, trivial⟩

theorem a102303 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2557.g102303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102304 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2557.g102304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102305 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2557.g102305 ⟨a102304, trivial, trivial, trivial, trivial, trivial, a102303, trivial⟩

theorem a102306 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2557.g102306 ⟨a102305, a102302, trivial⟩

theorem a102307 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2557.g102307 ⟨trivial, a102306, trivial⟩

theorem a102308 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2557.g102308 ⟨trivial, trivial, trivial, trivial⟩

theorem a102309 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2557.g102309 ⟨trivial, trivial, trivial, trivial⟩

theorem a102310 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2557.g102310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102311 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2557.g102311 ⟨trivial, trivial, trivial, trivial⟩

theorem a102312 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2557.g102312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102313 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2557.g102313 ⟨a102312, trivial, a102311, trivial⟩

theorem a102314 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2557.g102314 ⟨trivial, a102313, trivial⟩

theorem a102315 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2557.g102315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102316 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2557.g102316 ⟨a102315, a102314, trivial, a102310, a102309, trivial, trivial, a102308, trivial⟩

theorem a102317 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2557.g102317 ⟨a102316, a102307, trivial, trivial⟩

theorem a102318 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2557.g102318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102319 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2557.g102319 ⟨a102318, trivial, trivial⟩

theorem a102320 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102320 ⟨trivial, a102319, trivial⟩

theorem a102321 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2558.g102321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102322 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2558.g102322 ⟨a102321, a102320, trivial, trivial⟩

theorem a102323 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2558.g102323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2558.g102324 ⟨a102323, trivial, trivial, trivial⟩

theorem a102325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2558.g102325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102326 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2558.g102326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a102325, trivial⟩

theorem a102327 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2558.g102327 ⟨a102326, a102324, trivial⟩

theorem a102328 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102328 ⟨trivial, a102327, trivial⟩

theorem a102329 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2558.g102329 ⟨trivial, trivial, trivial, trivial⟩

theorem a102330 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102330 ⟨trivial, a102329, trivial⟩

theorem a102331 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2558.g102331 ⟨trivial, a102330, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102332 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2558.g102332 ⟨a102331, a102328, trivial, trivial⟩

theorem a102333 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102333 ⟨trivial, a102332, trivial⟩

theorem a102334 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2558.g102334 ⟨trivial, a102333, a102322, trivial⟩

theorem a102335 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2558.g102335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102336 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2558.g102336 ⟨a102335, trivial, trivial⟩

theorem a102337 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2558.g102337 ⟨a102336, trivial⟩

theorem a102338 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2558.g102338 ⟨trivial, trivial, trivial, trivial⟩

theorem a102339 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102339 ⟨trivial, a102338, trivial⟩

theorem a102340 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2558.g102340 ⟨trivial, a102339, trivial, trivial, trivial⟩

theorem a102341 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2558.g102341 ⟨trivial, trivial, trivial, trivial⟩

theorem a102342 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2558.g102342 ⟨trivial, trivial, a102341, trivial⟩

theorem a102343 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2558.g102343 ⟨trivial, trivial, trivial, trivial⟩

theorem a102344 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102344 ⟨trivial, a102343, trivial⟩

theorem a102345 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2558.g102345 ⟨trivial, a102344, trivial, trivial, trivial⟩

theorem a102346 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102346 ⟨trivial, a102345, trivial⟩

theorem a102347 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2558.g102347 ⟨trivial, a102346, trivial, trivial⟩

theorem a102348 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2558.g102348 ⟨trivial, trivial, trivial, trivial⟩

theorem a102349 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2558.g102349 ⟨a102348, trivial⟩

theorem a102350 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 142 Block2558.g102350 ⟨trivial, a102349, a102347, a102342, trivial, trivial, trivial, a102340, trivial⟩

theorem a102351 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2558.g102351 ⟨a102350, a102337, a102334, trivial, trivial, a102317, trivial⟩

theorem a102352 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2558.g102352 ⟨a102351, a102299, trivial⟩

theorem a102353 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2558.g102353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102354 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2558.g102354 ⟨a102353, trivial, trivial⟩

theorem a102355 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102355 ⟨trivial, a102354, trivial⟩

theorem a102356 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102356 ⟨trivial, a102355, trivial⟩

theorem a102357 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2558.g102357 ⟨a102356, a102352, trivial⟩

theorem a102358 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2558.g102358 ⟨trivial, trivial, trivial, trivial⟩

theorem a102359 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2558.g102359 ⟨trivial, a102358, trivial⟩

theorem a102360 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2559.g102360 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102361 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2559.g102361 ⟨trivial, trivial, trivial, trivial, a102360, trivial⟩

theorem a102362 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2559.g102362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102363 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2559.g102363 ⟨trivial, trivial, trivial, a102362, trivial, trivial⟩

theorem a102364 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2559.g102364 ⟨trivial, trivial, trivial, trivial⟩

theorem a102365 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2559.g102365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102366 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2559.g102366 ⟨a102365, a102364, trivial⟩

theorem a102367 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2559.g102367 ⟨trivial, a102366, trivial⟩

theorem a102368 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2559.g102368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102369 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2559.g102369 ⟨a102368, a102367, a102363, a102361, trivial, trivial, a102359, trivial⟩

theorem a102370 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2559.g102370 ⟨a102369, trivial, trivial⟩

theorem a102371 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2559.g102371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2559.g102372 ⟨a102371, trivial, trivial⟩

theorem a102373 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2559.g102373 ⟨trivial, a102372, trivial⟩

theorem a102374 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2559.g102374 ⟨trivial, trivial, trivial⟩

theorem a102375 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2559.g102375 ⟨trivial, a102374, trivial⟩

theorem a102376 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2559.g102376 ⟨trivial, a102375, trivial, trivial⟩

theorem a102377 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2559.g102377 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102378 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2559.g102378 ⟨trivial, trivial, trivial, trivial⟩

theorem a102379 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2559.g102379 ⟨trivial, a102378, trivial⟩

theorem a102380 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 182 Block2559.g102380 ⟨trivial, a102379, trivial, trivial, a102377, trivial, trivial, a102376, trivial⟩

theorem a102381 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2559.g102381 ⟨a102380, a102373, a102370, trivial⟩

theorem a102382 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2559.g102382 ⟨trivial, trivial, trivial⟩

theorem a102383 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2559.g102383 ⟨trivial, a102382, trivial, trivial⟩

theorem a102384 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2559.g102384 ⟨trivial, a102383, trivial⟩

theorem a102385 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2559.g102385 ⟨trivial, trivial, a102384, trivial⟩

theorem a102386 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2559.g102386 ⟨trivial, trivial, trivial, trivial⟩

theorem a102387 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2559.g102387 ⟨trivial, a102386, trivial⟩

theorem a102388 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2559.g102388 ⟨trivial, a102387, trivial⟩

theorem a102389 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2559.g102389 ⟨trivial, a102388, a102385, trivial, trivial⟩

theorem a102390 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2559.g102390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2559.g102391 ⟨a102390, trivial, trivial⟩

theorem a102392 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2559.g102392 ⟨trivial, a102391, trivial⟩

theorem a102393 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2559.g102393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102394 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2559.g102394 ⟨a102393, a102392, trivial, trivial⟩

theorem a102395 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2559.g102395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102396 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2559.g102396 ⟨a102395, trivial, trivial⟩

theorem a102397 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2559.g102397 ⟨trivial, a102396, trivial⟩

theorem a102398 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2559.g102398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102399 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2559.g102399 ⟨a102398, a102397, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
