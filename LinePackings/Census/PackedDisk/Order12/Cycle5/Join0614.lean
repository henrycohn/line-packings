module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2456
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2457
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2458
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2459
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0613

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a98240 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 4, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98240 ⟨trivial, a98239, trivial⟩

theorem a98241 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2456.g98241 ⟨trivial, a98240, trivial, trivial, trivial, trivial⟩

theorem a98242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2456.g98242 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98243 ⟨trivial, a98242, trivial⟩

theorem a98244 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2456.g98244 ⟨trivial, a98243, a98241, trivial⟩

theorem a98245 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98245 ⟨trivial, a98244, trivial⟩

theorem a98246 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2456.g98246 ⟨trivial, a98245, trivial, trivial⟩

theorem a98247 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2456.g98247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98248 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98248 ⟨trivial, a98247, trivial⟩

theorem a98249 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98249 ⟨trivial, a98248, trivial⟩

theorem a98250 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2456.g98250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98251 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2456.g98251 ⟨a98250, a98249, a98246, a98238, trivial, trivial, a98235, trivial⟩

theorem a98252 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2456.g98252 ⟨a98251, a98233, trivial, trivial, a98216, trivial⟩

theorem a98253 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2456.g98253 ⟨a98252, a98208, trivial⟩

theorem a98254 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2456.g98254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98255 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2456.g98255 ⟨a98254, trivial, trivial⟩

theorem a98256 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98256 ⟨trivial, a98255, trivial⟩

theorem a98257 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98257 ⟨trivial, a98256, trivial⟩

theorem a98258 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2456.g98258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98259 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2456.g98259 ⟨a98258, a98257, trivial, trivial, trivial⟩

theorem a98260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2456.g98260 ⟨a98259, trivial, trivial⟩

theorem a98261 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2456.g98261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98262 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2456.g98262 ⟨a98261, trivial, trivial⟩

theorem a98263 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2456.g98263 ⟨trivial, trivial, trivial⟩

theorem a98264 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98264 ⟨trivial, a98263, trivial⟩

theorem a98265 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2456.g98265 ⟨trivial, a98264, trivial, trivial⟩

theorem a98266 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98266 ⟨trivial, a98265, trivial⟩

theorem a98267 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2456.g98267 ⟨trivial, a98266, trivial⟩

theorem a98268 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2456.g98268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98269 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2456.g98269 ⟨a98268, a98267, trivial, trivial, a98262, trivial⟩

theorem a98270 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2456.g98270 ⟨a98269, a98260, trivial⟩

theorem a98271 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2456.g98271 ⟨trivial, trivial, trivial, trivial⟩

theorem a98272 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2456.g98272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98273 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2456.g98273 ⟨a98272, trivial, trivial, trivial, a98271, trivial⟩

theorem a98274 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2456.g98274 ⟨a98273, a98270, trivial⟩

theorem a98275 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2456.g98275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98276 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2456.g98276 ⟨a98275, trivial, trivial⟩

theorem a98277 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2456.g98277 ⟨trivial, trivial, trivial⟩

theorem a98278 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2456.g98278 ⟨trivial, trivial, trivial⟩

theorem a98279 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2456.g98279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98280 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2457.g98280 ⟨a98279, trivial, a98278, trivial⟩

theorem a98281 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2457.g98281 ⟨trivial, trivial, trivial⟩

theorem a98282 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98282 ⟨trivial, a98281, trivial⟩

theorem a98283 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2457.g98283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98284 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2457.g98284 ⟨trivial, trivial, trivial, trivial, trivial, a98283, trivial⟩

theorem a98285 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2457.g98285 ⟨a98284, a98282, trivial, trivial, trivial, a98280, trivial⟩

theorem a98286 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2457.g98286 ⟨a98285, a98277, a98276, trivial⟩

theorem a98287 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98287 ⟨trivial, a98286, trivial⟩

theorem a98288 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2457.g98288 ⟨trivial, trivial, trivial, trivial⟩

theorem a98289 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2457.g98289 ⟨a98288, a98287, trivial⟩

theorem a98290 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2457.g98290 ⟨trivial, trivial, trivial⟩

theorem a98291 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98291 ⟨trivial, a98290, trivial⟩

theorem a98292 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2457.g98292 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98293 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2457.g98293 ⟨a98292, a98291, trivial, trivial, trivial⟩

theorem a98294 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98294 ⟨trivial, a98293, trivial⟩

theorem a98295 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98295 ⟨trivial, a98294, trivial⟩

theorem a98296 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2457.g98296 ⟨trivial, trivial, trivial⟩

theorem a98297 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2457.g98297 ⟨trivial, trivial, trivial, trivial⟩

theorem a98298 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2457.g98298 ⟨trivial, trivial, trivial, trivial⟩

theorem a98299 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2457.g98299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a98298, trivial⟩

theorem a98300 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2457.g98300 ⟨a98299, a98297, a98296, trivial⟩

theorem a98301 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98301 ⟨trivial, a98300, trivial⟩

theorem a98302 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2457.g98302 ⟨trivial, trivial, trivial, trivial⟩

theorem a98303 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2457.g98303 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98304 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2457.g98304 ⟨a98303, trivial⟩

theorem a98305 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98305 ⟨trivial, a98304, trivial⟩

theorem a98306 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2457.g98306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98307 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98307 ⟨trivial, a98306, trivial⟩

theorem a98308 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2457.g98308 ⟨trivial, a98307, a98305, trivial, trivial, a98302, trivial⟩

theorem a98309 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2457.g98309 ⟨a98308, a98301, a98295, trivial, trivial, trivial⟩

theorem a98310 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2457.g98310 ⟨a98309, a98289, trivial, trivial⟩

theorem a98311 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2457.g98311 ⟨trivial, trivial, trivial, trivial⟩

theorem a98312 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2457.g98312 ⟨trivial, trivial, trivial, trivial⟩

theorem a98313 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98313 ⟨trivial, a98312, trivial⟩

theorem a98314 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2457.g98314 ⟨trivial, a98313, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98315 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2457.g98315 ⟨a98314, a98311, trivial, trivial⟩

theorem a98316 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2457.g98316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98317 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2457.g98317 ⟨a98316, trivial, trivial, trivial, trivial⟩

theorem a98318 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2457.g98318 ⟨trivial, a98317, trivial⟩

theorem a98319 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2457.g98319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98320 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2458.g98320 ⟨a98319, a98318, trivial, trivial, trivial⟩

theorem a98321 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98321 ⟨trivial, a98320, trivial⟩

theorem a98322 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98322 ⟨trivial, a98321, trivial⟩

theorem a98323 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2458.g98323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98324 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2458.g98324 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98325 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98325 ⟨trivial, a98324, trivial⟩

theorem a98326 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98326 ⟨trivial, a98325, trivial⟩

theorem a98327 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2458.g98327 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98328 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98328 ⟨trivial, a98327, trivial⟩

theorem a98329 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2458.g98329 ⟨trivial, a98328, a98326, trivial, trivial, trivial, a98323, trivial⟩

theorem a98330 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2458.g98330 ⟨a98329, a98322, trivial, trivial, a98315, trivial⟩

theorem a98331 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2458.g98331 ⟨a98330, a98310, trivial⟩

theorem a98332 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2458.g98332 ⟨trivial, trivial, trivial, trivial⟩

theorem a98333 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98333 ⟨trivial, a98332, trivial⟩

theorem a98334 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2458.g98334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98335 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2458.g98335 ⟨a98334, a98333, trivial, trivial⟩

theorem a98336 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2458.g98336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98337 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2458.g98337 ⟨a98336, trivial, trivial, trivial⟩

theorem a98338 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98338 ⟨trivial, a98337, trivial⟩

theorem a98339 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2458.g98339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98340 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2458.g98340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98341 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98341 ⟨trivial, a98340, trivial⟩

theorem a98342 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2458.g98342 ⟨trivial, a98341, trivial, trivial, trivial, trivial, a98339, trivial⟩

theorem a98343 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2458.g98343 ⟨a98342, a98338, a98335, trivial⟩

theorem a98344 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2458.g98344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98345 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2458.g98345 ⟨a98344, trivial, trivial, trivial⟩

theorem a98346 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98346 ⟨trivial, a98345, trivial⟩

theorem a98347 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2458.g98347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98348 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2458.g98348 ⟨a98347, a98346, trivial, trivial, trivial⟩

theorem a98349 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2458.g98349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98350 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2458.g98350 ⟨a98349, a98348, trivial⟩

theorem a98351 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98351 ⟨trivial, a98350, trivial⟩

theorem a98352 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2458.g98352 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98353 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2458.g98353 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98354 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98354 ⟨trivial, a98353, trivial⟩

theorem a98355 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2458.g98355 ⟨trivial, a98354, trivial, a98352, trivial⟩

theorem a98356 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2458.g98356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98357 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98357 ⟨trivial, a98356, trivial⟩

theorem a98358 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2458.g98358 ⟨trivial, a98357, trivial⟩

theorem a98359 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2458.g98359 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98360 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2459.g98360 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98361 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98361 ⟨trivial, a98360, trivial⟩

theorem a98362 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2459.g98362 ⟨trivial, a98361, a98359, trivial⟩

theorem a98363 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98363 ⟨trivial, a98362, trivial⟩

theorem a98364 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2459.g98364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98365 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2459.g98365 ⟨a98364, a98363, a98358, trivial, trivial, trivial, a98355, trivial⟩

theorem a98366 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2459.g98366 ⟨a98365, a98351, trivial, trivial, a98343, trivial⟩

theorem a98367 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2459.g98367 ⟨a98366, a98331, trivial⟩

theorem a98368 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2459.g98368 ⟨trivial, trivial, trivial, trivial⟩

theorem a98369 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98369 ⟨trivial, a98368, trivial⟩

theorem a98370 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98370 ⟨trivial, a98369, trivial⟩

theorem a98371 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98371 ⟨trivial, a98370, trivial⟩

theorem a98372 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2459.g98372 ⟨a98371, a98367, trivial⟩

theorem a98373 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2459.g98373 ⟨trivial, trivial, trivial, trivial⟩

theorem a98374 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98374 ⟨trivial, a98373, trivial⟩

theorem a98375 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98375 ⟨trivial, a98374, trivial⟩

theorem a98376 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2459.g98376 ⟨trivial, trivial, trivial⟩

theorem a98377 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2459.g98377 ⟨trivial, a98376, trivial, trivial⟩

theorem a98378 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98378 ⟨trivial, a98377, trivial⟩

theorem a98379 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98379 ⟨trivial, a98378, trivial⟩

theorem a98380 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98380 ⟨trivial, a98379, trivial⟩

theorem a98381 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2459.g98381 ⟨trivial, a98380, a98375, trivial⟩

theorem a98382 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2459.g98382 ⟨a98381, a98372, a98274, trivial⟩

theorem a98383 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2459.g98383 ⟨trivial, trivial, trivial, trivial⟩

theorem a98384 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2459.g98384 ⟨trivial, trivial, trivial, trivial⟩

theorem a98385 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2459.g98385 ⟨trivial, a98384, trivial⟩

theorem a98386 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2459.g98386 ⟨trivial, a98385, trivial, a98383, trivial⟩

theorem a98387 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2459.g98387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98388 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2459.g98388 ⟨a98387, a98386, trivial⟩

theorem a98389 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2459.g98389 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98390 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2459.g98390 ⟨trivial, trivial, trivial, a98389, trivial⟩

theorem a98391 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2459.g98391 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98392 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2459.g98392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98393 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2459.g98393 ⟨a98392, a98391, a98390, trivial, trivial, trivial⟩

theorem a98394 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2459.g98394 ⟨a98393, a98388, trivial, trivial⟩

theorem a98395 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2459.g98395 ⟨trivial, trivial, trivial, trivial⟩

theorem a98396 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2459.g98396 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98397 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2459.g98397 ⟨trivial, trivial, trivial⟩

theorem a98398 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2459.g98398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98399 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2459.g98399 ⟨a98398, a98397, a98396, trivial, trivial, a98395, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
