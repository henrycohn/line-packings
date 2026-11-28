module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0756
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0757
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0758
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0759
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0186
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0188

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a30240 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0756.g30240 ⟨trivial, a30239, a30237, trivial⟩

theorem a30241 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0756.g30241 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30242 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0756.g30242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30243 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0756.g30243 ⟨a30242, a30241, trivial⟩

theorem a30244 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30244 ⟨trivial, a30243, trivial⟩

theorem a30245 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0756.g30245 ⟨trivial, trivial, trivial, trivial⟩

theorem a30246 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0756.g30246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a30245, trivial⟩

theorem a30247 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0756.g30247 ⟨a30246, a30244, a30240, a30233, trivial, trivial, a30229, trivial⟩

theorem a30248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0756.g30248 ⟨a30247, trivial, trivial⟩

theorem a30249 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30249 ⟨trivial, a30248, trivial⟩

theorem a30250 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0756.g30250 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30251 ⟨trivial, a30250, trivial⟩

theorem a30252 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30252 ⟨trivial, a30251, trivial⟩

theorem a30253 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0756.g30253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30254 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0756.g30254 ⟨a30253, a30252, trivial, trivial⟩

theorem a30255 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0756.g30255 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30256 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0756.g30256 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30257 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30257 ⟨trivial, a30256, trivial⟩

theorem a30258 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30258 ⟨trivial, a30257, trivial⟩

theorem a30259 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0756.g30259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30260 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0756.g30260 ⟨a30259, a30258, trivial, trivial⟩

theorem a30261 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30261 ⟨trivial, a30260, trivial⟩

theorem a30262 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0756.g30262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30263 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0756.g30263 ⟨a30262, a30261, trivial, a30255, trivial, trivial, a30254, trivial⟩

theorem a30264 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0756.g30264 ⟨a30263, a30249, a30227, trivial⟩

theorem a30265 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30265 ⟨trivial, a30264, trivial⟩

theorem a30266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0756.g30266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30267 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0756.g30267 ⟨a30266, trivial, trivial⟩

theorem a30268 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0756.g30268 ⟨trivial, trivial, a30267, trivial⟩

theorem a30269 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0756.g30269 ⟨trivial, trivial, trivial, trivial⟩

theorem a30270 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0756.g30270 ⟨trivial, trivial, a30269, trivial⟩

theorem a30271 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0756.g30271 ⟨trivial, trivial, trivial, trivial⟩

theorem a30272 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30272 ⟨trivial, a30271, trivial⟩

theorem a30273 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0756.g30273 ⟨trivial, a30272, a30270, trivial, trivial⟩

theorem a30274 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0756.g30274 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30275 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0756.g30275 ⟨trivial, trivial, a30274, trivial⟩

theorem a30276 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0756.g30276 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30277 ⟨trivial, a30276, trivial⟩

theorem a30278 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0756.g30278 ⟨trivial, a30277, trivial⟩

theorem a30279 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0756.g30279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30280 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0757.g30280 ⟨a30279, a30278, trivial, trivial⟩

theorem a30281 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0757.g30281 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30282 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0757.g30282 ⟨trivial, a30281, trivial⟩

theorem a30283 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0757.g30283 ⟨trivial, a30282, trivial⟩

theorem a30284 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0757.g30284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30285 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0757.g30285 ⟨a30284, a30283, trivial, trivial⟩

theorem a30286 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0757.g30286 ⟨trivial, a30285, trivial⟩

theorem a30287 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0757.g30287 ⟨trivial, a30286, trivial, a30280, trivial⟩

theorem a30288 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0757.g30288 ⟨trivial, a30287, trivial⟩

theorem a30289 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0757.g30289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30290 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0757.g30290 ⟨a30289, a30288, a30275, a30273, trivial, trivial, trivial, a30268, trivial⟩

theorem a30291 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0757.g30291 ⟨a30290, a30265, a30209, a30194, trivial, trivial, a30183, trivial⟩

theorem a30292 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0757.g30292 ⟨a30291, a30154, a29906, a29880, trivial⟩

theorem a30293 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0757.g30293 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30294 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0757.g30294 ⟨a30293, trivial, trivial⟩

theorem a30295 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0757.g30295 ⟨trivial, trivial, trivial⟩

theorem a30296 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0757.g30296 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30297 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0757.g30297 ⟨a30296, a30295, trivial⟩

theorem a30298 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0757.g30298 ⟨trivial, trivial, a30297, trivial⟩

theorem a30299 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0757.g30299 ⟨trivial, trivial, trivial⟩

theorem a30300 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0757.g30300 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30301 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0757.g30301 ⟨a30300, a30299, trivial⟩

theorem a30302 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0757.g30302 ⟨trivial, a30301, trivial⟩

theorem a30303 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0757.g30303 ⟨trivial, a30302, a30298, a30294, trivial⟩

theorem a30304 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0757.g30304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30305 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0757.g30305 ⟨a30304, trivial, trivial⟩

theorem a30306 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0757.g30306 ⟨trivial, a30305, trivial⟩

theorem a30307 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0757.g30307 ⟨trivial, a30306, trivial, trivial⟩

theorem a30308 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0757.g30308 ⟨trivial, trivial, trivial, trivial⟩

theorem a30309 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0757.g30309 ⟨a30308, trivial⟩

theorem a30310 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0757.g30310 ⟨trivial, a30309, trivial, trivial⟩

theorem a30311 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 55 Block0757.g30311 ⟨trivial, trivial, a30310, trivial, trivial, trivial, trivial⟩

theorem a30312 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0757.g30312 ⟨a30311, a30307, trivial, trivial⟩

theorem a30313 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0757.g30313 ⟨a30312, trivial, trivial⟩

theorem a30314 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0757.g30314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30315 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0757.g30315 ⟨a30314, trivial, trivial, trivial, trivial, trivial⟩

theorem a30316 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0757.g30316 ⟨a30315, a30313, trivial⟩

theorem a30317 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0757.g30317 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30318 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0757.g30318 ⟨a30317, trivial, trivial⟩

theorem a30319 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0757.g30319 ⟨trivial, a30318, trivial⟩

theorem a30320 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0758.g30320 ⟨a30319, trivial⟩

theorem a30321 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0758.g30321 ⟨trivial, trivial, trivial, trivial⟩

theorem a30322 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0758.g30322 ⟨trivial, trivial, trivial, trivial⟩

theorem a30323 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0758.g30323 ⟨trivial, a30322, trivial⟩

theorem a30324 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0758.g30324 ⟨trivial, a30323, trivial⟩

theorem a30325 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0758.g30325 ⟨trivial, a30324, trivial, trivial⟩

theorem a30326 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0758.g30326 ⟨trivial, trivial, trivial, trivial⟩

theorem a30327 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0758.g30327 ⟨a30326, trivial⟩

theorem a30328 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0758.g30328 ⟨trivial, trivial, trivial, trivial⟩

theorem a30329 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 223 Block0758.g30329 ⟨trivial, trivial, a30328, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30330 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0758.g30330 ⟨a30329, a30327, a30325, trivial, trivial, a30321, trivial⟩

theorem a30331 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0758.g30331 ⟨a30330, a30320, a30316, trivial⟩

theorem a30332 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0758.g30332 ⟨trivial, trivial, trivial, trivial⟩

theorem a30333 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0758.g30333 ⟨trivial, a30332, trivial⟩

theorem a30334 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0758.g30334 ⟨a30333, trivial⟩

theorem a30335 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0758.g30335 ⟨trivial, trivial, trivial, trivial⟩

theorem a30336 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0758.g30336 ⟨trivial, trivial, trivial, trivial⟩

theorem a30337 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0758.g30337 ⟨trivial, a30336, trivial⟩

theorem a30338 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0758.g30338 ⟨trivial, a30337, a30335, trivial⟩

theorem a30339 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0758.g30339 ⟨a30338, a30334, a30331, trivial⟩

theorem a30340 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0758.g30340 ⟨trivial, trivial, trivial⟩

theorem a30341 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0758.g30341 ⟨trivial, a30340, trivial⟩

theorem a30342 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0758.g30342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30343 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0758.g30343 ⟨a30342, a30341, trivial, trivial⟩

theorem a30344 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0758.g30344 ⟨trivial, trivial, a30343, trivial⟩

theorem a30345 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0758.g30345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30346 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0758.g30346 ⟨a30345, trivial, trivial⟩

theorem a30347 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0758.g30347 ⟨trivial, a30346, trivial⟩

theorem a30348 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0758.g30348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30349 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0758.g30349 ⟨a30348, a30347, a30344, trivial, trivial⟩

theorem a30350 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0758.g30350 ⟨trivial, trivial, trivial, trivial⟩

theorem a30351 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0758.g30351 ⟨trivial, a30350, trivial⟩

theorem a30352 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0758.g30352 ⟨trivial, trivial, trivial⟩

theorem a30353 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0758.g30353 ⟨trivial, a30352, trivial⟩

theorem a30354 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0758.g30354 ⟨trivial, a30353, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30355 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0758.g30355 ⟨a30354, a30351, trivial⟩

theorem a30356 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0758.g30356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30357 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0758.g30357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30358 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0758.g30358 ⟨a30357, trivial, a30356, trivial⟩

theorem a30359 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0758.g30359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30360 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0759.g30360 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30361 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0759.g30361 ⟨trivial, a30360, trivial⟩

theorem a30362 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0759.g30362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30363 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0759.g30363 ⟨a30362, a30361, trivial, trivial, trivial, trivial, a30359, trivial⟩

theorem a30364 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0759.g30364 ⟨a30363, a30358, trivial⟩

theorem a30365 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0759.g30365 ⟨trivial, a30364, trivial⟩

theorem a30366 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0759.g30366 ⟨trivial, a30365, a30355, trivial⟩

theorem a30367 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0759.g30367 ⟨trivial, trivial, trivial⟩

theorem a30368 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0759.g30368 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30369 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0759.g30369 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30370 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0759.g30370 ⟨a30369, trivial⟩

theorem a30371 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0759.g30371 ⟨trivial, trivial, trivial, trivial⟩

theorem a30372 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0759.g30372 ⟨a30371, trivial⟩

theorem a30373 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0759.g30373 ⟨trivial, a30372, a30370, trivial, trivial⟩

theorem a30374 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0759.g30374 ⟨trivial, trivial, trivial, trivial⟩

theorem a30375 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0759.g30375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30376 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0759.g30376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30377 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0759.g30377 ⟨trivial, a30376, trivial⟩

theorem a30378 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0759.g30378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30379 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0759.g30379 ⟨a30378, a30377, a30375, trivial⟩

theorem a30380 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0759.g30380 ⟨a30379, trivial⟩

theorem a30381 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0759.g30381 ⟨trivial, a30380, a30374, trivial⟩

theorem a30382 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0759.g30382 ⟨trivial, trivial, trivial⟩

theorem a30383 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0759.g30383 ⟨trivial, a30382, trivial⟩

theorem a30384 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 66 Block0759.g30384 ⟨trivial, a30383, a30381, a30373, a30368, trivial, a30367, trivial⟩

theorem a30385 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0759.g30385 ⟨a30384, a30366, a30349, trivial, trivial⟩

theorem a30386 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0759.g30386 ⟨a30385, trivial, trivial⟩

theorem a30387 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0759.g30387 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30388 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0759.g30388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30389 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0759.g30389 ⟨trivial, trivial, trivial⟩

theorem a30390 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0759.g30390 ⟨trivial, a30389, trivial⟩

theorem a30391 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 71 Block0759.g30391 ⟨trivial, a30390, a30388, a30387, trivial, trivial, trivial, trivial⟩

theorem a30392 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0759.g30392 ⟨a30391, trivial, trivial⟩

theorem a30393 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0759.g30393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0759.g30394 ⟨a30393, trivial, trivial⟩

theorem a30395 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0759.g30395 ⟨trivial, a30394, trivial⟩

theorem a30396 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0759.g30396 ⟨trivial, a30395, trivial, trivial⟩

theorem a30397 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0759.g30397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30398 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0759.g30398 ⟨a30397, trivial, trivial, trivial⟩

theorem a30399 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0759.g30399 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
