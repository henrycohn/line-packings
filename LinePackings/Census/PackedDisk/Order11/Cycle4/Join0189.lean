module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0756
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0757
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0758
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0759
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0188

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a30240 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0756.g30240 ⟨trivial, trivial, trivial, trivial⟩

theorem a30241 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 223 Block0756.g30241 ⟨trivial, trivial, a30240, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30242 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0756.g30242 ⟨a30241, a30239, a30234, trivial, trivial, a30231, trivial⟩

theorem a30243 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0756.g30243 ⟨a30242, a30227, a30221, trivial⟩

theorem a30244 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0756.g30244 ⟨trivial, trivial, trivial, trivial⟩

theorem a30245 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0756.g30245 ⟨trivial, a30244, trivial⟩

theorem a30246 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0756.g30246 ⟨a30245, a30243, trivial⟩

theorem a30247 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0756.g30247 ⟨a30246, a30204, trivial⟩

theorem a30248 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0756.g30248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30249 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0756.g30249 ⟨trivial, a30248, trivial⟩

theorem a30250 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0756.g30250 ⟨trivial, trivial, trivial⟩

theorem a30251 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0756.g30251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30252 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0756.g30252 ⟨trivial, a30251, trivial⟩

theorem a30253 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0756.g30253 ⟨trivial, a30252, trivial, trivial⟩

theorem a30254 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0756.g30254 ⟨a30253, trivial⟩

theorem a30255 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0756.g30255 ⟨trivial, a30254, a30250, trivial⟩

theorem a30256 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0756.g30256 ⟨trivial, a30255, trivial⟩

theorem a30257 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0756.g30257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30258 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0756.g30258 ⟨trivial, trivial, trivial, trivial⟩

theorem a30259 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0756.g30259 ⟨trivial, trivial, trivial, trivial⟩

theorem a30260 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0756.g30260 ⟨trivial, a30259, trivial⟩

theorem a30261 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0756.g30261 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30262 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0756.g30262 ⟨a30261, a30260, a30258, a30257, trivial, trivial, trivial⟩

theorem a30263 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0756.g30263 ⟨a30262, a30256, a30249, trivial⟩

theorem a30264 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0756.g30264 ⟨a30263, trivial⟩

theorem a30265 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0756.g30265 ⟨trivial, trivial, trivial, trivial⟩

theorem a30266 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0756.g30266 ⟨trivial, trivial, trivial, trivial⟩

theorem a30267 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0756.g30267 ⟨trivial, a30266, trivial⟩

theorem a30268 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0756.g30268 ⟨trivial, a30267, trivial, a30265, trivial⟩

theorem a30269 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0756.g30269 ⟨trivial, trivial, a30268, trivial, trivial⟩

theorem a30270 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0756.g30270 ⟨trivial, trivial, trivial⟩

theorem a30271 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0756.g30271 ⟨trivial, a30270, trivial⟩

theorem a30272 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0756.g30272 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30273 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0756.g30273 ⟨a30272, trivial, trivial⟩

theorem a30274 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0756.g30274 ⟨trivial, a30273, trivial⟩

theorem a30275 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0756.g30275 ⟨trivial, a30274, trivial⟩

theorem a30276 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0756.g30276 ⟨trivial, a30275, trivial, a30271, trivial⟩

theorem a30277 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0756.g30277 ⟨trivial, trivial, trivial, trivial⟩

theorem a30278 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0756.g30278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30279 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0756.g30279 ⟨a30278, trivial, a30277, trivial⟩

theorem a30280 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0757.g30280 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30281 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30281 ⟨trivial, a30280, trivial⟩

theorem a30282 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0757.g30282 ⟨trivial, a30281, trivial, trivial, trivial, trivial, trivial⟩

theorem a30283 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0757.g30283 ⟨a30282, trivial, a30279, trivial⟩

theorem a30284 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0757.g30284 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30285 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0757.g30285 ⟨a30284, a30283, trivial⟩

theorem a30286 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30286 ⟨trivial, a30285, trivial⟩

theorem a30287 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0757.g30287 ⟨trivial, trivial, trivial, trivial⟩

theorem a30288 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0757.g30288 ⟨trivial, trivial, a30287, trivial⟩

theorem a30289 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0757.g30289 ⟨trivial, trivial, a30288, trivial⟩

theorem a30290 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0757.g30290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30291 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0757.g30291 ⟨trivial, trivial, trivial, a30290, trivial, trivial⟩

theorem a30292 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0757.g30292 ⟨trivial, trivial, trivial, trivial⟩

theorem a30293 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30293 ⟨trivial, a30292, trivial⟩

theorem a30294 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0757.g30294 ⟨trivial, a30293, trivial, trivial, trivial⟩

theorem a30295 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0757.g30295 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30296 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0757.g30296 ⟨trivial, trivial, a30295, trivial⟩

theorem a30297 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0757.g30297 ⟨trivial, trivial, trivial, trivial⟩

theorem a30298 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30298 ⟨trivial, a30297, trivial⟩

theorem a30299 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0757.g30299 ⟨trivial, a30298, a30296, trivial⟩

theorem a30300 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30300 ⟨trivial, a30299, trivial⟩

theorem a30301 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0757.g30301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30302 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 38 Block0757.g30302 ⟨a30301, a30300, trivial, a30294, a30291, trivial, trivial, a30289, trivial⟩

theorem a30303 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0757.g30303 ⟨a30302, a30286, a30276, a30269, trivial, trivial⟩

theorem a30304 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0757.g30304 ⟨a30303, a30264, trivial⟩

theorem a30305 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0757.g30305 ⟨trivial, trivial, trivial⟩

theorem a30306 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30306 ⟨trivial, a30305, trivial⟩

theorem a30307 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0757.g30307 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30308 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0757.g30308 ⟨a30307, trivial, trivial⟩

theorem a30309 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30309 ⟨trivial, a30308, trivial⟩

theorem a30310 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0757.g30310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30311 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0757.g30311 ⟨a30310, trivial, trivial⟩

theorem a30312 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30312 ⟨trivial, a30311, trivial⟩

theorem a30313 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30313 ⟨trivial, a30312, trivial⟩

theorem a30314 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0757.g30314 ⟨trivial, a30313, trivial, a30309, trivial⟩

theorem a30315 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0757.g30315 ⟨trivial, trivial, trivial⟩

theorem a30316 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30316 ⟨trivial, a30315, trivial⟩

theorem a30317 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0757.g30317 ⟨trivial, a30316, trivial⟩

theorem a30318 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0757.g30318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30319 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0757.g30319 ⟨a30318, a30317, a30314, a30306, trivial⟩

theorem a30320 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0758.g30320 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30321 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0758.g30321 ⟨trivial, trivial, a30320, trivial, trivial⟩

theorem a30322 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0758.g30322 ⟨a30321, trivial, trivial⟩

theorem a30323 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0758.g30323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30324 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0758.g30324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30325 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0758.g30325 ⟨trivial, trivial, a30324, trivial⟩

theorem a30326 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0758.g30326 ⟨trivial, a30325, trivial⟩

theorem a30327 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0758.g30327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30328 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0758.g30328 ⟨a30327, a30326, a30323, trivial, trivial, trivial⟩

theorem a30329 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0758.g30329 ⟨a30328, a30322, trivial⟩

theorem a30330 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0758.g30330 ⟨trivial, trivial, trivial, trivial⟩

theorem a30331 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0758.g30331 ⟨trivial, a30330, trivial⟩

theorem a30332 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0758.g30332 ⟨trivial, trivial, trivial, trivial⟩

theorem a30333 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0758.g30333 ⟨trivial, trivial, a30332, trivial⟩

theorem a30334 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0758.g30334 ⟨trivial, a30333, trivial⟩

theorem a30335 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 10 1023 Block0758.g30335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30336 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0758.g30336 ⟨a30335, a30334, trivial, trivial, trivial, trivial, a30331, trivial⟩

theorem a30337 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0758.g30337 ⟨a30336, a30329, trivial⟩

theorem a30338 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0758.g30338 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30339 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0758.g30339 ⟨trivial, trivial, trivial⟩

theorem a30340 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0758.g30340 ⟨trivial, trivial, a30339, trivial⟩

theorem a30341 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 3, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0758.g30341 ⟨trivial, trivial, trivial⟩

theorem a30342 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 3, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0758.g30342 ⟨trivial, trivial, a30341, trivial⟩

theorem a30343 : GoodAt (mkPar 11 4) tab11 [2, 1, 3, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0758.g30343 ⟨trivial, a30342, trivial⟩

theorem a30344 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0758.g30344 ⟨trivial, a30343, trivial, a30340, trivial⟩

theorem a30345 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0758.g30345 ⟨trivial, trivial, trivial, trivial⟩

theorem a30346 : GoodAt (mkPar 11 4) tab11 [3, 3, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0758.g30346 ⟨trivial, a30345, trivial⟩

theorem a30347 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 21 Block0758.g30347 ⟨trivial, a30346, trivial, a30344, trivial, trivial⟩

theorem a30348 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0758.g30348 ⟨trivial, trivial, trivial⟩

theorem a30349 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0758.g30349 ⟨trivial, trivial, trivial⟩

theorem a30350 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0758.g30350 ⟨trivial, a30349, trivial⟩

theorem a30351 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0758.g30351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30352 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0758.g30352 ⟨a30351, a30350, a30348, trivial⟩

theorem a30353 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0758.g30353 ⟨trivial, trivial, trivial⟩

theorem a30354 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0758.g30354 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30355 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0758.g30355 ⟨a30354, trivial, trivial⟩

theorem a30356 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0758.g30356 ⟨trivial, trivial, trivial⟩

theorem a30357 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0758.g30357 ⟨trivial, a30356, trivial⟩

theorem a30358 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0758.g30358 ⟨trivial, a30357, trivial⟩

theorem a30359 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0758.g30359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30360 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0759.g30360 ⟨a30359, a30358, a30355, trivial⟩

theorem a30361 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0759.g30361 ⟨trivial, a30360, trivial⟩

theorem a30362 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0759.g30362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30363 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0759.g30363 ⟨a30362, a30361, a30353, a30352, trivial⟩

theorem a30364 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0759.g30364 ⟨trivial, trivial, trivial⟩

theorem a30365 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0759.g30365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30366 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0759.g30366 ⟨a30365, a30364, trivial⟩

theorem a30367 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0759.g30367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30368 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0759.g30368 ⟨trivial, trivial, trivial, trivial⟩

theorem a30369 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0759.g30369 ⟨trivial, a30368, trivial⟩

theorem a30370 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0759.g30370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30371 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0759.g30371 ⟨a30370, a30369, a30367, trivial, trivial, trivial⟩

theorem a30372 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0759.g30372 ⟨a30371, a30366, trivial⟩

theorem a30373 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0759.g30373 ⟨trivial, trivial, trivial, trivial⟩

theorem a30374 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0759.g30374 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30375 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0759.g30375 ⟨a30374, trivial, a30373, trivial⟩

theorem a30376 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0759.g30376 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30377 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0759.g30377 ⟨a30376, a30375, trivial⟩

theorem a30378 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0759.g30378 ⟨trivial, a30377, trivial⟩

theorem a30379 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0759.g30379 ⟨trivial, trivial, trivial, trivial⟩

theorem a30380 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0759.g30380 ⟨trivial, a30379, trivial⟩

theorem a30381 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0759.g30381 ⟨trivial, trivial, trivial, trivial⟩

theorem a30382 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0759.g30382 ⟨trivial, trivial, a30381, trivial⟩

theorem a30383 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0759.g30383 ⟨trivial, a30382, trivial⟩

theorem a30384 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0759.g30384 ⟨trivial, a30383, trivial, trivial, trivial, trivial, a30380, trivial⟩

theorem a30385 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0759.g30385 ⟨a30384, a30378, a30372, trivial⟩

theorem a30386 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0759.g30386 ⟨trivial, a30385, trivial⟩

theorem a30387 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0759.g30387 ⟨trivial, trivial, trivial⟩

theorem a30388 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0759.g30388 ⟨trivial, trivial, trivial, trivial⟩

theorem a30389 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0759.g30389 ⟨trivial, a30388, trivial⟩

theorem a30390 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0759.g30390 ⟨trivial, a30389, trivial⟩

theorem a30391 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0759.g30391 ⟨trivial, a30390, a30387, trivial⟩

theorem a30392 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0759.g30392 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30393 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0759.g30393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30394 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 5, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0759.g30394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30395 : GoodAt (mkPar 11 4) tab11 [2, 1, 5, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0759.g30395 ⟨trivial, a30394, trivial⟩

theorem a30396 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0759.g30396 ⟨trivial, a30395, trivial, a30393, trivial⟩

theorem a30397 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0759.g30397 ⟨trivial, trivial, trivial, a30396, trivial, trivial⟩

theorem a30398 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0759.g30398 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30399 : GoodAt (mkPar 11 4) tab11 [0, 2, 6, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0759.g30399 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
