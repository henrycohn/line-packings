module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2380
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2381
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2382
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2383
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0594

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a95200 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95200 ⟨trivial, a95199, trivial⟩

theorem a95201 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2380.g95201 ⟨trivial, a95200, trivial, trivial, trivial, trivial, trivial, a95198, trivial⟩

theorem a95202 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2380.g95202 ⟨a95201, a95197, trivial, trivial, trivial⟩

theorem a95203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2380.g95203 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95204 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2380.g95204 ⟨trivial, trivial, trivial, trivial, trivial, a95203, trivial⟩

theorem a95205 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2380.g95205 ⟨a95204, a95202, trivial⟩

theorem a95206 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95206 ⟨trivial, a95205, trivial⟩

theorem a95207 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2380.g95207 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95208 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2380.g95208 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95209 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95209 ⟨trivial, a95208, trivial⟩

theorem a95210 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2380.g95210 ⟨trivial, a95209, trivial, trivial, trivial, trivial⟩

theorem a95211 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2380.g95211 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95212 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95212 ⟨trivial, a95211, trivial⟩

theorem a95213 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2380.g95213 ⟨trivial, a95212, a95210, trivial⟩

theorem a95214 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95214 ⟨trivial, a95213, trivial⟩

theorem a95215 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2380.g95215 ⟨trivial, a95214, trivial, trivial, trivial, trivial, trivial, trivial, a95207, trivial⟩

theorem a95216 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2380.g95216 ⟨a95215, a95206, trivial, trivial, trivial, a95193, trivial⟩

theorem a95217 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2380.g95217 ⟨a95216, trivial, trivial⟩

theorem a95218 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95218 ⟨trivial, a95217, trivial⟩

theorem a95219 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2380.g95219 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95220 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95220 ⟨trivial, a95219, trivial⟩

theorem a95221 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95221 ⟨trivial, a95220, trivial⟩

theorem a95222 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2380.g95222 ⟨trivial, a95221, trivial, trivial, trivial, trivial, trivial⟩

theorem a95223 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2380.g95223 ⟨a95222, trivial, trivial⟩

theorem a95224 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2380.g95224 ⟨trivial, trivial, trivial⟩

theorem a95225 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95225 ⟨trivial, a95224, trivial⟩

theorem a95226 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2380.g95226 ⟨trivial, a95225, trivial, trivial⟩

theorem a95227 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2380.g95227 ⟨trivial, trivial, a95226, trivial⟩

theorem a95228 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2380.g95228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95229 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2380.g95229 ⟨trivial, trivial, trivial⟩

theorem a95230 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block2380.g95230 ⟨trivial, trivial, a95229, trivial, trivial, trivial, trivial, a95228, trivial⟩

theorem a95231 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2380.g95231 ⟨a95230, trivial, trivial, trivial⟩

theorem a95232 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2380.g95232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95233 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2380.g95233 ⟨trivial, trivial, trivial, trivial, trivial, a95232, trivial⟩

theorem a95234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2380.g95234 ⟨a95233, a95231, trivial⟩

theorem a95235 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95235 ⟨trivial, a95234, trivial⟩

theorem a95236 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2380.g95236 ⟨trivial, trivial, trivial⟩

theorem a95237 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2380.g95237 ⟨trivial, a95236, trivial, trivial, trivial⟩

theorem a95238 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2380.g95238 ⟨trivial, trivial, a95237, trivial⟩

theorem a95239 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2380.g95239 ⟨trivial, a95238, trivial⟩

theorem a95240 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2381.g95240 ⟨trivial, a95239, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95241 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2381.g95241 ⟨a95240, a95235, trivial, trivial⟩

theorem a95242 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95242 ⟨trivial, a95241, trivial⟩

theorem a95243 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2381.g95243 ⟨trivial, trivial, trivial, trivial⟩

theorem a95244 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2381.g95244 ⟨trivial, trivial, trivial, trivial⟩

theorem a95245 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95245 ⟨trivial, a95244, trivial⟩

theorem a95246 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2381.g95246 ⟨trivial, a95245, trivial, trivial, trivial⟩

theorem a95247 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2381.g95247 ⟨a95246, trivial⟩

theorem a95248 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2381.g95248 ⟨trivial, trivial, trivial, trivial⟩

theorem a95249 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2381.g95249 ⟨trivial, a95248, trivial, trivial, trivial⟩

theorem a95250 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2381.g95250 ⟨trivial, trivial, a95249, trivial⟩

theorem a95251 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95251 ⟨trivial, a95250, trivial⟩

theorem a95252 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2381.g95252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95253 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2381.g95253 ⟨a95252, a95251, trivial, trivial, trivial⟩

theorem a95254 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2381.g95254 ⟨a95253, trivial⟩

theorem a95255 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2381.g95255 ⟨trivial, a95254, a95247, trivial, trivial, a95243, trivial⟩

theorem a95256 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2381.g95256 ⟨a95255, a95242, a95227, trivial, a95223, trivial⟩

theorem a95257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2381.g95257 ⟨a95256, a95218, trivial, trivial⟩

theorem a95258 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2381.g95258 ⟨a95257, a95189, trivial⟩

theorem a95259 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2381.g95259 ⟨trivial, trivial, trivial⟩

theorem a95260 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95260 ⟨trivial, a95259, trivial⟩

theorem a95261 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95261 ⟨trivial, a95260, trivial⟩

theorem a95262 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2381.g95262 ⟨trivial, trivial, trivial⟩

theorem a95263 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95263 ⟨trivial, a95262, trivial⟩

theorem a95264 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95264 ⟨trivial, a95263, trivial⟩

theorem a95265 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95265 ⟨trivial, a95264, trivial⟩

theorem a95266 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2381.g95266 ⟨trivial, trivial, trivial, trivial, a95265, trivial⟩

theorem a95267 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2381.g95267 ⟨a95266, a95261, trivial, trivial⟩

theorem a95268 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2381.g95268 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95269 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95269 ⟨trivial, a95268, trivial⟩

theorem a95270 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95270 ⟨trivial, a95269, trivial⟩

theorem a95271 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95271 ⟨trivial, a95270, trivial⟩

theorem a95272 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2381.g95272 ⟨trivial, a95271, trivial⟩

theorem a95273 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2381.g95273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95274 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2381.g95274 ⟨a95273, a95272, trivial, trivial, trivial⟩

theorem a95275 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2381.g95275 ⟨a95274, a95267, trivial⟩

theorem a95276 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2381.g95276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95277 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2381.g95277 ⟨a95276, trivial, trivial, trivial, trivial⟩

theorem a95278 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2381.g95278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95279 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2381.g95279 ⟨a95278, trivial, a95277, trivial⟩

theorem a95280 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95280 ⟨trivial, a95279, trivial⟩

theorem a95281 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2382.g95281 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95282 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2382.g95282 ⟨a95281, a95280, trivial⟩

theorem a95283 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2382.g95283 ⟨trivial, trivial, trivial, trivial⟩

theorem a95284 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95284 ⟨trivial, a95283, trivial⟩

theorem a95285 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2382.g95285 ⟨trivial, trivial, trivial⟩

theorem a95286 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95286 ⟨trivial, a95285, trivial⟩

theorem a95287 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2382.g95287 ⟨trivial, a95286, trivial, trivial⟩

theorem a95288 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2382.g95288 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2382.g95289 ⟨trivial, trivial, trivial, a95288, trivial⟩

theorem a95290 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95290 ⟨trivial, a95289, trivial⟩

theorem a95291 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2382.g95291 ⟨trivial, trivial, a95290, trivial⟩

theorem a95292 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2382.g95292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95293 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2382.g95293 ⟨trivial, trivial, a95292, trivial⟩

theorem a95294 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95294 ⟨trivial, a95293, trivial⟩

theorem a95295 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95295 ⟨trivial, a95294, trivial⟩

theorem a95296 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2382.g95296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95297 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2382.g95297 ⟨a95296, a95295, trivial, trivial, trivial, trivial, trivial, a95291, trivial⟩

theorem a95298 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2382.g95298 ⟨a95297, a95287, a95284, trivial, trivial, a95282, trivial⟩

theorem a95299 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2382.g95299 ⟨a95298, a95275, trivial, trivial⟩

theorem a95300 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2382.g95300 ⟨trivial, trivial, trivial, trivial⟩

theorem a95301 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2382.g95301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95302 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2382.g95302 ⟨a95301, a95300, trivial⟩

theorem a95303 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2382.g95303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95304 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2382.g95304 ⟨a95303, trivial, trivial, trivial⟩

theorem a95305 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2382.g95305 ⟨trivial, trivial, a95304, trivial⟩

theorem a95306 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95306 ⟨trivial, a95305, trivial⟩

theorem a95307 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95307 ⟨trivial, a95306, trivial⟩

theorem a95308 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95308 ⟨trivial, a95307, trivial⟩

theorem a95309 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2382.g95309 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95310 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95310 ⟨trivial, a95309, trivial⟩

theorem a95311 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2382.g95311 ⟨trivial, trivial, a95310, trivial⟩

theorem a95312 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2382.g95312 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95313 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95313 ⟨trivial, a95312, trivial⟩

theorem a95314 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2382.g95314 ⟨trivial, trivial, a95313, trivial⟩

theorem a95315 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95315 ⟨trivial, a95314, trivial⟩

theorem a95316 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2382.g95316 ⟨trivial, a95315, trivial, trivial, trivial, trivial, trivial, a95311, trivial⟩

theorem a95317 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2382.g95317 ⟨a95316, a95308, a95302, trivial, trivial⟩

theorem a95318 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2382.g95318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95319 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2382.g95319 ⟨trivial, a95318, trivial⟩

theorem a95320 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2383.g95320 ⟨trivial, a95319, trivial, trivial⟩

theorem a95321 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95321 ⟨trivial, a95320, trivial⟩

theorem a95322 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2383.g95322 ⟨trivial, trivial, trivial, trivial⟩

theorem a95323 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2383.g95323 ⟨trivial, trivial, trivial, trivial⟩

theorem a95324 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95324 ⟨trivial, a95323, trivial⟩

theorem a95325 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95325 ⟨trivial, a95324, trivial⟩

theorem a95326 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2383.g95326 ⟨trivial, a95325, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95327 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2383.g95327 ⟨a95326, a95322, trivial, trivial⟩

theorem a95328 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95328 ⟨trivial, a95327, trivial⟩

theorem a95329 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2383.g95329 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95330 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95330 ⟨trivial, a95329, trivial⟩

theorem a95331 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2383.g95331 ⟨trivial, trivial, a95330, trivial⟩

theorem a95332 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95332 ⟨trivial, a95331, trivial⟩

theorem a95333 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2383.g95333 ⟨trivial, a95332, trivial, trivial, trivial, trivial⟩

theorem a95334 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2383.g95334 ⟨trivial, trivial, trivial⟩

theorem a95335 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95335 ⟨trivial, a95334, trivial⟩

theorem a95336 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95336 ⟨trivial, a95335, trivial⟩

theorem a95337 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2383.g95337 ⟨trivial, a95336, trivial, trivial, trivial⟩

theorem a95338 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95338 ⟨trivial, a95337, trivial⟩

theorem a95339 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2383.g95339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95340 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block2383.g95340 ⟨a95339, a95338, trivial, trivial, trivial, trivial, trivial, trivial, a95333, trivial⟩

theorem a95341 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2383.g95341 ⟨a95340, a95328, a95321, trivial, trivial, a95317, trivial⟩

theorem a95342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2383.g95342 ⟨a95341, a95299, trivial⟩

theorem a95343 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2383.g95343 ⟨trivial, trivial, trivial⟩

theorem a95344 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2383.g95344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95345 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2383.g95345 ⟨a95344, trivial, trivial, trivial⟩

theorem a95346 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2383.g95346 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95347 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2383.g95347 ⟨trivial, trivial, trivial, a95346, trivial⟩

theorem a95348 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2383.g95348 ⟨a95347, a95345, trivial⟩

theorem a95349 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2383.g95349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95350 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2383.g95350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95351 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2383.g95351 ⟨a95350, trivial, a95349, trivial⟩

theorem a95352 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2383.g95352 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95353 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2383.g95353 ⟨trivial, trivial, trivial, trivial, trivial, a95352, trivial⟩

theorem a95354 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2383.g95354 ⟨a95353, trivial, trivial, trivial, a95351, trivial⟩

theorem a95355 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2383.g95355 ⟨a95354, a95348, trivial⟩

theorem a95356 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95356 ⟨trivial, a95355, trivial⟩

theorem a95357 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2383.g95357 ⟨trivial, trivial, trivial, trivial⟩

theorem a95358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2383.g95358 ⟨trivial, trivial, a95357, trivial⟩

theorem a95359 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2383.g95359 ⟨trivial, a95358, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
