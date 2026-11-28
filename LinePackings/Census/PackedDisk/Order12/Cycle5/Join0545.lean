module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2180
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2181
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2182
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2183
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0544

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a87200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2180.g87200 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87201 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2180.g87201 ⟨trivial, trivial, trivial, trivial⟩

theorem a87202 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2180.g87202 ⟨trivial, a87201, trivial⟩

theorem a87203 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2180.g87203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87204 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2180.g87204 ⟨a87203, a87202, trivial, trivial, trivial, a87200, trivial⟩

theorem a87205 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2180.g87205 ⟨a87204, a87199, trivial⟩

theorem a87206 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2180.g87206 ⟨trivial, a87205, trivial⟩

theorem a87207 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2180.g87207 ⟨trivial, trivial, trivial, trivial⟩

theorem a87208 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2180.g87208 ⟨trivial, a87207, trivial⟩

theorem a87209 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2180.g87209 ⟨trivial, trivial, trivial, trivial⟩

theorem a87210 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2180.g87210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87211 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2180.g87211 ⟨a87210, trivial, a87209, trivial⟩

theorem a87212 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2180.g87212 ⟨trivial, a87211, trivial⟩

theorem a87213 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2180.g87213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87214 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2180.g87214 ⟨a87213, a87212, trivial, trivial, trivial, trivial, a87208, trivial⟩

theorem a87215 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2180.g87215 ⟨a87214, a87206, a87195, a87191, trivial, trivial⟩

theorem a87216 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2180.g87216 ⟨a87215, trivial, trivial⟩

theorem a87217 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2180.g87217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87218 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2180.g87218 ⟨a87217, trivial, trivial⟩

theorem a87219 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2180.g87219 ⟨trivial, trivial, trivial, trivial⟩

theorem a87220 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2180.g87220 ⟨trivial, a87219, trivial⟩

theorem a87221 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2180.g87221 ⟨trivial, a87220, trivial, trivial, trivial⟩

theorem a87222 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2180.g87222 ⟨trivial, a87221, trivial⟩

theorem a87223 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2180.g87223 ⟨trivial, a87222, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87224 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2180.g87224 ⟨a87223, trivial, trivial, a87218, trivial⟩

theorem a87225 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2180.g87225 ⟨a87224, a87216, trivial⟩

theorem a87226 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2180.g87226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87227 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2180.g87227 ⟨a87226, trivial, trivial⟩

theorem a87228 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2180.g87228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87229 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2180.g87229 ⟨a87228, trivial, trivial⟩

theorem a87230 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2180.g87230 ⟨trivial, a87229, trivial⟩

theorem a87231 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2180.g87231 ⟨trivial, a87230, a87227, trivial⟩

theorem a87232 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2180.g87232 ⟨trivial, trivial, trivial, trivial⟩

theorem a87233 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2180.g87233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2180.g87234 ⟨a87233, a87232, trivial⟩

theorem a87235 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2180.g87235 ⟨trivial, a87234, trivial⟩

theorem a87236 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2180.g87236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87237 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2180.g87237 ⟨a87236, a87235, trivial, trivial⟩

theorem a87238 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2180.g87238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87239 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2180.g87239 ⟨a87238, a87237, trivial⟩

theorem a87240 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87240 ⟨trivial, a87239, trivial⟩

theorem a87241 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2181.g87241 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87242 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2181.g87242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87243 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2181.g87243 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87244 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87244 ⟨trivial, a87243, trivial⟩

theorem a87245 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2181.g87245 ⟨trivial, a87244, a87242, trivial⟩

theorem a87246 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87246 ⟨trivial, a87245, trivial⟩

theorem a87247 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2181.g87247 ⟨trivial, a87246, trivial, trivial, trivial, trivial, trivial, a87241, trivial⟩

theorem a87248 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2181.g87248 ⟨a87247, a87240, trivial, trivial, a87231, trivial⟩

theorem a87249 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2181.g87249 ⟨a87248, a87225, trivial⟩

theorem a87250 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2181.g87250 ⟨trivial, trivial, trivial⟩

theorem a87251 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87251 ⟨trivial, a87250, trivial⟩

theorem a87252 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2181.g87252 ⟨a87251, a87249, trivial⟩

theorem a87253 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2181.g87253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87254 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2181.g87254 ⟨trivial, trivial, trivial, trivial⟩

theorem a87255 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2181.g87255 ⟨trivial, trivial, a87254, trivial⟩

theorem a87256 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87256 ⟨trivial, a87255, trivial⟩

theorem a87257 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87257 ⟨trivial, a87256, trivial⟩

theorem a87258 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2181.g87258 ⟨trivial, a87257, a87253, trivial, trivial, trivial⟩

theorem a87259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2181.g87259 ⟨a87258, trivial, trivial⟩

theorem a87260 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2181.g87260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87261 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2181.g87261 ⟨a87260, trivial, trivial⟩

theorem a87262 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87262 ⟨trivial, a87261, trivial⟩

theorem a87263 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2181.g87263 ⟨trivial, trivial, trivial, trivial⟩

theorem a87264 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87264 ⟨trivial, a87263, trivial⟩

theorem a87265 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2181.g87265 ⟨trivial, a87264, trivial, trivial, trivial, trivial, trivial⟩

theorem a87266 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2181.g87266 ⟨a87265, a87262, a87259, trivial⟩

theorem a87267 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2181.g87267 ⟨trivial, trivial, trivial, trivial⟩

theorem a87268 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2181.g87268 ⟨trivial, trivial, a87267, trivial, trivial, trivial, trivial, trivial⟩

theorem a87269 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2181.g87269 ⟨a87268, trivial, trivial⟩

theorem a87270 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2181.g87270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87271 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2181.g87271 ⟨a87270, trivial, trivial⟩

theorem a87272 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87272 ⟨trivial, a87271, trivial⟩

theorem a87273 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2181.g87273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87274 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2181.g87274 ⟨a87273, a87272, a87269, trivial⟩

theorem a87275 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87275 ⟨trivial, a87274, trivial⟩

theorem a87276 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2181.g87276 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87277 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2181.g87277 ⟨trivial, trivial, trivial, trivial⟩

theorem a87278 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2181.g87278 ⟨trivial, a87277, trivial⟩

theorem a87279 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2181.g87279 ⟨trivial, a87278, trivial, trivial, trivial⟩

theorem a87280 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87280 ⟨trivial, a87279, trivial⟩

theorem a87281 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2182.g87281 ⟨trivial, a87280, trivial, trivial, trivial, trivial, a87276, trivial⟩

theorem a87282 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2182.g87282 ⟨a87281, a87275, trivial, a87266, trivial⟩

theorem a87283 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2182.g87283 ⟨trivial, trivial, trivial, trivial⟩

theorem a87284 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2182.g87284 ⟨a87283, trivial⟩

theorem a87285 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2182.g87285 ⟨trivial, trivial, trivial, trivial⟩

theorem a87286 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87286 ⟨trivial, a87285, trivial⟩

theorem a87287 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2182.g87287 ⟨trivial, a87286, trivial, trivial⟩

theorem a87288 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2182.g87288 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87289 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2182.g87289 ⟨a87288, a87287, trivial⟩

theorem a87290 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2182.g87290 ⟨trivial, trivial, a87289, trivial⟩

theorem a87291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2182.g87291 ⟨trivial, trivial, trivial, trivial⟩

theorem a87292 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87292 ⟨trivial, a87291, trivial⟩

theorem a87293 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2182.g87293 ⟨trivial, a87292, trivial, trivial⟩

theorem a87294 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2182.g87294 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87295 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2182.g87295 ⟨a87294, a87293, trivial⟩

theorem a87296 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87296 ⟨trivial, a87295, trivial⟩

theorem a87297 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2182.g87297 ⟨trivial, a87296, a87290, trivial⟩

theorem a87298 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2182.g87298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87299 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2182.g87299 ⟨a87298, trivial, trivial⟩

theorem a87300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87300 ⟨trivial, a87299, trivial⟩

theorem a87301 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2182.g87301 ⟨trivial, a87300, trivial, trivial⟩

theorem a87302 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2182.g87302 ⟨trivial, trivial, trivial, trivial⟩

theorem a87303 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87303 ⟨trivial, a87302, trivial⟩

theorem a87304 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2182.g87304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87305 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2182.g87305 ⟨a87304, a87303, a87301, trivial⟩

theorem a87306 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2182.g87306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87307 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2182.g87307 ⟨a87306, trivial, trivial, trivial⟩

theorem a87308 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2182.g87308 ⟨trivial, trivial, trivial, trivial⟩

theorem a87309 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2182.g87309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87310 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2182.g87310 ⟨a87309, a87308, trivial⟩

theorem a87311 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87311 ⟨trivial, a87310, trivial⟩

theorem a87312 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87312 ⟨trivial, a87311, trivial⟩

theorem a87313 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2182.g87313 ⟨trivial, trivial, trivial, trivial⟩

theorem a87314 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87314 ⟨trivial, a87313, trivial⟩

theorem a87315 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87315 ⟨trivial, a87314, trivial⟩

theorem a87316 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2182.g87316 ⟨trivial, trivial, a87315, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87317 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2182.g87317 ⟨a87316, a87312, trivial, trivial⟩

theorem a87318 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2182.g87318 ⟨trivial, a87317, trivial⟩

theorem a87319 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2182.g87319 ⟨trivial, trivial, trivial, trivial⟩

theorem a87320 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2183.g87320 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87321 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87321 ⟨trivial, a87320, trivial⟩

theorem a87322 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2183.g87322 ⟨trivial, a87321, trivial, trivial, trivial, a87319, trivial⟩

theorem a87323 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2183.g87323 ⟨a87322, a87318, a87307, trivial⟩

theorem a87324 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2183.g87324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87325 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2183.g87325 ⟨a87324, trivial, trivial⟩

theorem a87326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87326 ⟨trivial, a87325, trivial⟩

theorem a87327 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87327 ⟨trivial, a87326, trivial⟩

theorem a87328 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2183.g87328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87329 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2183.g87329 ⟨a87328, a87327, trivial, trivial⟩

theorem a87330 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2183.g87330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87331 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2183.g87331 ⟨a87330, trivial, trivial⟩

theorem a87332 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87332 ⟨trivial, a87331, trivial⟩

theorem a87333 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87333 ⟨trivial, a87332, trivial⟩

theorem a87334 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2183.g87334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87335 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2183.g87335 ⟨a87334, a87333, trivial, trivial⟩

theorem a87336 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87336 ⟨trivial, a87335, trivial⟩

theorem a87337 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2183.g87337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87338 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2183.g87338 ⟨trivial, trivial, trivial, trivial, trivial, a87337, trivial⟩

theorem a87339 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2183.g87339 ⟨a87338, a87336, a87329, trivial⟩

theorem a87340 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87340 ⟨trivial, a87339, trivial⟩

theorem a87341 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2183.g87341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87342 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2183.g87342 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87343 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87343 ⟨trivial, a87342, trivial⟩

theorem a87344 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2183.g87344 ⟨trivial, a87343, trivial, trivial, trivial⟩

theorem a87345 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87345 ⟨trivial, a87344, trivial⟩

theorem a87346 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2183.g87346 ⟨trivial, a87345, trivial, trivial, trivial, a87341, trivial⟩

theorem a87347 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2183.g87347 ⟨a87346, a87340, a87323, trivial⟩

theorem a87348 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87348 ⟨trivial, a87347, trivial⟩

theorem a87349 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2183.g87349 ⟨trivial, trivial, trivial, trivial⟩

theorem a87350 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2183.g87350 ⟨trivial, trivial, a87349, trivial⟩

theorem a87351 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2183.g87351 ⟨a87350, a87348, a87305, trivial⟩

theorem a87352 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2183.g87352 ⟨trivial, trivial, trivial⟩

theorem a87353 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2183.g87353 ⟨trivial, a87352, trivial⟩

theorem a87354 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2183.g87354 ⟨trivial, a87353, trivial, trivial, trivial, trivial, trivial⟩

theorem a87355 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2183.g87355 ⟨a87354, trivial, trivial⟩

theorem a87356 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2183.g87356 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87357 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2183.g87357 ⟨a87356, a87355, trivial⟩

theorem a87358 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2183.g87358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87359 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2183.g87359 ⟨a87358, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
