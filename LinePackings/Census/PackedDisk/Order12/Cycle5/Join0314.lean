module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1256
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1257
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1258
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1259
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0313

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a50240 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1256.g50240 ⟨trivial, trivial, trivial, trivial⟩

theorem a50241 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50241 ⟨trivial, a50240, trivial⟩

theorem a50242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1256.g50242 ⟨trivial, trivial, a50241, trivial⟩

theorem a50243 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1256.g50243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1256.g50244 ⟨a50243, trivial, trivial, trivial⟩

theorem a50245 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50245 ⟨trivial, a50244, trivial⟩

theorem a50246 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50246 ⟨trivial, a50245, trivial⟩

theorem a50247 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50247 ⟨trivial, a50246, trivial⟩

theorem a50248 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1256.g50248 ⟨trivial, trivial, trivial, trivial⟩

theorem a50249 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50249 ⟨trivial, a50248, trivial⟩

theorem a50250 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50250 ⟨trivial, a50249, trivial⟩

theorem a50251 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50251 ⟨trivial, a50250, trivial⟩

theorem a50252 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1256.g50252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50253 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 95 Block1256.g50253 ⟨a50252, trivial, a50251, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50254 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1256.g50254 ⟨a50253, a50247, trivial, trivial, a50242, trivial⟩

theorem a50255 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1256.g50255 ⟨a50254, a50239, trivial⟩

theorem a50256 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50256 ⟨trivial, a50255, trivial⟩

theorem a50257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1256.g50257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50258 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1256.g50258 ⟨a50257, trivial, trivial⟩

theorem a50259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50259 ⟨trivial, a50258, trivial⟩

theorem a50260 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50260 ⟨trivial, a50259, trivial⟩

theorem a50261 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1256.g50261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50262 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1256.g50262 ⟨a50261, a50260, trivial⟩

theorem a50263 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1256.g50263 ⟨trivial, trivial, trivial⟩

theorem a50264 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50264 ⟨trivial, a50263, trivial⟩

theorem a50265 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1256.g50265 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50266 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1256.g50266 ⟨a50265, trivial, trivial, trivial⟩

theorem a50267 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50267 ⟨trivial, a50266, trivial⟩

theorem a50268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50268 ⟨trivial, a50267, trivial⟩

theorem a50269 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50269 ⟨trivial, a50268, trivial⟩

theorem a50270 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1256.g50270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50271 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1256.g50271 ⟨a50270, a50269, a50264, trivial⟩

theorem a50272 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50272 ⟨trivial, a50271, trivial⟩

theorem a50273 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1256.g50273 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50274 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1256.g50274 ⟨trivial, a50273, trivial⟩

theorem a50275 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1256.g50275 ⟨trivial, a50274, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50276 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1256.g50276 ⟨a50275, a50272, trivial, trivial, trivial, a50262, trivial⟩

theorem a50277 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1256.g50277 ⟨a50276, a50256, a50221, trivial⟩

theorem a50278 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1256.g50278 ⟨trivial, trivial, trivial⟩

theorem a50279 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1256.g50279 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50280 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1257.g50280 ⟨a50279, a50278, trivial⟩

theorem a50281 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1257.g50281 ⟨trivial, trivial, a50280, trivial⟩

theorem a50282 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1257.g50282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50283 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1257.g50283 ⟨a50282, trivial, trivial⟩

theorem a50284 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1257.g50284 ⟨a50283, trivial⟩

theorem a50285 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1257.g50285 ⟨trivial, a50284, trivial⟩

theorem a50286 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1257.g50286 ⟨trivial, trivial, trivial⟩

theorem a50287 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1257.g50287 ⟨trivial, trivial, trivial⟩

theorem a50288 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1257.g50288 ⟨trivial, a50287, trivial⟩

theorem a50289 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1257.g50289 ⟨trivial, trivial, trivial, trivial⟩

theorem a50290 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1257.g50290 ⟨trivial, trivial, a50289, trivial, trivial, trivial, trivial, trivial⟩

theorem a50291 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1257.g50291 ⟨a50290, a50288, trivial, trivial, a50286, trivial⟩

theorem a50292 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1257.g50292 ⟨a50291, a50285, trivial⟩

theorem a50293 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1257.g50293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50294 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1257.g50294 ⟨a50293, trivial, trivial, trivial⟩

theorem a50295 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1257.g50295 ⟨a50294, trivial, trivial⟩

theorem a50296 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1257.g50296 ⟨trivial, a50295, trivial⟩

theorem a50297 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1257.g50297 ⟨trivial, trivial, trivial, trivial⟩

theorem a50298 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1257.g50298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50299 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1257.g50299 ⟨a50298, trivial, trivial, trivial, a50297, trivial⟩

theorem a50300 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1257.g50300 ⟨a50299, a50296, trivial⟩

theorem a50301 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1257.g50301 ⟨trivial, a50300, trivial⟩

theorem a50302 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1257.g50302 ⟨trivial, trivial, trivial, trivial⟩

theorem a50303 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1257.g50303 ⟨trivial, trivial, trivial⟩

theorem a50304 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1257.g50304 ⟨trivial, a50303, trivial⟩

theorem a50305 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1257.g50305 ⟨trivial, a50304, trivial, trivial⟩

theorem a50306 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1257.g50306 ⟨trivial, trivial, trivial, trivial⟩

theorem a50307 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1257.g50307 ⟨trivial, a50306, trivial⟩

theorem a50308 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1257.g50308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50309 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1257.g50309 ⟨a50308, a50307, a50305, trivial, trivial, a50302, trivial⟩

theorem a50310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1257.g50310 ⟨a50309, a50301, a50292, trivial⟩

theorem a50311 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1257.g50311 ⟨trivial, a50310, trivial⟩

theorem a50312 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1257.g50312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50313 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1257.g50313 ⟨a50312, trivial, trivial⟩

theorem a50314 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1257.g50314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50315 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1257.g50315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50316 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1257.g50316 ⟨a50315, trivial, trivial⟩

theorem a50317 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1257.g50317 ⟨trivial, a50316, trivial⟩

theorem a50318 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1257.g50318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50319 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1257.g50319 ⟨a50318, a50317, a50314, a50313, trivial⟩

theorem a50320 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1258.g50320 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50321 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1258.g50321 ⟨trivial, trivial, trivial, trivial⟩

theorem a50322 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1258.g50322 ⟨trivial, trivial, a50321, trivial⟩

theorem a50323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1258.g50323 ⟨trivial, trivial, trivial, trivial⟩

theorem a50324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50324 ⟨trivial, a50323, trivial⟩

theorem a50325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50325 ⟨trivial, a50324, trivial⟩

theorem a50326 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50326 ⟨trivial, a50325, trivial⟩

theorem a50327 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1258.g50327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50328 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1258.g50328 ⟨a50327, a50326, trivial, trivial⟩

theorem a50329 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1258.g50329 ⟨trivial, trivial, trivial⟩

theorem a50330 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50330 ⟨trivial, a50329, trivial⟩

theorem a50331 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1258.g50331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50332 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1258.g50332 ⟨a50331, a50330, trivial, trivial⟩

theorem a50333 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50333 ⟨trivial, a50332, trivial⟩

theorem a50334 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1258.g50334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50335 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50335 ⟨trivial, a50334, trivial⟩

theorem a50336 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1258.g50336 ⟨trivial, a50335, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50337 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1258.g50337 ⟨a50336, a50333, trivial, a50328, trivial⟩

theorem a50338 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50338 ⟨trivial, a50337, trivial⟩

theorem a50339 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1258.g50339 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50340 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1258.g50340 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50341 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1258.g50341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50342 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1258.g50342 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50343 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50343 ⟨trivial, a50342, trivial⟩

theorem a50344 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1258.g50344 ⟨trivial, a50343, trivial, trivial, a50341, trivial⟩

theorem a50345 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50345 ⟨trivial, a50344, trivial⟩

theorem a50346 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1258.g50346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50347 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 10 222 Block1258.g50347 ⟨a50346, a50345, trivial, trivial, a50340, trivial, trivial, trivial, trivial, a50339, trivial⟩

theorem a50348 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block1258.g50348 ⟨a50347, a50338, a50322, trivial, a50320, trivial, trivial, a50319, trivial⟩

theorem a50349 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1258.g50349 ⟨a50348, a50311, a50281, a50277, trivial⟩

theorem a50350 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1258.g50350 ⟨trivial, trivial, trivial⟩

theorem a50351 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1258.g50351 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50352 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1258.g50352 ⟨a50351, a50350, trivial⟩

theorem a50353 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1258.g50353 ⟨trivial, trivial, a50352, trivial⟩

theorem a50354 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1258.g50354 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50355 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1258.g50355 ⟨a50354, trivial, trivial⟩

theorem a50356 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1258.g50356 ⟨trivial, a50355, trivial⟩

theorem a50357 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1258.g50357 ⟨trivial, a50356, a50353, trivial⟩

theorem a50358 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1258.g50358 ⟨trivial, trivial, trivial, trivial⟩

theorem a50359 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1258.g50359 ⟨a50358, trivial, trivial⟩

theorem a50360 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1259.g50360 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50361 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1259.g50361 ⟨a50360, a50359, trivial⟩

theorem a50362 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1259.g50362 ⟨trivial, trivial, trivial⟩

theorem a50363 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1259.g50363 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50364 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1259.g50364 ⟨a50363, a50362, trivial⟩

theorem a50365 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1259.g50365 ⟨trivial, a50364, trivial⟩

theorem a50366 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1259.g50366 ⟨trivial, trivial, trivial, trivial⟩

theorem a50367 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1259.g50367 ⟨trivial, trivial, trivial, trivial⟩

theorem a50368 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1259.g50368 ⟨trivial, trivial, a50367, trivial⟩

theorem a50369 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1259.g50369 ⟨trivial, a50368, trivial⟩

theorem a50370 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1259.g50370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50371 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1259.g50371 ⟨a50370, a50369, trivial, trivial, trivial, a50366, trivial⟩

theorem a50372 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1259.g50372 ⟨a50371, a50365, a50361, trivial⟩

theorem a50373 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1259.g50373 ⟨trivial, trivial, trivial, trivial⟩

theorem a50374 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1259.g50374 ⟨trivial, a50373, trivial⟩

theorem a50375 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1259.g50375 ⟨a50374, trivial⟩

theorem a50376 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1259.g50376 ⟨trivial, trivial, trivial, trivial⟩

theorem a50377 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1259.g50377 ⟨a50376, a50375, a50372, trivial⟩

theorem a50378 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1259.g50378 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50379 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1259.g50379 ⟨trivial, a50378, trivial⟩

theorem a50380 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1259.g50380 ⟨a50379, trivial⟩

theorem a50381 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1259.g50381 ⟨trivial, a50380, trivial, trivial, trivial⟩

theorem a50382 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1259.g50382 ⟨a50381, trivial⟩

theorem a50383 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1259.g50383 ⟨a50382, trivial⟩

theorem a50384 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1259.g50384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50385 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1259.g50385 ⟨a50384, trivial, trivial, trivial⟩

theorem a50386 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1259.g50386 ⟨trivial, a50385, trivial⟩

theorem a50387 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1259.g50387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50388 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1259.g50388 ⟨a50387, a50386, trivial⟩

theorem a50389 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1259.g50389 ⟨trivial, a50388, trivial⟩

theorem a50390 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1259.g50390 ⟨trivial, trivial, trivial, trivial⟩

theorem a50391 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1259.g50391 ⟨trivial, a50390, trivial⟩

theorem a50392 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1259.g50392 ⟨trivial, a50391, trivial, trivial, trivial, trivial, trivial⟩

theorem a50393 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1259.g50393 ⟨a50392, a50389, trivial, trivial, trivial⟩

theorem a50394 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1259.g50394 ⟨a50393, a50383, trivial⟩

theorem a50395 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1259.g50395 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50396 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1259.g50396 ⟨trivial, a50395, trivial⟩

theorem a50397 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1259.g50397 ⟨a50396, trivial⟩

theorem a50398 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1259.g50398 ⟨trivial, a50397, trivial⟩

theorem a50399 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1259.g50399 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
