module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1780
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1781
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1782
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1783
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0444

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a71200 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 367 Block1780.g71200 ⟨trivial, a71199, trivial, trivial, a71194, trivial, trivial, trivial, trivial, trivial⟩

theorem a71201 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1780.g71201 ⟨a71200, a71188, trivial, trivial, trivial, trivial, trivial, a71176, trivial⟩

theorem a71202 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1780.g71202 ⟨a71201, a71170, trivial, trivial, a71147, trivial⟩

theorem a71203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1780.g71203 ⟨a71202, a71125, trivial⟩

theorem a71204 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1780.g71204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71205 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1780.g71205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71206 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1780.g71206 ⟨trivial, a71205, trivial⟩

theorem a71207 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1780.g71207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71208 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1780.g71208 ⟨a71207, a71206, a71204, trivial⟩

theorem a71209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1780.g71209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71210 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1780.g71210 ⟨trivial, trivial, trivial, trivial, a71209, trivial⟩

theorem a71211 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1780.g71211 ⟨a71210, a71208, trivial⟩

theorem a71212 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1780.g71212 ⟨a71211, trivial⟩

theorem a71213 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1780.g71213 ⟨trivial, trivial, trivial, trivial⟩

theorem a71214 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1780.g71214 ⟨trivial, a71213, trivial⟩

theorem a71215 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1780.g71215 ⟨a71214, trivial⟩

theorem a71216 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1780.g71216 ⟨a71215, a71212, trivial, trivial, trivial⟩

theorem a71217 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1780.g71217 ⟨a71216, trivial, trivial⟩

theorem a71218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1780.g71218 ⟨a71217, trivial⟩

theorem a71219 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1780.g71219 ⟨trivial, trivial, trivial⟩

theorem a71220 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1780.g71220 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71221 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1780.g71221 ⟨a71220, a71219, trivial⟩

theorem a71222 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1780.g71222 ⟨trivial, a71221, trivial⟩

theorem a71223 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1780.g71223 ⟨trivial, trivial, trivial, trivial⟩

theorem a71224 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1780.g71224 ⟨trivial, a71223, trivial⟩

theorem a71225 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1780.g71225 ⟨trivial, a71224, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71226 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1780.g71226 ⟨a71225, a71222, trivial, trivial⟩

theorem a71227 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1780.g71227 ⟨trivial, a71226, trivial⟩

theorem a71228 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1780.g71228 ⟨trivial, trivial, trivial, trivial⟩

theorem a71229 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1780.g71229 ⟨trivial, a71228, trivial⟩

theorem a71230 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1780.g71230 ⟨trivial, a71229, trivial, trivial, trivial⟩

theorem a71231 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1780.g71231 ⟨a71230, trivial⟩

theorem a71232 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1780.g71232 ⟨trivial, a71231, trivial, trivial, trivial, trivial, trivial⟩

theorem a71233 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1780.g71233 ⟨a71232, a71227, trivial, trivial, trivial, trivial⟩

theorem a71234 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1780.g71234 ⟨a71233, trivial, trivial⟩

theorem a71235 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1780.g71235 ⟨a71234, a71218, trivial⟩

theorem a71236 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1780.g71236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71237 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1780.g71237 ⟨a71236, trivial, trivial, trivial, trivial, trivial⟩

theorem a71238 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1780.g71238 ⟨a71237, trivial, trivial⟩

theorem a71239 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1780.g71239 ⟨trivial, trivial, trivial, trivial⟩

theorem a71240 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1781.g71240 ⟨trivial, trivial, trivial, trivial, a71239, trivial⟩

theorem a71241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1781.g71241 ⟨a71240, a71238, trivial⟩

theorem a71242 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1781.g71242 ⟨trivial, trivial, trivial, trivial⟩

theorem a71243 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1781.g71243 ⟨trivial, trivial, trivial⟩

theorem a71244 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1781.g71244 ⟨trivial, trivial, trivial⟩

theorem a71245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71245 ⟨trivial, a71244, trivial⟩

theorem a71246 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71246 ⟨trivial, a71245, trivial⟩

theorem a71247 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1781.g71247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71248 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1781.g71248 ⟨a71247, a71246, trivial, trivial⟩

theorem a71249 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1781.g71249 ⟨trivial, trivial, trivial⟩

theorem a71250 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71250 ⟨trivial, a71249, trivial⟩

theorem a71251 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71251 ⟨trivial, a71250, trivial⟩

theorem a71252 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1781.g71252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71253 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1781.g71253 ⟨a71252, a71251, trivial, trivial⟩

theorem a71254 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71254 ⟨trivial, a71253, trivial⟩

theorem a71255 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1781.g71255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71256 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1781.g71256 ⟨a71255, a71254, a71248, trivial⟩

theorem a71257 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71257 ⟨trivial, a71256, trivial⟩

theorem a71258 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1781.g71258 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71259 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1781.g71259 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1781.g71260 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71261 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71261 ⟨trivial, a71260, trivial⟩

theorem a71262 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1781.g71262 ⟨trivial, a71261, trivial, a71259, trivial⟩

theorem a71263 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71263 ⟨trivial, a71262, trivial⟩

theorem a71264 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1781.g71264 ⟨trivial, a71263, trivial, trivial, trivial, trivial, a71258, trivial⟩

theorem a71265 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1781.g71265 ⟨a71264, a71257, a71243, trivial, trivial, a71242, trivial⟩

theorem a71266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1781.g71266 ⟨a71265, trivial, trivial, a71241, trivial⟩

theorem a71267 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1781.g71267 ⟨a71266, a71235, trivial⟩

theorem a71268 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1781.g71268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71269 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1781.g71269 ⟨a71268, trivial, trivial, trivial⟩

theorem a71270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1781.g71270 ⟨a71269, trivial, trivial⟩

theorem a71271 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1781.g71271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71272 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1781.g71272 ⟨a71271, a71270, trivial⟩

theorem a71273 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1781.g71273 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71274 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1781.g71274 ⟨a71273, trivial, trivial⟩

theorem a71275 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1781.g71275 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71276 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1781.g71276 ⟨a71275, a71274, trivial⟩

theorem a71277 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71277 ⟨trivial, a71276, trivial⟩

theorem a71278 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1781.g71278 ⟨trivial, trivial, trivial, trivial⟩

theorem a71279 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1781.g71279 ⟨trivial, a71278, trivial⟩

theorem a71280 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1782.g71280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71281 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1782.g71281 ⟨a71280, a71279, trivial, trivial, trivial, trivial, trivial⟩

theorem a71282 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1782.g71282 ⟨a71281, a71277, a71272, trivial⟩

theorem a71283 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1782.g71283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71284 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1782.g71284 ⟨a71283, trivial, trivial⟩

theorem a71285 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1782.g71285 ⟨trivial, trivial, trivial, trivial⟩

theorem a71286 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1782.g71286 ⟨trivial, a71285, trivial⟩

theorem a71287 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1782.g71287 ⟨trivial, a71286, trivial, trivial, trivial⟩

theorem a71288 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1782.g71288 ⟨a71287, a71284, trivial⟩

theorem a71289 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1782.g71289 ⟨trivial, trivial, trivial, trivial⟩

theorem a71290 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1782.g71290 ⟨trivial, trivial, trivial, trivial⟩

theorem a71291 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1782.g71291 ⟨trivial, a71290, trivial⟩

theorem a71292 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1782.g71292 ⟨trivial, a71291, a71289, trivial⟩

theorem a71293 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1782.g71293 ⟨trivial, a71292, trivial⟩

theorem a71294 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1782.g71294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71295 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1782.g71295 ⟨a71294, a71293, trivial, trivial, trivial, trivial⟩

theorem a71296 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1782.g71296 ⟨a71295, a71288, trivial⟩

theorem a71297 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1782.g71297 ⟨trivial, a71296, trivial⟩

theorem a71298 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1782.g71298 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71299 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1782.g71299 ⟨trivial, trivial, trivial, trivial⟩

theorem a71300 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1782.g71300 ⟨trivial, a71299, trivial⟩

theorem a71301 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1782.g71301 ⟨trivial, a71300, trivial, trivial⟩

theorem a71302 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1782.g71302 ⟨trivial, a71301, trivial⟩

theorem a71303 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1782.g71303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71304 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1782.g71304 ⟨trivial, a71303, trivial⟩

theorem a71305 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1782.g71305 ⟨trivial, a71304, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71306 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1782.g71306 ⟨a71305, a71302, trivial, trivial, trivial, trivial, a71298, trivial⟩

theorem a71307 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1782.g71307 ⟨a71306, a71297, trivial, trivial, a71282, trivial⟩

theorem a71308 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1782.g71308 ⟨a71307, a71267, trivial⟩

theorem a71309 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1782.g71309 ⟨trivial, trivial, trivial⟩

theorem a71310 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1782.g71310 ⟨trivial, a71309, trivial⟩

theorem a71311 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1782.g71311 ⟨trivial, a71310, trivial⟩

theorem a71312 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1782.g71312 ⟨a71311, a71308, trivial⟩

theorem a71313 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1782.g71313 ⟨trivial, trivial, trivial, trivial⟩

theorem a71314 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1782.g71314 ⟨a71313, trivial⟩

theorem a71315 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1782.g71315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71316 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1782.g71316 ⟨trivial, trivial, a71315, trivial⟩

theorem a71317 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1782.g71317 ⟨a71316, trivial⟩

theorem a71318 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block1782.g71318 ⟨trivial, a71317, a71314, trivial, trivial, trivial⟩

theorem a71319 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1782.g71319 ⟨a71318, trivial, trivial⟩

theorem a71320 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1783.g71320 ⟨a71319, trivial⟩

theorem a71321 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1783.g71321 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1783.g71322 ⟨a71321, trivial, trivial⟩

theorem a71323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1783.g71323 ⟨a71322, a71320, trivial⟩

theorem a71324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1783.g71324 ⟨trivial, trivial, trivial⟩

theorem a71325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1783.g71325 ⟨trivial, a71324, trivial⟩

theorem a71326 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1783.g71326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71327 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1783.g71327 ⟨a71326, trivial, trivial⟩

theorem a71328 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1783.g71328 ⟨trivial, a71327, trivial⟩

theorem a71329 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1783.g71329 ⟨trivial, a71328, trivial⟩

theorem a71330 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1783.g71330 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71331 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1783.g71331 ⟨trivial, trivial, trivial, a71330, trivial⟩

theorem a71332 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1783.g71332 ⟨trivial, trivial, trivial, trivial⟩

theorem a71333 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1783.g71333 ⟨trivial, trivial, a71332, trivial⟩

theorem a71334 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1783.g71334 ⟨trivial, a71333, trivial⟩

theorem a71335 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1783.g71335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71336 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 23 Block1783.g71336 ⟨a71335, a71334, trivial, a71331, trivial, trivial, trivial, trivial⟩

theorem a71337 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1783.g71337 ⟨a71336, a71329, trivial, trivial, a71325, trivial⟩

theorem a71338 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1783.g71338 ⟨a71337, a71323, trivial⟩

theorem a71339 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1783.g71339 ⟨trivial, trivial, trivial⟩

theorem a71340 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1783.g71340 ⟨trivial, a71339, trivial, trivial, trivial⟩

theorem a71341 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1783.g71341 ⟨a71340, trivial⟩

theorem a71342 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1783.g71342 ⟨trivial, a71341, trivial⟩

theorem a71343 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1783.g71343 ⟨trivial, trivial, trivial, trivial⟩

theorem a71344 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1783.g71344 ⟨trivial, a71343, trivial⟩

theorem a71345 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 79 Block1783.g71345 ⟨trivial, a71344, a71342, trivial, trivial, trivial, trivial, trivial⟩

theorem a71346 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1783.g71346 ⟨a71345, trivial, trivial, trivial⟩

theorem a71347 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1783.g71347 ⟨a71346, trivial, trivial⟩

theorem a71348 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1783.g71348 ⟨trivial, a71347, trivial⟩

theorem a71349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1783.g71349 ⟨trivial, trivial, trivial, trivial⟩

theorem a71350 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1783.g71350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71351 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1783.g71351 ⟨a71350, trivial, trivial⟩

theorem a71352 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1783.g71352 ⟨trivial, a71351, trivial⟩

theorem a71353 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1783.g71353 ⟨trivial, a71352, trivial⟩

theorem a71354 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1783.g71354 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71355 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1783.g71355 ⟨trivial, trivial, trivial, trivial⟩

theorem a71356 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1783.g71356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71357 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 110 Block1783.g71357 ⟨a71356, trivial, trivial, a71355, trivial, trivial, trivial, a71354, trivial⟩

theorem a71358 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1783.g71358 ⟨a71357, a71353, trivial, trivial, a71349, trivial⟩

theorem a71359 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1783.g71359 ⟨a71358, a71348, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
