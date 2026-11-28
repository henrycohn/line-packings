module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1980
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1981
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1982
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1983
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0440
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0442
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0463
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0471
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0472
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0485
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0488
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0489
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0492
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0493
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0494

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a79200 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block1980.g79200 ⟨a79199, a79198, a79188, a79186, trivial, trivial, trivial, trivial, a79185, trivial⟩

theorem a79201 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block1980.g79201 ⟨a79200, a79174, a79100, a79094, trivial, a79092, trivial⟩

theorem a79202 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1980.g79202 ⟨trivial, trivial, trivial, trivial⟩

theorem a79203 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79203 ⟨trivial, a79202, trivial⟩

theorem a79204 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1980.g79204 ⟨trivial, a79203, trivial, trivial, trivial, trivial⟩

theorem a79205 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1980.g79205 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79206 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79206 ⟨trivial, a79205, trivial⟩

theorem a79207 : GoodAt (mkPar 12 5) tab12 [0, 1, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1980.g79207 ⟨trivial, a79206, trivial, trivial, trivial, a79204, trivial⟩

theorem a79208 : GoodAt (mkPar 12 5) tab12 [1, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79208 ⟨trivial, a79207, trivial⟩

theorem a79209 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1980.g79209 ⟨a79208, a79201, trivial⟩

theorem a79210 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1980.g79210 ⟨trivial, trivial, trivial, trivial⟩

theorem a79211 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79211 ⟨trivial, a79210, trivial⟩

theorem a79212 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79212 ⟨trivial, a79211, trivial⟩

theorem a79213 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1980.g79213 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79214 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79214 ⟨trivial, a79213, trivial⟩

theorem a79215 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79215 ⟨trivial, a79214, trivial⟩

theorem a79216 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79216 ⟨trivial, a79215, trivial⟩

theorem a79217 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1980.g79217 ⟨trivial, a79216, trivial, trivial⟩

theorem a79218 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1980.g79218 ⟨trivial, a79217, a79212, trivial⟩

theorem a79219 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79219 ⟨trivial, a79218, trivial⟩

theorem a79220 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1980.g79220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79221 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1980.g79221 ⟨a79220, a79219, trivial, trivial, trivial, trivial⟩

theorem a79222 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1980.g79222 ⟨trivial, trivial, trivial, trivial⟩

theorem a79223 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1980.g79223 ⟨trivial, trivial, trivial, trivial⟩

theorem a79224 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79224 ⟨trivial, a79223, trivial⟩

theorem a79225 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1980.g79225 ⟨trivial, a79224, trivial, trivial⟩

theorem a79226 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1980.g79226 ⟨trivial, trivial, trivial, trivial⟩

theorem a79227 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79227 ⟨trivial, a79226, trivial⟩

theorem a79228 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 18 Block1980.g79228 ⟨trivial, a79227, a79225, trivial, a79222, trivial⟩

theorem a79229 : GoodAt (mkPar 12 5) tab12 [5, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79229 ⟨trivial, a79228, trivial⟩

theorem a79230 : GoodAt (mkPar 12 5) tab12 [6, 0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1980.g79230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79231 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1980.g79231 ⟨a79230, a79229, trivial, trivial, trivial, trivial, a79221, trivial⟩

theorem a79232 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1980.g79232 ⟨trivial, trivial, trivial, trivial⟩

theorem a79233 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79233 ⟨trivial, a79232, trivial⟩

theorem a79234 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1980.g79234 ⟨trivial, a79233, trivial, trivial, trivial⟩

theorem a79235 : GoodAt (mkPar 12 5) tab12 [1, 5, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1980.g79235 ⟨a79234, trivial⟩

theorem a79236 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1980.g79236 ⟨trivial, trivial, trivial, trivial⟩

theorem a79237 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1980.g79237 ⟨trivial, a79236, trivial⟩

theorem a79238 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1980.g79238 ⟨trivial, a79237, trivial, trivial, trivial⟩

theorem a79239 : GoodAt (mkPar 12 5) tab12 [2, 5, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1980.g79239 ⟨a79238, trivial⟩

theorem a79240 : GoodAt (mkPar 12 5) tab12 [5, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1981.g79240 ⟨trivial, a79239, a79235, trivial, trivial⟩

theorem a79241 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1981.g79241 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79242 : GoodAt (mkPar 12 5) tab12 [0, 6, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1981.g79242 ⟨a79241, trivial⟩

theorem a79243 : GoodAt (mkPar 12 5) tab12 [6, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1981.g79243 ⟨trivial, trivial, a79242, trivial⟩

theorem a79244 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1981.g79244 ⟨trivial, trivial, trivial, trivial⟩

theorem a79245 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79245 ⟨trivial, a79244, trivial⟩

theorem a79246 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1981.g79246 ⟨trivial, a79245, trivial, trivial, trivial, trivial⟩

theorem a79247 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1981.g79247 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79248 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79248 ⟨trivial, a79247, trivial⟩

theorem a79249 : GoodAt (mkPar 12 5) tab12 [0, 7, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1981.g79249 ⟨trivial, a79248, trivial, trivial, trivial, a79246, trivial⟩

theorem a79250 : GoodAt (mkPar 12 5) tab12 [7, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1981.g79250 ⟨trivial, trivial, a79249, trivial⟩

theorem a79251 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1981.g79251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79252 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1981.g79252 ⟨trivial, trivial, trivial, trivial⟩

theorem a79253 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1981.g79253 ⟨trivial, trivial, a79252, trivial⟩

theorem a79254 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1981.g79254 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79255 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79255 ⟨trivial, a79254, trivial⟩

theorem a79256 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79256 ⟨trivial, a79255, trivial⟩

theorem a79257 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1981.g79257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79258 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1981.g79258 ⟨trivial, trivial, trivial⟩

theorem a79259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1981.g79259 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79260 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79260 ⟨trivial, a79259, trivial⟩

theorem a79261 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79261 ⟨trivial, a79260, trivial⟩

theorem a79262 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79262 ⟨trivial, a79261, trivial⟩

theorem a79263 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1981.g79263 ⟨trivial, a79262, a79258, trivial⟩

theorem a79264 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1981.g79264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79265 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1981.g79265 ⟨a79264, a79263, a79257, a79256, trivial⟩

theorem a79266 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79266 ⟨trivial, a79265, trivial⟩

theorem a79267 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1981.g79267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79268 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1981.g79268 ⟨a79267, a79266, a79253, trivial, trivial, a79251, trivial⟩

theorem a79269 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1981.g79269 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79270 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1981.g79270 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79271 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1981.g79271 ⟨trivial, trivial, a79270, trivial⟩

theorem a79272 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1981.g79272 ⟨trivial, trivial, trivial⟩

theorem a79273 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79273 ⟨trivial, a79272, trivial⟩

theorem a79274 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1981.g79274 ⟨trivial, a79273, trivial, trivial⟩

theorem a79275 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1981.g79275 ⟨trivial, a79274, trivial, trivial, trivial⟩

theorem a79276 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1981.g79276 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79277 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1981.g79277 ⟨trivial, trivial, trivial⟩

theorem a79278 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1981.g79278 ⟨trivial, trivial, trivial, a79277, trivial⟩

theorem a79279 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1981.g79279 ⟨trivial, a79278, trivial⟩

theorem a79280 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1982.g79280 ⟨trivial, a79279, a79276, trivial⟩

theorem a79281 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1982.g79281 ⟨trivial, trivial, trivial⟩

theorem a79282 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1982.g79282 ⟨trivial, trivial, trivial⟩

theorem a79283 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1982.g79283 ⟨trivial, trivial, a79282, trivial⟩

theorem a79284 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1982.g79284 ⟨trivial, a79283, trivial, a79281, trivial⟩

theorem a79285 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1982.g79285 ⟨trivial, a79284, trivial⟩

theorem a79286 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1982.g79286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79287 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1982.g79287 ⟨a79286, a79285, a79280, trivial, trivial, a79275, trivial⟩

theorem a79288 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1982.g79288 ⟨trivial, a79287, trivial⟩

theorem a79289 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1982.g79289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79290 : GoodAt (mkPar 12 5) tab12 [6, 0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block1982.g79290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a79289, trivial⟩

theorem a79291 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1982.g79291 ⟨a79290, a79288, a79271, a79269, trivial, trivial, a79268, trivial⟩

theorem a79292 : GoodAt (mkPar 12 5) tab12 [8, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1982.g79292 ⟨trivial, a79291, trivial⟩

theorem a79293 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1982.g79293 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79294 : GoodAt (mkPar 12 5) tab12 [0, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1982.g79294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a79293, trivial⟩

theorem a79295 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1982.g79295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79296 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1982.g79296 ⟨a79295, trivial⟩

theorem a79297 : GoodAt (mkPar 12 5) tab12 [0, 7, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1982.g79297 ⟨a79296, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79298 : GoodAt (mkPar 12 5) tab12 [7, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1982.g79298 ⟨a79297, trivial⟩

theorem a79299 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1982.g79299 ⟨trivial, trivial, trivial⟩

theorem a79300 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1982.g79300 ⟨a79299, trivial, trivial, trivial, trivial⟩

theorem a79301 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1982.g79301 ⟨a79300, trivial⟩

theorem a79302 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1982.g79302 ⟨a79301, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79303 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 6, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1982.g79303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79304 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 6, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1982.g79304 ⟨a79303, trivial⟩

theorem a79305 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1982.g79305 ⟨a79304, trivial, trivial⟩

theorem a79306 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1982.g79306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79307 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1982.g79307 ⟨a79306, trivial⟩

theorem a79308 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1982.g79308 ⟨a79307, a79305, trivial, trivial, trivial, trivial, trivial⟩

theorem a79309 : GoodAt (mkPar 12 5) tab12 [6, 0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1982.g79309 ⟨a79308, trivial⟩

theorem a79310 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block1982.g79310 ⟨a79309, trivial, trivial, trivial, trivial, trivial, a79302, trivial⟩

theorem a79311 : GoodAt (mkPar 12 5) tab12 [8, 9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1982.g79311 ⟨a79310, trivial⟩

theorem a79312 : GoodAt (mkPar 12 5) tab12 [9, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1982.g79312 ⟨a79311, a79298, trivial, trivial, trivial, trivial, trivial, trivial, a79294, trivial⟩

theorem a79313 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 30 Block1982.g79313 ⟨a79312, a79292, a79250, a79243, a79240, trivial, trivial, trivial, trivial, a79231, trivial⟩

theorem a79314 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 14 Block1982.g79314 ⟨a79313, a79209, a79007, a78983, a78977, a78967, trivial, trivial, trivial, a78946, trivial⟩

theorem a79315 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 12 Block1982.g79315 ⟨a79314, a78855, a78243, a78168, a78158, trivial, trivial, a78133, a78132, trivial⟩

theorem a79316 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 0 Block1982.g79316 ⟨a79315, a77686, a75650, a75517, a75477, a75473, a75470, trivial⟩

theorem a79317 : GoodAt (mkPar 12 5) tab12 [0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1982.g79317 ⟨a79316, a74095, a70789, a70488, trivial⟩

theorem a79318 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1982.g79318 ⟨trivial, trivial, trivial, trivial⟩

theorem a79319 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1982.g79319 ⟨a79318, trivial⟩

theorem a79320 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1983.g79320 ⟨a79319, trivial, trivial⟩

theorem a79321 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1983.g79321 ⟨a79320, trivial, trivial⟩

theorem a79322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1983.g79322 ⟨trivial, trivial, trivial, trivial⟩

theorem a79323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1983.g79323 ⟨a79322, trivial, trivial⟩

theorem a79324 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1983.g79324 ⟨trivial, trivial, trivial, trivial⟩

theorem a79325 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1983.g79325 ⟨a79324, trivial, a79323, trivial⟩

theorem a79326 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1983.g79326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79327 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1983.g79327 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79328 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1983.g79328 ⟨a79327, trivial, trivial, a79326, trivial⟩

theorem a79329 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1983.g79329 ⟨a79328, trivial, a79325, trivial⟩

theorem a79330 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1983.g79330 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79331 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1983.g79331 ⟨a79330, trivial, trivial, a79329, trivial⟩

theorem a79332 : GoodAt (mkPar 12 5) tab12 [1, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1983.g79332 ⟨a79331, a79321, trivial⟩

theorem a79333 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 2, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1983.g79333 ⟨trivial, trivial, trivial⟩

theorem a79334 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 1, 2, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1983.g79334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79335 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 2, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1983.g79335 ⟨trivial, trivial, trivial, trivial, a79334, trivial⟩

theorem a79336 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1983.g79336 ⟨a79335, a79333, trivial, trivial, trivial⟩

theorem a79337 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1983.g79337 ⟨trivial, trivial, a79336, trivial⟩

theorem a79338 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1983.g79338 ⟨a79337, trivial, trivial⟩

theorem a79339 : GoodAt (mkPar 12 5) tab12 [2, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1983.g79339 ⟨a79338, trivial, trivial⟩

theorem a79340 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1983.g79340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79341 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1983.g79341 ⟨a79340, trivial, trivial, trivial⟩

theorem a79342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1983.g79342 ⟨trivial, a79341, trivial⟩

theorem a79343 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1983.g79343 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1983.g79344 ⟨a79343, a79342, trivial, trivial⟩

theorem a79345 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1983.g79345 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79346 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1983.g79346 ⟨a79345, a79344, trivial⟩

theorem a79347 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1983.g79347 ⟨trivial, a79346, trivial⟩

theorem a79348 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1983.g79348 ⟨trivial, a79347, trivial⟩

theorem a79349 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1983.g79349 ⟨trivial, a79348, trivial⟩

theorem a79350 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1983.g79350 ⟨trivial, a79349, trivial, trivial⟩

theorem a79351 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block1983.g79351 ⟨trivial, trivial, a79350, trivial, trivial⟩

theorem a79352 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1983.g79352 ⟨trivial, a79351, trivial⟩

theorem a79353 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1983.g79353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79354 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1983.g79354 ⟨a79353, a79352, trivial, trivial, trivial⟩

theorem a79355 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1983.g79355 ⟨a79354, trivial⟩

theorem a79356 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1983.g79356 ⟨a79355, trivial, trivial⟩

theorem a79357 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1983.g79357 ⟨a79356, trivial⟩

theorem a79358 : GoodAt (mkPar 12 5) tab12 [3, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1983.g79358 ⟨a79357, trivial⟩

theorem a79359 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1983.g79359 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
