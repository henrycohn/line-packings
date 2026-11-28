module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2480
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2481
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2482
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2483
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0619

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a99200 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2480.g99200 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99201 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2480.g99201 ⟨a99200, trivial, trivial⟩

theorem a99202 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2480.g99202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99203 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2480.g99203 ⟨a99202, a99201, trivial⟩

theorem a99204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2480.g99204 ⟨trivial, trivial, trivial⟩

theorem a99205 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99205 ⟨trivial, a99204, trivial⟩

theorem a99206 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2480.g99206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99207 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2480.g99207 ⟨a99206, a99205, a99203, trivial⟩

theorem a99208 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2480.g99208 ⟨trivial, trivial, trivial⟩

theorem a99209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2480.g99209 ⟨trivial, trivial, trivial⟩

theorem a99210 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99210 ⟨trivial, a99209, trivial⟩

theorem a99211 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2480.g99211 ⟨trivial, a99210, trivial, trivial⟩

theorem a99212 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99212 ⟨trivial, a99211, trivial⟩

theorem a99213 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99213 ⟨trivial, a99212, trivial⟩

theorem a99214 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2480.g99214 ⟨trivial, a99213, a99208, trivial⟩

theorem a99215 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2480.g99215 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99216 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2480.g99216 ⟨a99215, trivial, trivial⟩

theorem a99217 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2480.g99217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99218 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2480.g99218 ⟨a99217, a99216, trivial⟩

theorem a99219 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2480.g99219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99220 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2480.g99220 ⟨a99219, trivial, trivial⟩

theorem a99221 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99221 ⟨trivial, a99220, trivial⟩

theorem a99222 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2480.g99222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99223 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2480.g99223 ⟨a99222, a99221, a99218, trivial⟩

theorem a99224 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99224 ⟨trivial, a99223, trivial⟩

theorem a99225 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2480.g99225 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99226 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2480.g99226 ⟨trivial, trivial, trivial, trivial⟩

theorem a99227 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99227 ⟨trivial, a99226, trivial⟩

theorem a99228 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2480.g99228 ⟨trivial, a99227, trivial, trivial⟩

theorem a99229 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2480.g99229 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99230 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99230 ⟨trivial, a99229, trivial⟩

theorem a99231 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block2480.g99231 ⟨trivial, a99230, a99228, trivial, trivial, trivial, trivial, a99225, trivial⟩

theorem a99232 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2480.g99232 ⟨a99231, a99224, a99214, trivial, trivial, a99207, trivial⟩

theorem a99233 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2480.g99233 ⟨a99232, a99199, a99178, trivial⟩

theorem a99234 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2480.g99234 ⟨trivial, trivial, trivial, trivial⟩

theorem a99235 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99235 ⟨trivial, a99234, trivial⟩

theorem a99236 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2480.g99236 ⟨a99235, a99233, trivial⟩

theorem a99237 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2480.g99237 ⟨trivial, trivial, trivial, trivial⟩

theorem a99238 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2480.g99238 ⟨trivial, trivial, trivial, trivial⟩

theorem a99239 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2480.g99239 ⟨trivial, a99238, trivial⟩

theorem a99240 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2481.g99240 ⟨trivial, a99239, a99237, trivial⟩

theorem a99241 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2481.g99241 ⟨a99240, a99236, a99147, trivial⟩

theorem a99242 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2481.g99242 ⟨trivial, trivial, trivial, trivial⟩

theorem a99243 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2481.g99243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2481.g99244 ⟨a99243, trivial, trivial, trivial, trivial⟩

theorem a99245 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2481.g99245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99246 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2481.g99246 ⟨a99245, a99244, trivial⟩

theorem a99247 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2481.g99247 ⟨a99246, trivial⟩

theorem a99248 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2481.g99248 ⟨trivial, a99247, trivial⟩

theorem a99249 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2481.g99249 ⟨trivial, trivial, trivial⟩

theorem a99250 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2481.g99250 ⟨a99249, trivial⟩

theorem a99251 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2481.g99251 ⟨trivial, a99250, trivial, trivial, trivial⟩

theorem a99252 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2481.g99252 ⟨a99251, a99248, a99242, trivial⟩

theorem a99253 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2481.g99253 ⟨a99252, trivial⟩

theorem a99254 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2481.g99254 ⟨trivial, trivial, trivial, trivial⟩

theorem a99255 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2481.g99255 ⟨trivial, a99254, trivial⟩

theorem a99256 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2481.g99256 ⟨trivial, a99255, trivial⟩

theorem a99257 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2481.g99257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99258 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2481.g99258 ⟨a99257, a99256, trivial, trivial⟩

theorem a99259 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2481.g99259 ⟨trivial, trivial, a99258, trivial⟩

theorem a99260 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2481.g99260 ⟨trivial, a99259, trivial, trivial⟩

theorem a99261 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2481.g99261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99262 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2481.g99262 ⟨a99261, trivial⟩

theorem a99263 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2481.g99263 ⟨trivial, trivial, a99262, trivial, trivial⟩

theorem a99264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2481.g99264 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99265 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2481.g99265 ⟨trivial, a99264, trivial⟩

theorem a99266 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2481.g99266 ⟨trivial, a99265, trivial, trivial⟩

theorem a99267 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2481.g99267 ⟨a99266, trivial⟩

theorem a99268 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2481.g99268 ⟨trivial, a99267, trivial, trivial⟩

theorem a99269 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 39 Block2481.g99269 ⟨trivial, a99268, a99263, trivial, trivial, trivial, trivial⟩

theorem a99270 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2481.g99270 ⟨a99269, a99260, trivial, trivial⟩

theorem a99271 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2481.g99271 ⟨a99270, a99253, trivial⟩

theorem a99272 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2481.g99272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99273 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2481.g99273 ⟨a99272, trivial, trivial⟩

theorem a99274 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2481.g99274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99275 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2481.g99275 ⟨a99274, a99273, trivial⟩

theorem a99276 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2481.g99276 ⟨trivial, trivial, trivial⟩

theorem a99277 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2481.g99277 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99278 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2481.g99278 ⟨a99277, trivial, trivial⟩

theorem a99279 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2481.g99279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99280 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2482.g99280 ⟨a99279, a99278, trivial⟩

theorem a99281 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2482.g99281 ⟨trivial, a99280, trivial⟩

theorem a99282 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2482.g99282 ⟨trivial, a99281, a99276, trivial⟩

theorem a99283 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2482.g99283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99284 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2482.g99284 ⟨trivial, trivial, trivial, trivial⟩

theorem a99285 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2482.g99285 ⟨trivial, a99284, trivial⟩

theorem a99286 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2482.g99286 ⟨trivial, a99285, trivial, trivial⟩

theorem a99287 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2482.g99287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99288 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 39 Block2482.g99288 ⟨a99287, trivial, a99286, a99283, trivial, trivial, trivial, trivial⟩

theorem a99289 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2482.g99289 ⟨a99288, a99282, trivial, trivial, a99275, trivial⟩

theorem a99290 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2482.g99290 ⟨a99289, a99271, trivial⟩

theorem a99291 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2482.g99291 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99292 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2482.g99292 ⟨a99291, trivial, trivial⟩

theorem a99293 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2482.g99293 ⟨trivial, a99292, trivial⟩

theorem a99294 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2482.g99294 ⟨trivial, a99293, trivial⟩

theorem a99295 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2482.g99295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99296 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2482.g99296 ⟨a99295, a99294, trivial, trivial, trivial⟩

theorem a99297 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2482.g99297 ⟨a99296, trivial, trivial⟩

theorem a99298 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2482.g99298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99299 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2482.g99299 ⟨a99298, trivial, trivial⟩

theorem a99300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2482.g99300 ⟨trivial, trivial, trivial⟩

theorem a99301 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2482.g99301 ⟨trivial, a99300, trivial, trivial⟩

theorem a99302 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2482.g99302 ⟨trivial, a99301, trivial⟩

theorem a99303 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2482.g99303 ⟨trivial, a99302, trivial⟩

theorem a99304 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2482.g99304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99305 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2482.g99305 ⟨a99304, a99303, trivial, trivial, a99299, trivial⟩

theorem a99306 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2482.g99306 ⟨a99305, a99297, trivial⟩

theorem a99307 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2482.g99307 ⟨trivial, trivial, trivial, trivial⟩

theorem a99308 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2482.g99308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99309 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2482.g99309 ⟨a99308, trivial, trivial, trivial, a99307, trivial⟩

theorem a99310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2482.g99310 ⟨a99309, a99306, trivial⟩

theorem a99311 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2482.g99311 ⟨trivial, trivial, trivial⟩

theorem a99312 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2482.g99312 ⟨trivial, a99311, trivial⟩

theorem a99313 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2482.g99313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99314 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2482.g99314 ⟨a99313, a99312, trivial, trivial, trivial⟩

theorem a99315 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2482.g99315 ⟨trivial, a99314, trivial⟩

theorem a99316 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2482.g99316 ⟨trivial, a99315, trivial⟩

theorem a99317 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2482.g99317 ⟨trivial, trivial, trivial, trivial⟩

theorem a99318 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2482.g99318 ⟨trivial, trivial, trivial⟩

theorem a99319 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2482.g99319 ⟨trivial, a99318, trivial, trivial, trivial, a99317, trivial⟩

theorem a99320 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2483.g99320 ⟨a99319, a99316, trivial, trivial, trivial⟩

theorem a99321 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2483.g99321 ⟨a99320, trivial, trivial⟩

theorem a99322 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2483.g99322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99323 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2483.g99323 ⟨a99322, trivial, trivial⟩

theorem a99324 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2483.g99324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99325 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2483.g99325 ⟨trivial, a99324, trivial⟩

theorem a99326 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2483.g99326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99327 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2483.g99327 ⟨a99326, a99325, trivial, trivial⟩

theorem a99328 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2483.g99328 ⟨trivial, a99327, trivial⟩

theorem a99329 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2483.g99329 ⟨trivial, a99328, trivial⟩

theorem a99330 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2483.g99330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99331 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2483.g99331 ⟨a99330, a99329, trivial, trivial, a99323, trivial⟩

theorem a99332 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2483.g99332 ⟨a99331, a99321, trivial⟩

theorem a99333 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2483.g99333 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99334 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2483.g99334 ⟨a99333, trivial, trivial⟩

theorem a99335 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2483.g99335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99336 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2483.g99336 ⟨a99335, trivial, a99334, trivial⟩

theorem a99337 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2483.g99337 ⟨trivial, trivial, trivial⟩

theorem a99338 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2483.g99338 ⟨trivial, a99337, trivial⟩

theorem a99339 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2483.g99339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99340 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2483.g99340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99341 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2483.g99341 ⟨trivial, a99340, trivial⟩

theorem a99342 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2483.g99342 ⟨trivial, a99341, trivial⟩

theorem a99343 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2483.g99343 ⟨trivial, trivial, a99342, trivial, trivial, trivial, a99339, trivial⟩

theorem a99344 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2483.g99344 ⟨a99343, a99338, trivial, trivial, a99336, trivial⟩

theorem a99345 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2483.g99345 ⟨a99344, a99332, trivial⟩

theorem a99346 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2483.g99346 ⟨trivial, a99345, trivial⟩

theorem a99347 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2483.g99347 ⟨trivial, trivial, trivial⟩

theorem a99348 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2483.g99348 ⟨trivial, trivial, trivial⟩

theorem a99349 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2483.g99349 ⟨a99348, trivial⟩

theorem a99350 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2483.g99350 ⟨trivial, a99349, a99347, trivial⟩

theorem a99351 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2483.g99351 ⟨a99350, a99346, a99310, trivial⟩

theorem a99352 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2483.g99352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99353 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2483.g99353 ⟨trivial, trivial, a99352, trivial⟩

theorem a99354 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2483.g99354 ⟨trivial, a99353, trivial, trivial, trivial⟩

theorem a99355 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2483.g99355 ⟨a99354, trivial, trivial⟩

theorem a99356 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2483.g99356 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99357 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2483.g99357 ⟨trivial, trivial, a99356, trivial, trivial, trivial, trivial⟩

theorem a99358 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2483.g99358 ⟨a99357, a99355, trivial⟩

theorem a99359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2483.g99359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
