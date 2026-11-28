module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1281_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_15_gram1282_run0 : Option (Grid 12) := box27686_15_gram1282_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1282_run0_eq : (box27686_15_gram1281_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_15_gram1282_run0 := by decide +kernel

private theorem box27686_15_gram1282_run : box27686_15_gram1281_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_15_gram1282_run0 :=
  box27686_15_gram1282_run0_eq

private def box27686_15_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1282_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram1282_left : Option (Grid 12) := box27686_15_gram1282_leftRows.map Grid.ofRows
private theorem box27686_15_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1282_run0 0 0 3 7 (99178382928233) false = box27686_15_gram1282_left := by decide +kernel

private def box27686_15_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1282_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram1282_right : Option (Grid 12) := box27686_15_gram1282_rightRows.map Grid.ofRows
private theorem box27686_15_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1282_run0 0 0 3 7 (99178382928233) true = box27686_15_gram1282_right := by decide +kernel

private def box27686_15_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1282_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_15_gram1283_run0 : Option (Grid 12) := box27686_15_gram1283_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1283_run0_eq : (box27686_15_gram1282_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_15_gram1283_run0 := by decide +kernel

private theorem box27686_15_gram1283_run : box27686_15_gram1282_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_15_gram1283_run0 :=
  box27686_15_gram1283_run0_eq

private def box27686_15_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1283_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1283_left : Option (Grid 12) := box27686_15_gram1283_leftRows.map Grid.ofRows
private theorem box27686_15_gram1283_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1283_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1283_left := by decide +kernel

private def box27686_15_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1283_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1283_right : Option (Grid 12) := box27686_15_gram1283_rightRows.map Grid.ofRows
private theorem box27686_15_gram1283_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1283_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1283_right := by decide +kernel

private def box27686_15_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1283_left.bind (run row27686Orientation.signs 13 0x819398a0a9408073403187a3a07350739143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1284_run0 : Option (Grid 12) := box27686_15_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1284_run0_eq : (box27686_15_gram1283_left.bind (run row27686Orientation.signs 13 0x819398a0a9408073403187a3a07350739143a471a37143717031)) = box27686_15_gram1284_run0 := by decide +kernel

private theorem box27686_15_gram1284_run : box27686_15_gram1283_left.bind (run row27686Orientation.signs 13 0x819398a0a9408073403187a3a07350739143a471a37143717031) = box27686_15_gram1284_run0 :=
  box27686_15_gram1284_run0_eq

private def box27686_15_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1284_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1284_left : Option (Grid 12) := box27686_15_gram1284_leftRows.map Grid.ofRows
private theorem box27686_15_gram1284_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1284_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1284_left := by decide +kernel

private def box27686_15_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1284_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1284_right : Option (Grid 12) := box27686_15_gram1284_rightRows.map Grid.ofRows
private theorem box27686_15_gram1284_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1284_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1284_right := by decide +kernel

private def box27686_15_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1284_left.bind (run row27686Orientation.signs 19 0x918481939173981084a7a4879174978387a1873184908193917384a791749783807387a1a471))).map Grid.toRows)
private def box27686_15_gram1285_run0 : Option (Grid 12) := box27686_15_gram1285_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1285_run0_eq : (box27686_15_gram1284_left.bind (run row27686Orientation.signs 19 0x918481939173981084a7a4879174978387a1873184908193917384a791749783807387a1a471)) = box27686_15_gram1285_run0 := by decide +kernel

private theorem box27686_15_gram1285_run : box27686_15_gram1284_left.bind (run row27686Orientation.signs 19 0x918481939173981084a7a4879174978387a1873184908193917384a791749783807387a1a471) = box27686_15_gram1285_run0 :=
  box27686_15_gram1285_run0_eq

def box27686_15_gram1285 : Tree 12 := .close 19 0x918481939173981084a7a4879174978387a1873184908193917384a791749783807387a1a471
private theorem box27686_15_gram1285_checked : box27686_15_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1284_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1285_run (by decide +kernel)

private def box27686_15_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1284_right.bind (run row27686Orientation.signs 20 0xb398984387a1a0516051503184a0849381938073914387a15371705143a732a787a375a1a471a371))).map Grid.toRows)
private def box27686_15_gram1286_run0 : Option (Grid 12) := box27686_15_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1286_run0_eq : (box27686_15_gram1284_right.bind (run row27686Orientation.signs 20 0xb398984387a1a0516051503184a0849381938073914387a15371705143a732a787a375a1a471a371)) = box27686_15_gram1286_run0 := by decide +kernel

private theorem box27686_15_gram1286_run : box27686_15_gram1284_right.bind (run row27686Orientation.signs 20 0xb398984387a1a0516051503184a0849381938073914387a15371705143a732a787a375a1a471a371) = box27686_15_gram1286_run0 :=
  box27686_15_gram1286_run0_eq

private def box27686_15_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1286_run0 0 0 3 7 (93202550291247) false).map Grid.toRows)
private def box27686_15_gram1286_left : Option (Grid 12) := box27686_15_gram1286_leftRows.map Grid.ofRows
private theorem box27686_15_gram1286_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1286_run0 0 0 3 7 (93202550291247) false = box27686_15_gram1286_left := by decide +kernel

private def box27686_15_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1286_run0 0 0 3 7 (93202550291247) true).map Grid.toRows)
private def box27686_15_gram1286_right : Option (Grid 12) := box27686_15_gram1286_rightRows.map Grid.ofRows
private theorem box27686_15_gram1286_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1286_run0 0 0 3 7 (93202550291247) true = box27686_15_gram1286_right := by decide +kernel

private def box27686_15_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1286_left.bind (run row27686Orientation.signs 32 0x805385628261862186b996b852b661a5b57385738273a653b7929672635287a1b281862192a0a980984097402130b39882a7b184b793849381939783b183a27382735273807398439143904376926372615287a18741403184a092a03270213043a732a784938193a9839783a27352738073765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram1287_run0 : Option (Grid 12) := box27686_15_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1287_run0_eq : (box27686_15_gram1286_left.bind (run row27686Orientation.signs 32 0x805385628261862186b996b852b661a5b57385738273a653b7929672635287a1b281862192a0a980984097402130b39882a7b184b793849381939783b183a27382735273807398439143904376926372615287a18741403184a092a03270213043a732a784938193a9839783a27352738073765391436372a3715371437170313270)) = box27686_15_gram1287_run0 := by decide +kernel

private def box27686_15_gram1287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1287_run0.bind (run row27686Orientation.signs 32 0x805385628261862186b996b852b661a5b57385738273a653b7929672635287a1b281862192a0a980984097402130b39882a7b184b793849381939783b183a2738273))).map Grid.toRows)
private def box27686_15_gram1287_run32 : Option (Grid 12) := box27686_15_gram1287_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1287_run32_eq : (box27686_15_gram1287_run0.bind (run row27686Orientation.signs 32 0x805385628261862186b996b852b661a5b57385738273a653b7929672635287a1b281862192a0a980984097402130b39882a7b184b793849381939783b183a2738273)) = box27686_15_gram1287_run32 := by decide +kernel

private def box27686_15_gram1287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1287_run32.bind (run row27686Orientation.signs 1 0x8053))).map Grid.toRows)
private def box27686_15_gram1287_run64 : Option (Grid 12) := box27686_15_gram1287_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1287_run64_eq : (box27686_15_gram1287_run32.bind (run row27686Orientation.signs 1 0x8053)) = box27686_15_gram1287_run64 := by decide +kernel

private theorem box27686_15_gram1287_run : box27686_15_gram1286_left.bind (run row27686Orientation.signs 65 0x805385628261862186b996b852b661a5b57385738273a653b7929672635287a1b281862192a0a980984097402130b39882a7b184b793849381939783b183a27382735273807398439143904376926372615287a18741403184a092a03270213043a732a784938193a9839783a27352738073765391436372a3715371437170313270) = box27686_15_gram1287_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x805385628261862186b996b852b661a5b57385738273a653b7929672635287a1b281862192a0a980984097402130b39882a7b184b793849381939783b183a27382735273807398439143904376926372615287a18741403184a092a03270213043a732a784938193a9839783a27352738073765391436372a3715371437170313270 box27686_15_gram1287_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x805385628261862186b996b852b661a5b57385738273a653b7929672635287a1b281862192a0a980984097402130b39882a7b184b793849381939783b183a2738273 box27686_15_gram1287_run32_eq (box27686_15_gram1287_run64_eq))

def box27686_15_gram1287 : Tree 12 := .close 65 0x805385628261862186b996b852b661a5b57385738273a653b7929672635287a1b281862192a0a980984097402130b39882a7b184b793849381939783b183a27382735273807398439143904376926372615287a18741403184a092a03270213043a732a784938193a9839783a27352738073765391436372a3715371437170313270
private theorem box27686_15_gram1287_checked : box27686_15_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1286_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1287_run (by decide +kernel)

private def box27686_15_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1286_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b7939783b183b792b16287a1b28182618621762192a082a09740213086b9b39861a5b18496a3849381939783b183a273a65376539843914390436352403184a0a9803270a940632043a732a7a6755273a07380736072a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_15_gram1288_run0 : Option (Grid 12) := box27686_15_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1288_run0_eq : (box27686_15_gram1286_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b7939783b183b792b16287a1b28182618621762192a082a09740213086b9b39861a5b18496a3849381939783b183a273a65376539843914390436352403184a0a9803270a940632043a732a7a6755273a07380736072a3716371537132717051753170313270)) = box27686_15_gram1288_run0 := by decide +kernel

private def box27686_15_gram1288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1288_run0.bind (run row27686Orientation.signs 22 0x81b6b1766175b7939783b183b792b16287a1b28182618621762192a082a09740213086b9b39861a5b18496a3))).map Grid.toRows)
private def box27686_15_gram1288_run32 : Option (Grid 12) := box27686_15_gram1288_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1288_run32_eq : (box27686_15_gram1288_run0.bind (run row27686Orientation.signs 22 0x81b6b1766175b7939783b183b792b16287a1b28182618621762192a082a09740213086b9b39861a5b18496a3)) = box27686_15_gram1288_run32 := by decide +kernel

private theorem box27686_15_gram1288_run : box27686_15_gram1286_right.bind (run row27686Orientation.signs 54 0x81b6b1766175b7939783b183b792b16287a1b28182618621762192a082a09740213086b9b39861a5b18496a3849381939783b183a273a65376539843914390436352403184a0a9803270a940632043a732a7a6755273a07380736072a3716371537132717051753170313270) = box27686_15_gram1288_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x81b6b1766175b7939783b183b792b16287a1b28182618621762192a082a09740213086b9b39861a5b18496a3849381939783b183a273a65376539843914390436352403184a0a9803270a940632043a732a7a6755273a07380736072a3716371537132717051753170313270 box27686_15_gram1288_run0_eq (box27686_15_gram1288_run32_eq)

def box27686_15_gram1288 : Tree 12 := .close 54 0x81b6b1766175b7939783b183b792b16287a1b28182618621762192a082a09740213086b9b39861a5b18496a3849381939783b183a273a65376539843914390436352403184a0a9803270a940632043a732a7a6755273a07380736072a3716371537132717051753170313270
private theorem box27686_15_gram1288_checked : box27686_15_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1286_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1288_run (by decide +kernel)

def box27686_15_gram1286 : Tree 12 := .split 20 0xb398984387a1a0516051503184a0849381938073914387a15371705143a732a787a375a1a471a371 3 7 (93202550291247) box27686_15_gram1287 box27686_15_gram1288
private theorem box27686_15_gram1286_checked : box27686_15_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1284_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1286_run box27686_15_gram1286_left_eq box27686_15_gram1286_right_eq box27686_15_gram1287_checked box27686_15_gram1288_checked

def box27686_15_gram1284 : Tree 12 := .split 13 0x819398a0a9408073403187a3a07350739143a471a37143717031 1 10 (125781897624851) box27686_15_gram1285 box27686_15_gram1286
private theorem box27686_15_gram1284_checked : box27686_15_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1283_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1284_run box27686_15_gram1284_left_eq box27686_15_gram1284_right_eq box27686_15_gram1285_checked box27686_15_gram1286_checked

private def box27686_15_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1283_right.bind (run row27686Orientation.signs 13 0x84a04031327084a787a3a0738073a072a471a371637143717031))).map Grid.toRows)
private def box27686_15_gram1289_run0 : Option (Grid 12) := box27686_15_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1289_run0_eq : (box27686_15_gram1283_right.bind (run row27686Orientation.signs 13 0x84a04031327084a787a3a0738073a072a471a371637143717031)) = box27686_15_gram1289_run0 := by decide +kernel

private theorem box27686_15_gram1289_run : box27686_15_gram1283_right.bind (run row27686Orientation.signs 13 0x84a04031327084a787a3a0738073a072a471a371637143717031) = box27686_15_gram1289_run0 :=
  box27686_15_gram1289_run0_eq

private def box27686_15_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1289_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1289_left : Option (Grid 12) := box27686_15_gram1289_leftRows.map Grid.ofRows
private theorem box27686_15_gram1289_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1289_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1289_left := by decide +kernel

private def box27686_15_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1289_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1289_right : Option (Grid 12) := box27686_15_gram1289_rightRows.map Grid.ofRows
private theorem box27686_15_gram1289_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1289_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1289_right := by decide +kernel

private def box27686_15_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1289_left.bind (run row27686Orientation.signs 19 0xb398984084a0807387a1a0515031849381939143547153714031984043a7807387a175a1a471))).map Grid.toRows)
private def box27686_15_gram1290_run0 : Option (Grid 12) := box27686_15_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1290_run0_eq : (box27686_15_gram1289_left.bind (run row27686Orientation.signs 19 0xb398984084a0807387a1a0515031849381939143547153714031984043a7807387a175a1a471)) = box27686_15_gram1290_run0 := by decide +kernel

private theorem box27686_15_gram1290_run : box27686_15_gram1289_left.bind (run row27686Orientation.signs 19 0xb398984084a0807387a1a0515031849381939143547153714031984043a7807387a175a1a471) = box27686_15_gram1290_run0 :=
  box27686_15_gram1290_run0_eq

private def box27686_15_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1290_run0 0 0 3 7 (93202550291247) false).map Grid.toRows)
private def box27686_15_gram1290_left : Option (Grid 12) := box27686_15_gram1290_leftRows.map Grid.ofRows
private theorem box27686_15_gram1290_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1290_run0 0 0 3 7 (93202550291247) false = box27686_15_gram1290_left := by decide +kernel

private def box27686_15_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1290_run0 0 0 3 7 (93202550291247) true).map Grid.toRows)
private def box27686_15_gram1290_right : Option (Grid 12) := box27686_15_gram1290_rightRows.map Grid.ofRows
private theorem box27686_15_gram1290_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1290_run0 0 0 3 7 (93202550291247) true = box27686_15_gram1290_right := by decide +kernel

private def box27686_15_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1290_left.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573827391738073a65376929672635287a185a1b78192a0a9809840b597b197b18491748193978391738073b792637287a1b7819571857187419731903184a092a0b1849174b793849381939783b183a27352732173807391439043769287a1403192a03270a94043a732a78193a9839783a2739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_15_gram1291_run0 : Option (Grid 12) := box27686_15_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1291_run0_eq : (box27686_15_gram1290_left.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573827391738073a65376929672635287a185a1b78192a0a9809840b597b197b18491748193978391738073b792637287a1b7819571857187419731903184a092a0b1849174b793849381939783b183a27352732173807391439043769287a1403192a03270a94043a732a78193a9839783a2739143a0726072a371537143717031)) = box27686_15_gram1291_run0 := by decide +kernel

private def box27686_15_gram1291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1291_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573827391738073a65376929672635287a185a1b78192a0a9809840b597b197b18491748193978391738073b792637287a1b7819571857187419731903184a092a0))).map Grid.toRows)
private def box27686_15_gram1291_run32 : Option (Grid 12) := box27686_15_gram1291_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1291_run32_eq : (box27686_15_gram1291_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573827391738073a65376929672635287a185a1b78192a0a9809840b597b197b18491748193978391738073b792637287a1b7819571857187419731903184a092a0)) = box27686_15_gram1291_run32 := by decide +kernel

private def box27686_15_gram1291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1291_run32.bind (run row27686Orientation.signs 22 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573))).map Grid.toRows)
private def box27686_15_gram1291_run64 : Option (Grid 12) := box27686_15_gram1291_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1291_run64_eq : (box27686_15_gram1291_run32.bind (run row27686Orientation.signs 22 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573)) = box27686_15_gram1291_run64 := by decide +kernel

private theorem box27686_15_gram1291_run : box27686_15_gram1290_left.bind (run row27686Orientation.signs 86 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573827391738073a65376929672635287a185a1b78192a0a9809840b597b197b18491748193978391738073b792637287a1b7819571857187419731903184a092a0b1849174b793849381939783b183a27352732173807391439043769287a1403192a03270a94043a732a78193a9839783a2739143a0726072a371537143717031) = box27686_15_gram1291_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573827391738073a65376929672635287a185a1b78192a0a9809840b597b197b18491748193978391738073b792637287a1b7819571857187419731903184a092a0b1849174b793849381939783b183a27352732173807391439043769287a1403192a03270a94043a732a78193a9839783a2739143a0726072a371537143717031 box27686_15_gram1291_run0_eq (run_from_eq row27686Orientation.signs 32 22 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573827391738073a65376929672635287a185a1b78192a0a9809840b597b197b18491748193978391738073b792637287a1b7819571857187419731903184a092a0 box27686_15_gram1291_run32_eq (box27686_15_gram1291_run64_eq))

def box27686_15_gram1291 : Tree 12 := .close 86 0xb094b453b562b062b481b281608186b982b960a996b8b398b198b29761a5a685b26591748193978386738573827391738073a65376929672635287a185a1b78192a0a9809840b597b197b18491748193978391738073b792637287a1b7819571857187419731903184a092a0b1849174b793849381939783b183a27352732173807391439043769287a1403192a03270a94043a732a78193a9839783a2739143a0726072a371537143717031
private theorem box27686_15_gram1291_checked : box27686_15_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1290_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1291_run (by decide +kernel)

private def box27686_15_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1290_right.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a185a1857187317621984096b861a58193a65376926352957197319031862184a092a082a0984091749783827380736372615287a18193a27352739143769292a03270a940213043a732a78493a9839783a273a073a371537170313270))).map Grid.toRows)
private def box27686_15_gram1292_run0 : Option (Grid 12) := box27686_15_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1292_run0_eq : (box27686_15_gram1290_right.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a185a1857187317621984096b861a58193a65376926352957197319031862184a092a082a0984091749783827380736372615287a18193a27352739143769292a03270a940213043a732a78493a9839783a273a073a371537170313270)) = box27686_15_gram1292_run0 := by decide +kernel

private def box27686_15_gram1292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1292_run0.bind (run row27686Orientation.signs 20 0x98b6967586759783857387a185a1857187317621984096b861a58193a65376926352957197319031))).map Grid.toRows)
private def box27686_15_gram1292_run32 : Option (Grid 12) := box27686_15_gram1292_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1292_run32_eq : (box27686_15_gram1292_run0.bind (run row27686Orientation.signs 20 0x98b6967586759783857387a185a1857187317621984096b861a58193a65376926352957197319031)) = box27686_15_gram1292_run32 := by decide +kernel

private theorem box27686_15_gram1292_run : box27686_15_gram1290_right.bind (run row27686Orientation.signs 52 0x98b6967586759783857387a185a1857187317621984096b861a58193a65376926352957197319031862184a092a082a0984091749783827380736372615287a18193a27352739143769292a03270a940213043a732a78493a9839783a273a073a371537170313270) = box27686_15_gram1292_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b6967586759783857387a185a1857187317621984096b861a58193a65376926352957197319031862184a092a082a0984091749783827380736372615287a18193a27352739143769292a03270a940213043a732a78493a9839783a273a073a371537170313270 box27686_15_gram1292_run0_eq (box27686_15_gram1292_run32_eq)

def box27686_15_gram1292 : Tree 12 := .close 52 0x98b6967586759783857387a185a1857187317621984096b861a58193a65376926352957197319031862184a092a082a0984091749783827380736372615287a18193a27352739143769292a03270a940213043a732a78493a9839783a273a073a371537170313270
private theorem box27686_15_gram1292_checked : box27686_15_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1290_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1292_run (by decide +kernel)

def box27686_15_gram1290 : Tree 12 := .split 19 0xb398984084a0807387a1a0515031849381939143547153714031984043a7807387a175a1a471 3 7 (93202550291247) box27686_15_gram1291 box27686_15_gram1292
private theorem box27686_15_gram1290_checked : box27686_15_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1289_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1290_run box27686_15_gram1290_left_eq box27686_15_gram1290_right_eq box27686_15_gram1291_checked box27686_15_gram1292_checked

private def box27686_15_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1289_right.bind (run row27686Orientation.signs 15 0x98407653637284a07653914363725471537143a732a7807375a1a471a371))).map Grid.toRows)
private def box27686_15_gram1293_run0 : Option (Grid 12) := box27686_15_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1293_run0_eq : (box27686_15_gram1289_right.bind (run row27686Orientation.signs 15 0x98407653637284a07653914363725471537143a732a7807375a1a471a371)) = box27686_15_gram1293_run0 := by decide +kernel

private theorem box27686_15_gram1293_run : box27686_15_gram1289_right.bind (run row27686Orientation.signs 15 0x98407653637284a07653914363725471537143a732a7807375a1a471a371) = box27686_15_gram1293_run0 :=
  box27686_15_gram1293_run0_eq

private def box27686_15_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1293_run0 0 0 3 7 (93202550291247) false).map Grid.toRows)
private def box27686_15_gram1293_left : Option (Grid 12) := box27686_15_gram1293_leftRows.map Grid.ofRows
private theorem box27686_15_gram1293_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1293_run0 0 0 3 7 (93202550291247) false = box27686_15_gram1293_left := by decide +kernel

private def box27686_15_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1293_run0 0 0 3 7 (93202550291247) true).map Grid.toRows)
private def box27686_15_gram1293_right : Option (Grid 12) := box27686_15_gram1293_rightRows.map Grid.ofRows
private theorem box27686_15_gram1293_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1293_run0 0 0 3 7 (93202550291247) true = box27686_15_gram1293_right := by decide +kernel

private def box27686_15_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1293_left.bind (run row27686Orientation.signs 32 0x409898b69675978398438621762184a082a0213021a761a5a27382738073a65376539543635287a19571a051973150314031327043a732a78193527391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram1294_run0 : Option (Grid 12) := box27686_15_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1294_run0_eq : (box27686_15_gram1293_left.bind (run row27686Orientation.signs 32 0x409898b69675978398438621762184a082a0213021a761a5a27382738073a65376539543635287a19571a051973150314031327043a732a78193527391436372a072a3715371437170313270)) = box27686_15_gram1294_run0 := by decide +kernel

private def box27686_15_gram1294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1294_run0.bind (run row27686Orientation.signs 6 0x409898b69675978398438621))).map Grid.toRows)
private def box27686_15_gram1294_run32 : Option (Grid 12) := box27686_15_gram1294_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1294_run32_eq : (box27686_15_gram1294_run0.bind (run row27686Orientation.signs 6 0x409898b69675978398438621)) = box27686_15_gram1294_run32 := by decide +kernel

private theorem box27686_15_gram1294_run : box27686_15_gram1293_left.bind (run row27686Orientation.signs 38 0x409898b69675978398438621762184a082a0213021a761a5a27382738073a65376539543635287a19571a051973150314031327043a732a78193527391436372a072a3715371437170313270) = box27686_15_gram1294_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b69675978398438621762184a082a0213021a761a5a27382738073a65376539543635287a19571a051973150314031327043a732a78193527391436372a072a3715371437170313270 box27686_15_gram1294_run0_eq (box27686_15_gram1294_run32_eq)

def box27686_15_gram1294 : Tree 12 := .close 38 0x409898b69675978398438621762184a082a0213021a761a5a27382738073a65376539543635287a19571a051973150314031327043a732a78193527391436372a072a3715371437170313270
private theorem box27686_15_gram1294_checked : box27686_15_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1293_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1294_run (by decide +kernel)

private def box27686_15_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1293_right.bind (run row27686Orientation.signs 32 0x409898b6967597838073984387a1957197418621762184a082a021a761a58193a27382738073a65395439143635252a1957140313270213043a732a787a35273a07391436372a072a3715371437197317031))).map Grid.toRows)
private def box27686_15_gram1295_run0 : Option (Grid 12) := box27686_15_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1295_run0_eq : (box27686_15_gram1293_right.bind (run row27686Orientation.signs 32 0x409898b6967597838073984387a1957197418621762184a082a021a761a58193a27382738073a65395439143635252a1957140313270213043a732a787a35273a07391436372a072a3715371437197317031)) = box27686_15_gram1295_run0 := by decide +kernel

private def box27686_15_gram1295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1295_run0.bind (run row27686Orientation.signs 9 0x409898b6967597838073984387a195719741))).map Grid.toRows)
private def box27686_15_gram1295_run32 : Option (Grid 12) := box27686_15_gram1295_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1295_run32_eq : (box27686_15_gram1295_run0.bind (run row27686Orientation.signs 9 0x409898b6967597838073984387a195719741)) = box27686_15_gram1295_run32 := by decide +kernel

private theorem box27686_15_gram1295_run : box27686_15_gram1293_right.bind (run row27686Orientation.signs 41 0x409898b6967597838073984387a1957197418621762184a082a021a761a58193a27382738073a65395439143635252a1957140313270213043a732a787a35273a07391436372a072a3715371437197317031) = box27686_15_gram1295_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x409898b6967597838073984387a1957197418621762184a082a021a761a58193a27382738073a65395439143635252a1957140313270213043a732a787a35273a07391436372a072a3715371437197317031 box27686_15_gram1295_run0_eq (box27686_15_gram1295_run32_eq)

def box27686_15_gram1295 : Tree 12 := .close 41 0x409898b6967597838073984387a1957197418621762184a082a021a761a58193a27382738073a65395439143635252a1957140313270213043a732a787a35273a07391436372a072a3715371437197317031
private theorem box27686_15_gram1295_checked : box27686_15_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1293_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1295_run (by decide +kernel)

def box27686_15_gram1293 : Tree 12 := .split 15 0x98407653637284a07653914363725471537143a732a7807375a1a471a371 3 7 (93202550291247) box27686_15_gram1294 box27686_15_gram1295
private theorem box27686_15_gram1293_checked : box27686_15_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1289_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1293_run box27686_15_gram1293_left_eq box27686_15_gram1293_right_eq box27686_15_gram1294_checked box27686_15_gram1295_checked

def box27686_15_gram1289 : Tree 12 := .split 13 0x84a04031327084a787a3a0738073a072a471a371637143717031 1 10 (125781897624851) box27686_15_gram1290 box27686_15_gram1293
private theorem box27686_15_gram1289_checked : box27686_15_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1283_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1289_run box27686_15_gram1289_left_eq box27686_15_gram1289_right_eq box27686_15_gram1290_checked box27686_15_gram1293_checked

def box27686_15_gram1283 : Tree 12 := .split 3 0x923043a7a371 1 7 (-56386349537031) box27686_15_gram1284 box27686_15_gram1289
private theorem box27686_15_gram1283_checked : box27686_15_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1282_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1283_run box27686_15_gram1283_left_eq box27686_15_gram1283_right_eq box27686_15_gram1284_checked box27686_15_gram1289_checked

private def box27686_15_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1282_right.bind (run row27686Orientation.signs 6 0x95419230a2739143a3714371))).map Grid.toRows)
private def box27686_15_gram1296_run0 : Option (Grid 12) := box27686_15_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1296_run0_eq : (box27686_15_gram1282_right.bind (run row27686Orientation.signs 6 0x95419230a2739143a3714371)) = box27686_15_gram1296_run0 := by decide +kernel

private theorem box27686_15_gram1296_run : box27686_15_gram1282_right.bind (run row27686Orientation.signs 6 0x95419230a2739143a3714371) = box27686_15_gram1296_run0 :=
  box27686_15_gram1296_run0_eq

private def box27686_15_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1296_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1296_left : Option (Grid 12) := box27686_15_gram1296_leftRows.map Grid.ofRows
private theorem box27686_15_gram1296_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1296_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1296_left := by decide +kernel

private def box27686_15_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1296_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1296_right : Option (Grid 12) := box27686_15_gram1296_rightRows.map Grid.ofRows
private theorem box27686_15_gram1296_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1296_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1296_right := by decide +kernel

private def box27686_15_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1296_left.bind (run row27686Orientation.signs 27 0x804384a0804384a0804384a0804384a021303270537170515431403184a743a7a073807375a1a471a371637143713271873175317031))).map Grid.toRows)
private def box27686_15_gram1297_run0 : Option (Grid 12) := box27686_15_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1297_run0_eq : (box27686_15_gram1296_left.bind (run row27686Orientation.signs 27 0x804384a0804384a0804384a0804384a021303270537170515431403184a743a7a073807375a1a471a371637143713271873175317031)) = box27686_15_gram1297_run0 := by decide +kernel

private theorem box27686_15_gram1297_run : box27686_15_gram1296_left.bind (run row27686Orientation.signs 27 0x804384a0804384a0804384a0804384a021303270537170515431403184a743a7a073807375a1a471a371637143713271873175317031) = box27686_15_gram1297_run0 :=
  box27686_15_gram1297_run0_eq

private def box27686_15_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1297_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1297_left : Option (Grid 12) := box27686_15_gram1297_leftRows.map Grid.ofRows
private theorem box27686_15_gram1297_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1297_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1297_left := by decide +kernel

private def box27686_15_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1297_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1297_right : Option (Grid 12) := box27686_15_gram1297_rightRows.map Grid.ofRows
private theorem box27686_15_gram1297_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1297_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1297_right := by decide +kernel

private def box27686_15_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1297_left.bind (run row27686Orientation.signs 32 0x862182a0618086b960a996b882a796a561a5807387a195718741a621862182a08490a980a9409840954061a5819391439571435150314031a62184a06072615254715371435170518490a67597835273807387a175a154a1a471a271a05187a09840))).map Grid.toRows)
private def box27686_15_gram1298_run0 : Option (Grid 12) := box27686_15_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1298_run0_eq : (box27686_15_gram1297_left.bind (run row27686Orientation.signs 32 0x862182a0618086b960a996b882a796a561a5807387a195718741a621862182a08490a980a9409840954061a5819391439571435150314031a62184a06072615254715371435170518490a67597835273807387a175a154a1a471a271a05187a09840)) = box27686_15_gram1298_run0 := by decide +kernel

private def box27686_15_gram1298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1298_run0.bind (run row27686Orientation.signs 17 0x862182a0618086b960a996b882a796a561a5807387a195718741a621862182a08490))).map Grid.toRows)
private def box27686_15_gram1298_run32 : Option (Grid 12) := box27686_15_gram1298_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1298_run32_eq : (box27686_15_gram1298_run0.bind (run row27686Orientation.signs 17 0x862182a0618086b960a996b882a796a561a5807387a195718741a621862182a08490)) = box27686_15_gram1298_run32 := by decide +kernel

private theorem box27686_15_gram1298_run : box27686_15_gram1297_left.bind (run row27686Orientation.signs 49 0x862182a0618086b960a996b882a796a561a5807387a195718741a621862182a08490a980a9409840954061a5819391439571435150314031a62184a06072615254715371435170518490a67597835273807387a175a154a1a471a271a05187a09840) = box27686_15_gram1298_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862182a0618086b960a996b882a796a561a5807387a195718741a621862182a08490a980a9409840954061a5819391439571435150314031a62184a06072615254715371435170518490a67597835273807387a175a154a1a471a271a05187a09840 box27686_15_gram1298_run0_eq (box27686_15_gram1298_run32_eq)

def box27686_15_gram1298 : Tree 12 := .close 49 0x862182a0618086b960a996b882a796a561a5807387a195718741a621862182a08490a980a9409840954061a5819391439571435150314031a62184a06072615254715371435170518490a67597835273807387a175a154a1a471a271a05187a09840
private theorem box27686_15_gram1298_checked : box27686_15_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1297_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1298_run (by decide +kernel)

private def box27686_15_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1297_right.bind (run row27686Orientation.signs 32 0x826182a086b996b861a596a38193a6539843914380436352a271a3514351a621862184a082a03270a9402130632043a732a7a37581935273a07391438043615254715371a271a451a35143517051534154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0))).map Grid.toRows)
private def box27686_15_gram1299_run0 : Option (Grid 12) := box27686_15_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1299_run0_eq : (box27686_15_gram1297_right.bind (run row27686Orientation.signs 32 0x826182a086b996b861a596a38193a6539843914380436352a271a3514351a621862184a082a03270a9402130632043a732a7a37581935273a07391438043615254715371a271a451a35143517051534154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0)) = box27686_15_gram1299_run0 := by decide +kernel

private def box27686_15_gram1299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1299_run0.bind (run row27686Orientation.signs 30 0x826182a086b996b861a596a38193a6539843914380436352a271a3514351a621862184a082a03270a9402130632043a732a7a37581935273a0739143))).map Grid.toRows)
private def box27686_15_gram1299_run32 : Option (Grid 12) := box27686_15_gram1299_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1299_run32_eq : (box27686_15_gram1299_run0.bind (run row27686Orientation.signs 30 0x826182a086b996b861a596a38193a6539843914380436352a271a3514351a621862184a082a03270a9402130632043a732a7a37581935273a0739143)) = box27686_15_gram1299_run32 := by decide +kernel

private theorem box27686_15_gram1299_run : box27686_15_gram1297_right.bind (run row27686Orientation.signs 62 0x826182a086b996b861a596a38193a6539843914380436352a271a3514351a621862184a082a03270a9402130632043a732a7a37581935273a07391438043615254715371a271a451a35143517051534154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0) = box27686_15_gram1299_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x826182a086b996b861a596a38193a6539843914380436352a271a3514351a621862184a082a03270a9402130632043a732a7a37581935273a07391438043615254715371a271a451a35143517051534154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0 box27686_15_gram1299_run0_eq (box27686_15_gram1299_run32_eq)

def box27686_15_gram1299 : Tree 12 := .close 62 0x826182a086b996b861a596a38193a6539843914380436352a271a3514351a621862184a082a03270a9402130632043a732a7a37581935273a07391438043615254715371a271a451a35143517051534154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0
private theorem box27686_15_gram1299_checked : box27686_15_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1297_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1299_run (by decide +kernel)

def box27686_15_gram1297 : Tree 12 := .split 27 0x804384a0804384a0804384a0804384a021303270537170515431403184a743a7a073807375a1a471a371637143713271873175317031 1 10 (125781897624851) box27686_15_gram1298 box27686_15_gram1299
private theorem box27686_15_gram1297_checked : box27686_15_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1296_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1297_run box27686_15_gram1297_left_eq box27686_15_gram1297_right_eq box27686_15_gram1298_checked box27686_15_gram1299_checked

private def box27686_15_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1296_right.bind (run row27686Orientation.signs 3 0x327080737031))).map Grid.toRows)
private def box27686_15_gram1300_run0 : Option (Grid 12) := box27686_15_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1300_run0_eq : (box27686_15_gram1296_right.bind (run row27686Orientation.signs 3 0x327080737031)) = box27686_15_gram1300_run0 := by decide +kernel

private theorem box27686_15_gram1300_run : box27686_15_gram1296_right.bind (run row27686Orientation.signs 3 0x327080737031) = box27686_15_gram1300_run0 :=
  box27686_15_gram1300_run0_eq

private def box27686_15_gram1300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1300_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1300_left : Option (Grid 12) := box27686_15_gram1300_leftRows.map Grid.ofRows
private theorem box27686_15_gram1300_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1300_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1300_left := by decide +kernel

private def box27686_15_gram1300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1300_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1300_right : Option (Grid 12) := box27686_15_gram1300_rightRows.map Grid.ofRows
private theorem box27686_15_gram1300_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1300_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1300_right := by decide +kernel

private def box27686_15_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1300_left.bind (run row27686Orientation.signs 16 0x98a03270a940607287a154717051403143a7a67587a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_15_gram1301_run0 : Option (Grid 12) := box27686_15_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1301_run0_eq : (box27686_15_gram1300_left.bind (run row27686Orientation.signs 16 0x98a03270a940607287a154717051403143a7a67587a3a07375a1a471a371a051)) = box27686_15_gram1301_run0 := by decide +kernel

private theorem box27686_15_gram1301_run : box27686_15_gram1300_left.bind (run row27686Orientation.signs 16 0x98a03270a940607287a154717051403143a7a67587a3a07375a1a471a371a051) = box27686_15_gram1301_run0 :=
  box27686_15_gram1301_run0_eq

private def box27686_15_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1301_run0 0 0 3 7 (105154215565219) false).map Grid.toRows)
private def box27686_15_gram1301_left : Option (Grid 12) := box27686_15_gram1301_leftRows.map Grid.ofRows
private theorem box27686_15_gram1301_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1301_run0 0 0 3 7 (105154215565219) false = box27686_15_gram1301_left := by decide +kernel

private def box27686_15_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1301_run0 0 0 3 7 (105154215565219) true).map Grid.toRows)
private def box27686_15_gram1301_right : Option (Grid 12) := box27686_15_gram1301_rightRows.map Grid.ofRows
private theorem box27686_15_gram1301_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1301_run0 0 0 3 7 (105154215565219) true = box27686_15_gram1301_right := by decide +kernel

private def box27686_15_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1301_left.bind (run row27686Orientation.signs 32 0x98b6967586758621762182a0984061a5978385738073a65376929672635287a152a184a092a0a980a94021306320849381939783527380739543914390439571a2719741403160213270213043a732a787a39143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram1302_run0 : Option (Grid 12) := box27686_15_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1302_run0_eq : (box27686_15_gram1301_left.bind (run row27686Orientation.signs 32 0x98b6967586758621762182a0984061a5978385738073a65376929672635287a152a184a092a0a980a94021306320849381939783527380739543914390439571a2719741403160213270213043a732a787a39143a0726072a3715371437170313270)) = box27686_15_gram1302_run0 := by decide +kernel

private def box27686_15_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1302_run0.bind (run row27686Orientation.signs 17 0x98b6967586758621762182a0984061a5978385738073a65376929672635287a152a1))).map Grid.toRows)
private def box27686_15_gram1302_run32 : Option (Grid 12) := box27686_15_gram1302_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1302_run32_eq : (box27686_15_gram1302_run0.bind (run row27686Orientation.signs 17 0x98b6967586758621762182a0984061a5978385738073a65376929672635287a152a1)) = box27686_15_gram1302_run32 := by decide +kernel

private theorem box27686_15_gram1302_run : box27686_15_gram1301_left.bind (run row27686Orientation.signs 49 0x98b6967586758621762182a0984061a5978385738073a65376929672635287a152a184a092a0a980a94021306320849381939783527380739543914390439571a2719741403160213270213043a732a787a39143a0726072a3715371437170313270) = box27686_15_gram1302_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b6967586758621762182a0984061a5978385738073a65376929672635287a152a184a092a0a980a94021306320849381939783527380739543914390439571a2719741403160213270213043a732a787a39143a0726072a3715371437170313270 box27686_15_gram1302_run0_eq (box27686_15_gram1302_run32_eq)

def box27686_15_gram1302 : Tree 12 := .close 49 0x98b6967586758621762182a0984061a5978385738073a65376929672635287a152a184a092a0a980a94021306320849381939783527380739543914390439571a2719741403160213270213043a732a787a39143a0726072a3715371437170313270
private theorem box27686_15_gram1302_checked : box27686_15_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1301_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1302_run (by decide +kernel)

private def box27686_15_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1301_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896a561a58073984387a19571a621862184a082a0a980a9409840213084938193954391438043615252a19571a27184a03270213043a732a75273a0738073a3715371327197317031))).map Grid.toRows)
private def box27686_15_gram1303_run0 : Option (Grid 12) := box27686_15_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1303_run0_eq : (box27686_15_gram1301_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896a561a58073984387a19571a621862184a082a0a980a9409840213084938193954391438043615252a19571a27184a03270213043a732a75273a0738073a3715371327197317031)) = box27686_15_gram1303_run0 := by decide +kernel

private def box27686_15_gram1303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1303_run0.bind (run row27686Orientation.signs 10 0x76217680618086b960a996b896a561a580739843))).map Grid.toRows)
private def box27686_15_gram1303_run32 : Option (Grid 12) := box27686_15_gram1303_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1303_run32_eq : (box27686_15_gram1303_run0.bind (run row27686Orientation.signs 10 0x76217680618086b960a996b896a561a580739843)) = box27686_15_gram1303_run32 := by decide +kernel

private theorem box27686_15_gram1303_run : box27686_15_gram1301_right.bind (run row27686Orientation.signs 42 0x76217680618086b960a996b896a561a58073984387a19571a621862184a082a0a980a9409840213084938193954391438043615252a19571a27184a03270213043a732a75273a0738073a3715371327197317031) = box27686_15_gram1303_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x76217680618086b960a996b896a561a58073984387a19571a621862184a082a0a980a9409840213084938193954391438043615252a19571a27184a03270213043a732a75273a0738073a3715371327197317031 box27686_15_gram1303_run0_eq (box27686_15_gram1303_run32_eq)

def box27686_15_gram1303 : Tree 12 := .close 42 0x76217680618086b960a996b896a561a58073984387a19571a621862184a082a0a980a9409840213084938193954391438043615252a19571a27184a03270213043a732a75273a0738073a3715371327197317031
private theorem box27686_15_gram1303_checked : box27686_15_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1301_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1303_run (by decide +kernel)

def box27686_15_gram1301 : Tree 12 := .split 16 0x98a03270a940607287a154717051403143a7a67587a3a07375a1a471a371a051 3 7 (105154215565219) box27686_15_gram1302 box27686_15_gram1303
private theorem box27686_15_gram1301_checked : box27686_15_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1300_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1301_run box27686_15_gram1301_left_eq box27686_15_gram1301_right_eq box27686_15_gram1302_checked box27686_15_gram1303_checked

private def box27686_15_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1300_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675975395718621762182a0984095402130321021a761a58073975370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a27152717051403198a0a940213043a732a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_15_gram1304_run0 : Option (Grid 12) := box27686_15_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1304_run0_eq : (box27686_15_gram1300_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675975395718621762182a0984095402130321021a761a58073975370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a27152717051403198a0a940213043a732a787a3a07375a1a471a371)) = box27686_15_gram1304_run0 := by decide +kernel

private def box27686_15_gram1304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1304_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69675975395718621762182a0984095402130321021a761a58073975370a2))).map Grid.toRows)
private def box27686_15_gram1304_run32 : Option (Grid 12) := box27686_15_gram1304_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1304_run32_eq : (box27686_15_gram1304_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69675975395718621762182a0984095402130321021a761a58073975370a2)) = box27686_15_gram1304_run32 := by decide +kernel

private theorem box27686_15_gram1304_run : box27686_15_gram1300_right.bind (run row27686Orientation.signs 50 0x86b996b898b69675975395718621762182a0984095402130321021a761a58073975370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a27152717051403198a0a940213043a732a787a3a07375a1a471a371) = box27686_15_gram1304_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b69675975395718621762182a0984095402130321021a761a58073975370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a27152717051403198a0a940213043a732a787a3a07375a1a471a371 box27686_15_gram1304_run0_eq (box27686_15_gram1304_run32_eq)

def box27686_15_gram1304 : Tree 12 := .close 50 0x86b996b898b69675975395718621762182a0984095402130321021a761a58073975370a29571a271a0515031a62184a02130321021a78493807397539143a072615252a154715371a27152717051403198a0a940213043a732a787a3a07375a1a471a371
private theorem box27686_15_gram1304_checked : box27686_15_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1300_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1304_run (by decide +kernel)

def box27686_15_gram1300 : Tree 12 := .split 3 0x327080737031 1 10 (125781897624851) box27686_15_gram1301 box27686_15_gram1304
private theorem box27686_15_gram1300_checked : box27686_15_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1296_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1300_run box27686_15_gram1300_left_eq box27686_15_gram1300_right_eq box27686_15_gram1301_checked box27686_15_gram1304_checked

def box27686_15_gram1296 : Tree 12 := .split 6 0x95419230a2739143a3714371 1 7 (-56386349537031) box27686_15_gram1297 box27686_15_gram1300
private theorem box27686_15_gram1296_checked : box27686_15_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1282_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1296_run box27686_15_gram1296_left_eq box27686_15_gram1296_right_eq box27686_15_gram1297_checked box27686_15_gram1300_checked

def box27686_15_gram1282 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (99178382928233) box27686_15_gram1283 box27686_15_gram1296
theorem box27686_15_gram1282_checked : box27686_15_gram1282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1281_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1282_run box27686_15_gram1282_left_eq box27686_15_gram1282_right_eq box27686_15_gram1283_checked box27686_15_gram1296_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
