module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram986_left.bind (run row27686Orientation.signs 7 0x98309230807387a187a3a3717031))).map Grid.toRows)
private def box27686_18_gram987_run0 : Option (Grid 12) := box27686_18_gram987_run0Rows.map Grid.ofRows
private theorem box27686_18_gram987_run0_eq : (box27686_18_gram986_left.bind (run row27686Orientation.signs 7 0x98309230807387a187a3a3717031)) = box27686_18_gram987_run0 := by decide +kernel

private theorem box27686_18_gram987_run : box27686_18_gram986_left.bind (run row27686Orientation.signs 7 0x98309230807387a187a3a3717031) = box27686_18_gram987_run0 :=
  box27686_18_gram987_run0_eq

private def box27686_18_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram987_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram987_left : Option (Grid 12) := box27686_18_gram987_leftRows.map Grid.ofRows
private theorem box27686_18_gram987_left_eq : splitChild? row27686Orientation.signs box27686_18_gram987_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram987_left := by decide +kernel

private def box27686_18_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram987_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram987_right : Option (Grid 12) := box27686_18_gram987_rightRows.map Grid.ofRows
private theorem box27686_18_gram987_right_eq : splitChild? row27686Orientation.signs box27686_18_gram987_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram987_right := by decide +kernel

private def box27686_18_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram987_left.bind (run row27686Orientation.signs 16 0x403198404371403184a0849084a743a7a07380739143a072a471a37143717031))).map Grid.toRows)
private def box27686_18_gram988_run0 : Option (Grid 12) := box27686_18_gram988_run0Rows.map Grid.ofRows
private theorem box27686_18_gram988_run0_eq : (box27686_18_gram987_left.bind (run row27686Orientation.signs 16 0x403198404371403184a0849084a743a7a07380739143a072a471a37143717031)) = box27686_18_gram988_run0 := by decide +kernel

private theorem box27686_18_gram988_run : box27686_18_gram987_left.bind (run row27686Orientation.signs 16 0x403198404371403184a0849084a743a7a07380739143a072a471a37143717031) = box27686_18_gram988_run0 :=
  box27686_18_gram988_run0_eq

private def box27686_18_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram988_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram988_left : Option (Grid 12) := box27686_18_gram988_leftRows.map Grid.ofRows
private theorem box27686_18_gram988_left_eq : splitChild? row27686Orientation.signs box27686_18_gram988_run0 0 0 1 10 (103808708221115) false = box27686_18_gram988_left := by decide +kernel

private def box27686_18_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram988_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram988_right : Option (Grid 12) := box27686_18_gram988_rightRows.map Grid.ofRows
private theorem box27686_18_gram988_right_eq : splitChild? row27686Orientation.signs box27686_18_gram988_run0 0 0 1 10 (103808708221115) true = box27686_18_gram988_right := by decide +kernel

private def box27686_18_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram988_left.bind (run row27686Orientation.signs 32 0xb3989174b7938193978387a19840b398917497838173807387a1847184909840819391749783807387a1847181939174978387a181939174978387a184a181939174978387a18193547184a0849098409174978387a175a1a471))).map Grid.toRows)
private def box27686_18_gram989_run0 : Option (Grid 12) := box27686_18_gram989_run0Rows.map Grid.ofRows
private theorem box27686_18_gram989_run0_eq : (box27686_18_gram988_left.bind (run row27686Orientation.signs 32 0xb3989174b7938193978387a19840b398917497838173807387a1847184909840819391749783807387a1847181939174978387a181939174978387a184a181939174978387a18193547184a0849098409174978387a175a1a471)) = box27686_18_gram989_run0 := by decide +kernel

private def box27686_18_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram989_run0.bind (run row27686Orientation.signs 13 0xb3989174b7938193978387a19840b398917497838173807387a1))).map Grid.toRows)
private def box27686_18_gram989_run32 : Option (Grid 12) := box27686_18_gram989_run32Rows.map Grid.ofRows
private theorem box27686_18_gram989_run32_eq : (box27686_18_gram989_run0.bind (run row27686Orientation.signs 13 0xb3989174b7938193978387a19840b398917497838173807387a1)) = box27686_18_gram989_run32 := by decide +kernel

private theorem box27686_18_gram989_run : box27686_18_gram988_left.bind (run row27686Orientation.signs 45 0xb3989174b7938193978387a19840b398917497838173807387a1847184909840819391749783807387a1847181939174978387a181939174978387a184a181939174978387a18193547184a0849098409174978387a175a1a471) = box27686_18_gram989_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb3989174b7938193978387a19840b398917497838173807387a1847184909840819391749783807387a1847181939174978387a181939174978387a184a181939174978387a18193547184a0849098409174978387a175a1a471 box27686_18_gram989_run0_eq (box27686_18_gram989_run32_eq)

private def box27686_18_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram989_run32 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram989_left : Option (Grid 12) := box27686_18_gram989_leftRows.map Grid.ofRows
private theorem box27686_18_gram989_left_eq : splitChild? row27686Orientation.signs box27686_18_gram989_run32 0 0 3 7 (94163367185730) false = box27686_18_gram989_left := by decide +kernel

private def box27686_18_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram989_run32 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram989_right : Option (Grid 12) := box27686_18_gram989_rightRows.map Grid.ofRows
private theorem box27686_18_gram989_right_eq : splitChild? row27686Orientation.signs box27686_18_gram989_run32 0 0 3 7 (94163367185730) true = box27686_18_gram989_right := by decide +kernel

private def box27686_18_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram989_left.bind (run row27686Orientation.signs 32 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b7819541973192a09840b597b297b197a974917481939783917381738073b79287a1b78140819571847195419731903192a08490b297b184a974917481939783a273527391738173217387a1b78184719731903192a084903270b184a97491748193a9839783b183a27391738173a0738073a07287a18471a3715371703184903270))).map Grid.toRows)
private def box27686_18_gram990_run0 : Option (Grid 12) := box27686_18_gram990_run0Rows.map Grid.ofRows
private theorem box27686_18_gram990_run0_eq : (box27686_18_gram989_left.bind (run row27686Orientation.signs 32 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b7819541973192a09840b597b297b197a974917481939783917381738073b79287a1b78140819571847195419731903192a08490b297b184a974917481939783a273527391738173217387a1b78184719731903192a084903270b184a97491748193a9839783b183a27391738173a0738073a07287a18471a3715371703184903270)) = box27686_18_gram990_run0 := by decide +kernel

private def box27686_18_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram990_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b7819541973192a09840b597b297b197a974917481939783917381738073b79287a1b78140819571847195419731903192a08490b297b184a974917481939783a273))).map Grid.toRows)
private def box27686_18_gram990_run32 : Option (Grid 12) := box27686_18_gram990_run32Rows.map Grid.ofRows
private theorem box27686_18_gram990_run32_eq : (box27686_18_gram990_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b7819541973192a09840b597b297b197a974917481939783917381738073b79287a1b78140819571847195419731903192a08490b297b184a974917481939783a273)) = box27686_18_gram990_run32 := by decide +kernel

private def box27686_18_gram990_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram990_run32.bind (run row27686Orientation.signs 19 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b781))).map Grid.toRows)
private def box27686_18_gram990_run64 : Option (Grid 12) := box27686_18_gram990_run64Rows.map Grid.ofRows
private theorem box27686_18_gram990_run64_eq : (box27686_18_gram990_run32.bind (run row27686Orientation.signs 19 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b781)) = box27686_18_gram990_run64 := by decide +kernel

private theorem box27686_18_gram990_run : box27686_18_gram989_left.bind (run row27686Orientation.signs 83 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b7819541973192a09840b597b297b197a974917481939783917381738073b79287a1b78140819571847195419731903192a08490b297b184a974917481939783a273527391738173217387a1b78184719731903192a084903270b184a97491748193a9839783b183a27391738173a0738073a07287a18471a3715371703184903270) = box27686_18_gram990_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b7819541973192a09840b597b297b197a974917481939783917381738073b79287a1b78140819571847195419731903192a08490b297b184a974917481939783a273527391738173217387a1b78184719731903192a084903270b184a97491748193a9839783b183a27391738173a0738073a07287a18471a3715371703184903270 box27686_18_gram990_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b7819541973192a09840b597b297b197a974917481939783917381738073b79287a1b78140819571847195419731903192a08490b297b184a974917481939783a273 box27686_18_gram990_run32_eq (box27686_18_gram990_run64_eq))

def box27686_18_gram990 : Tree 12 := .close 83 0xb265b253b562b281b398b597b297b19752b6b265917481939783827391738173b79287a1b7819541973192a09840b597b297b197a974917481939783917381738073b79287a1b78140819571847195419731903192a08490b297b184a974917481939783a273527391738173217387a1b78184719731903192a084903270b184a97491748193a9839783b183a27391738173a0738073a07287a18471a3715371703184903270
private theorem box27686_18_gram990_checked : box27686_18_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram989_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram990_run (by decide +kernel)

private def box27686_18_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram989_right.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a0b198b597b297b197917481939783827391738173b79287a1b78195719541973192a0a9409840b197917481939783a273527391738173217387a1b78140818471973190313270b18491748193a9839783b18391738173a0738073a07287a1a371537187317031))).map Grid.toRows)
private def box27686_18_gram991_run0 : Option (Grid 12) := box27686_18_gram991_run0Rows.map Grid.ofRows
private theorem box27686_18_gram991_run0_eq : (box27686_18_gram989_right.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a0b198b597b297b197917481939783827391738173b79287a1b78195719541973192a0a9409840b197917481939783a273527391738173217387a1b78140818471973190313270b18491748193a9839783b18391738173a0738073a07287a1a371537187317031)) = box27686_18_gram991_run0 := by decide +kernel

private def box27686_18_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram991_run0.bind (run row27686Orientation.signs 24 0x52b6b265b562b28182a0b198b597b297b197917481939783827391738173b79287a1b78195719541973192a0a9409840))).map Grid.toRows)
private def box27686_18_gram991_run32 : Option (Grid 12) := box27686_18_gram991_run32Rows.map Grid.ofRows
private theorem box27686_18_gram991_run32_eq : (box27686_18_gram991_run0.bind (run row27686Orientation.signs 24 0x52b6b265b562b28182a0b198b597b297b197917481939783827391738173b79287a1b78195719541973192a0a9409840)) = box27686_18_gram991_run32 := by decide +kernel

private theorem box27686_18_gram991_run : box27686_18_gram989_right.bind (run row27686Orientation.signs 56 0x52b6b265b562b28182a0b198b597b297b197917481939783827391738173b79287a1b78195719541973192a0a9409840b197917481939783a273527391738173217387a1b78140818471973190313270b18491748193a9839783b18391738173a0738073a07287a1a371537187317031) = box27686_18_gram991_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b265b562b28182a0b198b597b297b197917481939783827391738173b79287a1b78195719541973192a0a9409840b197917481939783a273527391738173217387a1b78140818471973190313270b18491748193a9839783b18391738173a0738073a07287a1a371537187317031 box27686_18_gram991_run0_eq (box27686_18_gram991_run32_eq)

def box27686_18_gram991 : Tree 12 := .close 56 0x52b6b265b562b28182a0b198b597b297b197917481939783827391738173b79287a1b78195719541973192a0a9409840b197917481939783a273527391738173217387a1b78140818471973190313270b18491748193a9839783b18391738173a0738073a07287a1a371537187317031
private theorem box27686_18_gram991_checked : box27686_18_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram989_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram991_run (by decide +kernel)

def box27686_18_gram989 : Tree 12 := .split 45 0xb3989174b7938193978387a19840b398917497838173807387a1847184909840819391749783807387a1847181939174978387a181939174978387a184a181939174978387a18193547184a0849098409174978387a175a1a471 3 7 (94163367185730) box27686_18_gram990 box27686_18_gram991
private theorem box27686_18_gram989_checked : box27686_18_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram988_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram989_run box27686_18_gram989_left_eq box27686_18_gram989_right_eq box27686_18_gram990_checked box27686_18_gram991_checked

private def box27686_18_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram988_right.bind (run row27686Orientation.signs 5 0x984087a175a154a1a471))).map Grid.toRows)
private def box27686_18_gram992_run0 : Option (Grid 12) := box27686_18_gram992_run0Rows.map Grid.ofRows
private theorem box27686_18_gram992_run0_eq : (box27686_18_gram988_right.bind (run row27686Orientation.signs 5 0x984087a175a154a1a471)) = box27686_18_gram992_run0 := by decide +kernel

private theorem box27686_18_gram992_run : box27686_18_gram988_right.bind (run row27686Orientation.signs 5 0x984087a175a154a1a471) = box27686_18_gram992_run0 :=
  box27686_18_gram992_run0_eq

private def box27686_18_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram992_run0 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram992_left : Option (Grid 12) := box27686_18_gram992_leftRows.map Grid.ofRows
private theorem box27686_18_gram992_left_eq : splitChild? row27686Orientation.signs box27686_18_gram992_run0 0 0 3 7 (94163367185730) false = box27686_18_gram992_left := by decide +kernel

private def box27686_18_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram992_run0 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram992_right : Option (Grid 12) := box27686_18_gram992_rightRows.map Grid.ofRows
private theorem box27686_18_gram992_right_eq : splitChild? row27686Orientation.signs box27686_18_gram992_run0 0 0 3 7 (94163367185730) true = box27686_18_gram992_right := by decide +kernel

private def box27686_18_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram992_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671762196b861a5a621862161a5a62161a5a653635298406372957184a0827380737692967287a1954192a0a94081939783a273527321739843914387a1403184a0327043a784938193a983a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram993_run0 : Option (Grid 12) := box27686_18_gram993_run0Rows.map Grid.ofRows
private theorem box27686_18_gram993_run0_eq : (box27686_18_gram992_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671762196b861a5a621862161a5a62161a5a653635298406372957184a0827380737692967287a1954192a0a94081939783a273527321739843914387a1403184a0327043a784938193a983a07380739143a072a371537143717031)) = box27686_18_gram993_run0 := by decide +kernel

private def box27686_18_gram993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram993_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675637596718671762196b861a5a621862161a5a62161a5a6536352984063729571))).map Grid.toRows)
private def box27686_18_gram993_run32 : Option (Grid 12) := box27686_18_gram993_run32Rows.map Grid.ofRows
private theorem box27686_18_gram993_run32_eq : (box27686_18_gram993_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675637596718671762196b861a5a621862161a5a62161a5a6536352984063729571)) = box27686_18_gram993_run32 := by decide +kernel

private theorem box27686_18_gram993_run : box27686_18_gram992_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b69675637596718671762196b861a5a621862161a5a62161a5a653635298406372957184a0827380737692967287a1954192a0a94081939783a273527321739843914387a1403184a0327043a784938193a983a07380739143a072a371537143717031) = box27686_18_gram993_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b69675637596718671762196b861a5a621862161a5a62161a5a653635298406372957184a0827380737692967287a1954192a0a94081939783a273527321739843914387a1403184a0327043a784938193a983a07380739143a072a371537143717031 box27686_18_gram993_run0_eq (box27686_18_gram993_run32_eq)

def box27686_18_gram993 : Tree 12 := .close 53 0x63b996b8b39898b69675637596718671762196b861a5a621862161a5a62161a5a653635298406372957184a0827380737692967287a1954192a0a94081939783a273527321739843914387a1403184a0327043a784938193a983a07380739143a072a371537143717031
private theorem box27686_18_gram993_checked : box27686_18_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram992_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram993_run (by decide +kernel)

private def box27686_18_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram992_right.bind (run row27686Orientation.signs 15 0x403192a03270a940632043a732a7a9839783a273a0736072a37170313270))).map Grid.toRows)
private def box27686_18_gram994_run0 : Option (Grid 12) := box27686_18_gram994_run0Rows.map Grid.ofRows
private theorem box27686_18_gram994_run0_eq : (box27686_18_gram992_right.bind (run row27686Orientation.signs 15 0x403192a03270a940632043a732a7a9839783a273a0736072a37170313270)) = box27686_18_gram994_run0 := by decide +kernel

private theorem box27686_18_gram994_run : box27686_18_gram992_right.bind (run row27686Orientation.signs 15 0x403192a03270a940632043a732a7a9839783a273a0736072a37170313270) = box27686_18_gram994_run0 :=
  box27686_18_gram994_run0_eq

private def box27686_18_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram994_run0 0 0 1 7 (-40565542867458) false).map Grid.toRows)
private def box27686_18_gram994_left : Option (Grid 12) := box27686_18_gram994_leftRows.map Grid.ofRows
private theorem box27686_18_gram994_left_eq : splitChild? row27686Orientation.signs box27686_18_gram994_run0 0 0 1 7 (-40565542867458) false = box27686_18_gram994_left := by decide +kernel

private def box27686_18_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram994_run0 0 0 1 7 (-40565542867458) true).map Grid.toRows)
private def box27686_18_gram994_right : Option (Grid 12) := box27686_18_gram994_rightRows.map Grid.ofRows
private theorem box27686_18_gram994_right_eq : splitChild? row27686Orientation.signs box27686_18_gram994_run0 0 0 1 7 (-40565542867458) true = box27686_18_gram994_right := by decide +kernel

private def box27686_18_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram994_left.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b864a5a685617586738573a27361738073a653984376929672635287a185715371973184a092a03270a94032a787a38193a9839783a2735273a0738073914390437692a072607287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_18_gram995_run0 : Option (Grid 12) := box27686_18_gram995_run0Rows.map Grid.ofRows
private theorem box27686_18_gram995_run0_eq : (box27686_18_gram994_left.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b864a5a685617586738573a27361738073a653984376929672635287a185715371973184a092a03270a94032a787a38193a9839783a2735273a0738073914390437692a072607287a175a1a471a3716371537143717031)) = box27686_18_gram995_run0 := by decide +kernel

private def box27686_18_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram995_run0.bind (run row27686Orientation.signs 21 0x64a06490a68096806480a620861086b960a996b864a5a685617586738573a27361738073a65398437692))).map Grid.toRows)
private def box27686_18_gram995_run32 : Option (Grid 12) := box27686_18_gram995_run32Rows.map Grid.ofRows
private theorem box27686_18_gram995_run32_eq : (box27686_18_gram995_run0.bind (run row27686Orientation.signs 21 0x64a06490a68096806480a620861086b960a996b864a5a685617586738573a27361738073a65398437692)) = box27686_18_gram995_run32 := by decide +kernel

private theorem box27686_18_gram995_run : box27686_18_gram994_left.bind (run row27686Orientation.signs 53 0x64a06490a68096806480a620861086b960a996b864a5a685617586738573a27361738073a653984376929672635287a185715371973184a092a03270a94032a787a38193a9839783a2735273a0738073914390437692a072607287a175a1a471a3716371537143717031) = box27686_18_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x64a06490a68096806480a620861086b960a996b864a5a685617586738573a27361738073a653984376929672635287a185715371973184a092a03270a94032a787a38193a9839783a2735273a0738073914390437692a072607287a175a1a471a3716371537143717031 box27686_18_gram995_run0_eq (box27686_18_gram995_run32_eq)

def box27686_18_gram995 : Tree 12 := .close 53 0x64a06490a68096806480a620861086b960a996b864a5a685617586738573a27361738073a653984376929672635287a185715371973184a092a03270a94032a787a38193a9839783a2735273a0738073914390437692a072607287a175a1a471a3716371537143717031
private theorem box27686_18_gram995_checked : box27686_18_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram995_run (by decide +kernel)

private def box27686_18_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram994_right.bind (run row27686Orientation.signs 32 0x86428432647142718261762184a0648086b996b842a786a561a5827321738073a653984396726472635287a1857153719731403184a092a042a0327032a787a384938193a983a2735273a0738073914390437692a072607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_18_gram996_run0 : Option (Grid 12) := box27686_18_gram996_run0Rows.map Grid.ofRows
private theorem box27686_18_gram996_run0_eq : (box27686_18_gram994_right.bind (run row27686Orientation.signs 32 0x86428432647142718261762184a0648086b996b842a786a561a5827321738073a653984396726472635287a1857153719731403184a092a042a0327032a787a384938193a983a2735273a0738073914390437692a072607275a1a471a371537143717031)) = box27686_18_gram996_run0 := by decide +kernel

private def box27686_18_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram996_run0.bind (run row27686Orientation.signs 18 0x86428432647142718261762184a0648086b996b842a786a561a5827321738073a6539843))).map Grid.toRows)
private def box27686_18_gram996_run32 : Option (Grid 12) := box27686_18_gram996_run32Rows.map Grid.ofRows
private theorem box27686_18_gram996_run32_eq : (box27686_18_gram996_run0.bind (run row27686Orientation.signs 18 0x86428432647142718261762184a0648086b996b842a786a561a5827321738073a6539843)) = box27686_18_gram996_run32 := by decide +kernel

private theorem box27686_18_gram996_run : box27686_18_gram994_right.bind (run row27686Orientation.signs 50 0x86428432647142718261762184a0648086b996b842a786a561a5827321738073a653984396726472635287a1857153719731403184a092a042a0327032a787a384938193a983a2735273a0738073914390437692a072607275a1a471a371537143717031) = box27686_18_gram996_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86428432647142718261762184a0648086b996b842a786a561a5827321738073a653984396726472635287a1857153719731403184a092a042a0327032a787a384938193a983a2735273a0738073914390437692a072607275a1a471a371537143717031 box27686_18_gram996_run0_eq (box27686_18_gram996_run32_eq)

def box27686_18_gram996 : Tree 12 := .close 50 0x86428432647142718261762184a0648086b996b842a786a561a5827321738073a653984396726472635287a1857153719731403184a092a042a0327032a787a384938193a983a2735273a0738073914390437692a072607275a1a471a371537143717031
private theorem box27686_18_gram996_checked : box27686_18_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram996_run (by decide +kernel)

def box27686_18_gram994 : Tree 12 := .split 15 0x403192a03270a940632043a732a7a9839783a273a0736072a37170313270 1 7 (-40565542867458) box27686_18_gram995 box27686_18_gram996
private theorem box27686_18_gram994_checked : box27686_18_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram992_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram994_run box27686_18_gram994_left_eq box27686_18_gram994_right_eq box27686_18_gram995_checked box27686_18_gram996_checked

def box27686_18_gram992 : Tree 12 := .split 5 0x984087a175a154a1a471 3 7 (94163367185730) box27686_18_gram993 box27686_18_gram994
private theorem box27686_18_gram992_checked : box27686_18_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram988_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram992_run box27686_18_gram992_left_eq box27686_18_gram992_right_eq box27686_18_gram993_checked box27686_18_gram994_checked

def box27686_18_gram988 : Tree 12 := .split 16 0x403198404371403184a0849084a743a7a07380739143a072a471a37143717031 1 10 (103808708221115) box27686_18_gram989 box27686_18_gram992
private theorem box27686_18_gram988_checked : box27686_18_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram987_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram988_run box27686_18_gram988_left_eq box27686_18_gram988_right_eq box27686_18_gram989_checked box27686_18_gram992_checked

private def box27686_18_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram987_right.bind (run row27686Orientation.signs 5 0x3270a983a07254717031))).map Grid.toRows)
private def box27686_18_gram997_run0 : Option (Grid 12) := box27686_18_gram997_run0Rows.map Grid.ofRows
private theorem box27686_18_gram997_run0_eq : (box27686_18_gram987_right.bind (run row27686Orientation.signs 5 0x3270a983a07254717031)) = box27686_18_gram997_run0 := by decide +kernel

private theorem box27686_18_gram997_run : box27686_18_gram987_right.bind (run row27686Orientation.signs 5 0x3270a983a07254717031) = box27686_18_gram997_run0 :=
  box27686_18_gram997_run0_eq

private def box27686_18_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram997_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram997_left : Option (Grid 12) := box27686_18_gram997_leftRows.map Grid.ofRows
private theorem box27686_18_gram997_left_eq : splitChild? row27686Orientation.signs box27686_18_gram997_run0 0 0 1 10 (103808708221115) false = box27686_18_gram997_left := by decide +kernel

private def box27686_18_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram997_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram997_right : Option (Grid 12) := box27686_18_gram997_rightRows.map Grid.ofRows
private theorem box27686_18_gram997_right_eq : splitChild? row27686Orientation.signs box27686_18_gram997_run0 0 0 1 10 (103808708221115) true = box27686_18_gram997_right := by decide +kernel

private def box27686_18_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram997_left.bind (run row27686Orientation.signs 7 0x765363206072547175a154a1a471))).map Grid.toRows)
private def box27686_18_gram998_run0 : Option (Grid 12) := box27686_18_gram998_run0Rows.map Grid.ofRows
private theorem box27686_18_gram998_run0_eq : (box27686_18_gram997_left.bind (run row27686Orientation.signs 7 0x765363206072547175a154a1a471)) = box27686_18_gram998_run0 := by decide +kernel

private theorem box27686_18_gram998_run : box27686_18_gram997_left.bind (run row27686Orientation.signs 7 0x765363206072547175a154a1a471) = box27686_18_gram998_run0 :=
  box27686_18_gram998_run0_eq

private def box27686_18_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram998_run0 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram998_left : Option (Grid 12) := box27686_18_gram998_leftRows.map Grid.ofRows
private theorem box27686_18_gram998_left_eq : splitChild? row27686Orientation.signs box27686_18_gram998_run0 0 0 3 7 (94163367185730) false = box27686_18_gram998_left := by decide +kernel

private def box27686_18_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram998_run0 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram998_right : Option (Grid 12) := box27686_18_gram998_rightRows.map Grid.ofRows
private theorem box27686_18_gram998_right_eq : splitChild? row27686Orientation.signs box27686_18_gram998_run0 0 0 3 7 (94163367185730) true = box27686_18_gram998_right := by decide +kernel

private def box27686_18_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram998_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386717621984096b88675617584a186719541762184a0983061a58573817321738073a65376539143635287a14051503184903270632043a787a35273a07350736072a371537170313270))).map Grid.toRows)
private def box27686_18_gram999_run0 : Option (Grid 12) := box27686_18_gram999_run0Rows.map Grid.ofRows
private theorem box27686_18_gram999_run0_eq : (box27686_18_gram998_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386717621984096b88675617584a186719541762184a0983061a58573817321738073a65376539143635287a14051503184903270632043a787a35273a07350736072a371537170313270)) = box27686_18_gram999_run0 := by decide +kernel

private def box27686_18_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram999_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675978386717621984096b88675))).map Grid.toRows)
private def box27686_18_gram999_run32 : Option (Grid 12) := box27686_18_gram999_run32Rows.map Grid.ofRows
private theorem box27686_18_gram999_run32_eq : (box27686_18_gram999_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675978386717621984096b88675)) = box27686_18_gram999_run32 := by decide +kernel

private theorem box27686_18_gram999_run : box27686_18_gram998_left.bind (run row27686Orientation.signs 42 0x86b996b898b69675978386717621984096b88675617584a186719541762184a0983061a58573817321738073a65376539143635287a14051503184903270632043a787a35273a07350736072a371537170313270) = box27686_18_gram999_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b69675978386717621984096b88675617584a186719541762184a0983061a58573817321738073a65376539143635287a14051503184903270632043a787a35273a07350736072a371537170313270 box27686_18_gram999_run0_eq (box27686_18_gram999_run32_eq)

def box27686_18_gram999 : Tree 12 := .close 42 0x86b996b898b69675978386717621984096b88675617584a186719541762184a0983061a58573817321738073a65376539143635287a14051503184903270632043a787a35273a07350736072a371537170313270
private theorem box27686_18_gram999_checked : box27686_18_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram998_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram999_run (by decide +kernel)

private def box27686_18_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram998_right.bind (run row27686Orientation.signs 17 0x817387a140516320a2735273817387a150a1327043a75073a0726072a37153717031))).map Grid.toRows)
private def box27686_18_gram1000_run0 : Option (Grid 12) := box27686_18_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1000_run0_eq : (box27686_18_gram998_right.bind (run row27686Orientation.signs 17 0x817387a140516320a2735273817387a150a1327043a75073a0726072a37153717031)) = box27686_18_gram1000_run0 := by decide +kernel

private theorem box27686_18_gram1000_run : box27686_18_gram998_right.bind (run row27686Orientation.signs 17 0x817387a140516320a2735273817387a150a1327043a75073a0726072a37153717031) = box27686_18_gram1000_run0 :=
  box27686_18_gram1000_run0_eq

private def box27686_18_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1000_run0 0 0 1 7 (-29066785530429) false).map Grid.toRows)
private def box27686_18_gram1000_left : Option (Grid 12) := box27686_18_gram1000_leftRows.map Grid.ofRows
private theorem box27686_18_gram1000_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1000_run0 0 0 1 7 (-29066785530429) false = box27686_18_gram1000_left := by decide +kernel

private def box27686_18_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1000_run0 0 0 1 7 (-29066785530429) true).map Grid.toRows)
private def box27686_18_gram1000_right : Option (Grid 12) := box27686_18_gram1000_rightRows.map Grid.ofRows
private theorem box27686_18_gram1000_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1000_run0 0 0 1 7 (-29066785530429) true = box27686_18_gram1000_right := by decide +kernel

private def box27686_18_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1000_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783867385739753984395435471537143719541762198a084a021a0a94043a761a587a32173a0738073a6537653635275a1a471a371637153717031))).map Grid.toRows)
private def box27686_18_gram1001_run0 : Option (Grid 12) := box27686_18_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1001_run0_eq : (box27686_18_gram1000_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783867385739753984395435471537143719541762198a084a021a0a94043a761a587a32173a0738073a6537653635275a1a471a371637153717031)) = box27686_18_gram1001_run0 := by decide +kernel

private def box27686_18_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1001_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_18_gram1001_run32 : Option (Grid 12) := box27686_18_gram1001_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1001_run32_eq : (box27686_18_gram1001_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_18_gram1001_run32 := by decide +kernel

private theorem box27686_18_gram1001_run : box27686_18_gram1000_left.bind (run row27686Orientation.signs 37 0x63b996b8b39898b69675867563759783867385739753984395435471537143719541762198a084a021a0a94043a761a587a32173a0738073a6537653635275a1a471a371637153717031) = box27686_18_gram1001_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b69675867563759783867385739753984395435471537143719541762198a084a021a0a94043a761a587a32173a0738073a6537653635275a1a471a371637153717031 box27686_18_gram1001_run0_eq (box27686_18_gram1001_run32_eq)

def box27686_18_gram1001 : Tree 12 := .close 37 0x63b996b8b39898b69675867563759783867385739753984395435471537143719541762198a084a021a0a94043a761a587a32173a0738073a6537653635275a1a471a371637153717031
private theorem box27686_18_gram1001_checked : box27686_18_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1000_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1001_run (by decide +kernel)

private def box27686_18_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1000_right.bind (run row27686Orientation.signs 32 0x649096806480984086b996b860a898b664a5a68596758675978385738073607287a1a67186715371405195415031762198a084a021a0a94061a587a3a27381732173a0738073a65376539143a072635287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_18_gram1002_run0 : Option (Grid 12) := box27686_18_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1002_run0_eq : (box27686_18_gram1000_right.bind (run row27686Orientation.signs 32 0x649096806480984086b996b860a898b664a5a68596758675978385738073607287a1a67186715371405195415031762198a084a021a0a94061a587a3a27381732173a0738073a65376539143a072635287a175a1a4715471a371537143717031)) = box27686_18_gram1002_run0 := by decide +kernel

private def box27686_18_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1002_run0.bind (run row27686Orientation.signs 16 0x649096806480984086b996b860a898b664a5a685967586759783857380736072))).map Grid.toRows)
private def box27686_18_gram1002_run32 : Option (Grid 12) := box27686_18_gram1002_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1002_run32_eq : (box27686_18_gram1002_run0.bind (run row27686Orientation.signs 16 0x649096806480984086b996b860a898b664a5a685967586759783857380736072)) = box27686_18_gram1002_run32 := by decide +kernel

private theorem box27686_18_gram1002_run : box27686_18_gram1000_right.bind (run row27686Orientation.signs 48 0x649096806480984086b996b860a898b664a5a68596758675978385738073607287a1a67186715371405195415031762198a084a021a0a94061a587a3a27381732173a0738073a65376539143a072635287a175a1a4715471a371537143717031) = box27686_18_gram1002_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x649096806480984086b996b860a898b664a5a68596758675978385738073607287a1a67186715371405195415031762198a084a021a0a94061a587a3a27381732173a0738073a65376539143a072635287a175a1a4715471a371537143717031 box27686_18_gram1002_run0_eq (box27686_18_gram1002_run32_eq)

def box27686_18_gram1002 : Tree 12 := .close 48 0x649096806480984086b996b860a898b664a5a68596758675978385738073607287a1a67186715371405195415031762198a084a021a0a94061a587a3a27381732173a0738073a65376539143a072635287a175a1a4715471a371537143717031
private theorem box27686_18_gram1002_checked : box27686_18_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1000_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1002_run (by decide +kernel)

def box27686_18_gram1000 : Tree 12 := .split 17 0x817387a140516320a2735273817387a150a1327043a75073a0726072a37153717031 1 7 (-29066785530429) box27686_18_gram1001 box27686_18_gram1002
private theorem box27686_18_gram1000_checked : box27686_18_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram998_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1000_run box27686_18_gram1000_left_eq box27686_18_gram1000_right_eq box27686_18_gram1001_checked box27686_18_gram1002_checked

def box27686_18_gram998 : Tree 12 := .split 7 0x765363206072547175a154a1a471 3 7 (94163367185730) box27686_18_gram999 box27686_18_gram1000
private theorem box27686_18_gram998_checked : box27686_18_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram997_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram998_run box27686_18_gram998_left_eq box27686_18_gram998_right_eq box27686_18_gram999_checked box27686_18_gram1000_checked

private def box27686_18_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram997_right.bind (run row27686Orientation.signs 13 0x76536320607240515031537187a3507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_18_gram1003_run0 : Option (Grid 12) := box27686_18_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1003_run0_eq : (box27686_18_gram997_right.bind (run row27686Orientation.signs 13 0x76536320607240515031537187a3507375a154a150a1a471a371)) = box27686_18_gram1003_run0 := by decide +kernel

private theorem box27686_18_gram1003_run : box27686_18_gram997_right.bind (run row27686Orientation.signs 13 0x76536320607240515031537187a3507375a154a150a1a471a371) = box27686_18_gram1003_run0 :=
  box27686_18_gram1003_run0_eq

private def box27686_18_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1003_run0 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram1003_left : Option (Grid 12) := box27686_18_gram1003_leftRows.map Grid.ofRows
private theorem box27686_18_gram1003_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1003_run0 0 0 3 7 (94163367185730) false = box27686_18_gram1003_left := by decide +kernel

private def box27686_18_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1003_run0 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram1003_right : Option (Grid 12) := box27686_18_gram1003_rightRows.map Grid.ofRows
private theorem box27686_18_gram1003_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1003_run0 0 0 3 7 (94163367185730) true = box27686_18_gram1003_right := by decide +kernel

private def box27686_18_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1003_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984096b8867561759783954185418621762184a0984061a58573817321738073a65376539143635284a084903270632043a787a382735273a0736072a371537170313270))).map Grid.toRows)
private def box27686_18_gram1004_run0 : Option (Grid 12) := box27686_18_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1004_run0_eq : (box27686_18_gram1003_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984096b8867561759783954185418621762184a0984061a58573817321738073a65376539143635284a084903270632043a787a382735273a0736072a371537170313270)) = box27686_18_gram1004_run0 := by decide +kernel

private def box27686_18_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1004_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6967586717621984096b8))).map Grid.toRows)
private def box27686_18_gram1004_run32 : Option (Grid 12) := box27686_18_gram1004_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1004_run32_eq : (box27686_18_gram1004_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6967586717621984096b8)) = box27686_18_gram1004_run32 := by decide +kernel

private theorem box27686_18_gram1004_run : box27686_18_gram1003_left.bind (run row27686Orientation.signs 40 0x86b996b898b6967586717621984096b8867561759783954185418621762184a0984061a58573817321738073a65376539143635284a084903270632043a787a382735273a0736072a371537170313270) = box27686_18_gram1004_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b6967586717621984096b8867561759783954185418621762184a0984061a58573817321738073a65376539143635284a084903270632043a787a382735273a0736072a371537170313270 box27686_18_gram1004_run0_eq (box27686_18_gram1004_run32_eq)

def box27686_18_gram1004 : Tree 12 := .close 40 0x86b996b898b6967586717621984096b8867561759783954185418621762184a0984061a58573817321738073a65376539143635284a084903270632043a787a382735273a0736072a371537170313270
private theorem box27686_18_gram1004_checked : box27686_18_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1003_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1004_run (by decide +kernel)

private def box27686_18_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1003_right.bind (run row27686Orientation.signs 32 0x90a8a09898b6967586717621a940213086b996b89675867561754051954185418621762184a032a09840213021a761a597838573a2738273817380739753a65376539143635287a150a140519541503198a084a084903270a940632043a732a787a35273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1005_run0 : Option (Grid 12) := box27686_18_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1005_run0_eq : (box27686_18_gram1003_right.bind (run row27686Orientation.signs 32 0x90a8a09898b6967586717621a940213086b996b89675867561754051954185418621762184a032a09840213021a761a597838573a2738273817380739753a65376539143635287a150a140519541503198a084a084903270a940632043a732a787a35273a07380739143a0726072a3715371437170313270)) = box27686_18_gram1005_run0 := by decide +kernel

private def box27686_18_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1005_run0.bind (run row27686Orientation.signs 28 0x90a8a09898b6967586717621a940213086b996b89675867561754051954185418621762184a032a09840213021a761a597838573a2738273))).map Grid.toRows)
private def box27686_18_gram1005_run32 : Option (Grid 12) := box27686_18_gram1005_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1005_run32_eq : (box27686_18_gram1005_run0.bind (run row27686Orientation.signs 28 0x90a8a09898b6967586717621a940213086b996b89675867561754051954185418621762184a032a09840213021a761a597838573a2738273)) = box27686_18_gram1005_run32 := by decide +kernel

private theorem box27686_18_gram1005_run : box27686_18_gram1003_right.bind (run row27686Orientation.signs 60 0x90a8a09898b6967586717621a940213086b996b89675867561754051954185418621762184a032a09840213021a761a597838573a2738273817380739753a65376539143635287a150a140519541503198a084a084903270a940632043a732a787a35273a07380739143a0726072a3715371437170313270) = box27686_18_gram1005_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x90a8a09898b6967586717621a940213086b996b89675867561754051954185418621762184a032a09840213021a761a597838573a2738273817380739753a65376539143635287a150a140519541503198a084a084903270a940632043a732a787a35273a07380739143a0726072a3715371437170313270 box27686_18_gram1005_run0_eq (box27686_18_gram1005_run32_eq)

def box27686_18_gram1005 : Tree 12 := .close 60 0x90a8a09898b6967586717621a940213086b996b89675867561754051954185418621762184a032a09840213021a761a597838573a2738273817380739753a65376539143635287a150a140519541503198a084a084903270a940632043a732a787a35273a07380739143a0726072a3715371437170313270
private theorem box27686_18_gram1005_checked : box27686_18_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1003_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1005_run (by decide +kernel)

def box27686_18_gram1003 : Tree 12 := .split 13 0x76536320607240515031537187a3507375a154a150a1a471a371 3 7 (94163367185730) box27686_18_gram1004 box27686_18_gram1005
private theorem box27686_18_gram1003_checked : box27686_18_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram997_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1003_run box27686_18_gram1003_left_eq box27686_18_gram1003_right_eq box27686_18_gram1004_checked box27686_18_gram1005_checked

def box27686_18_gram997 : Tree 12 := .split 5 0x3270a983a07254717031 1 10 (103808708221115) box27686_18_gram998 box27686_18_gram1003
private theorem box27686_18_gram997_checked : box27686_18_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram987_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram997_run box27686_18_gram997_left_eq box27686_18_gram997_right_eq box27686_18_gram998_checked box27686_18_gram1003_checked

def box27686_18_gram987 : Tree 12 := .split 7 0x98309230807387a187a3a3717031 1 7 (-34816164198943) box27686_18_gram988 box27686_18_gram997
theorem box27686_18_gram987_checked : box27686_18_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram986_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram987_run box27686_18_gram987_left_eq box27686_18_gram987_right_eq box27686_18_gram988_checked box27686_18_gram997_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
