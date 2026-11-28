module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram988_left.bind (run row27686Orientation.signs 5 0x32102130321021303210))).map Grid.toRows)
private def box27686_22_gram989_run0 : Option (Grid 12) := box27686_22_gram989_run0Rows.map Grid.ofRows
private theorem box27686_22_gram989_run0_eq : (box27686_22_gram988_left.bind (run row27686Orientation.signs 5 0x32102130321021303210)) = box27686_22_gram989_run0 := by decide +kernel

private theorem box27686_22_gram989_run : box27686_22_gram988_left.bind (run row27686Orientation.signs 5 0x32102130321021303210) = box27686_22_gram989_run0 :=
  box27686_22_gram989_run0_eq

private def box27686_22_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram989_run0 0 0 1 10 (71131076820883) false).map Grid.toRows)
private def box27686_22_gram989_left : Option (Grid 12) := box27686_22_gram989_leftRows.map Grid.ofRows
private theorem box27686_22_gram989_left_eq : splitChild? row27686Orientation.signs box27686_22_gram989_run0 0 0 1 10 (71131076820883) false = box27686_22_gram989_left := by decide +kernel

private def box27686_22_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram989_run0 0 0 1 10 (71131076820883) true).map Grid.toRows)
private def box27686_22_gram989_right : Option (Grid 12) := box27686_22_gram989_rightRows.map Grid.ofRows
private theorem box27686_22_gram989_right_eq : splitChild? row27686Orientation.signs box27686_22_gram989_run0 0 0 1 10 (71131076820883) true = box27686_22_gram989_right := by decide +kernel

private theorem box27686_22_gram990_run : box27686_22_gram989_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram989_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram989_left

private def box27686_22_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram989_left 0 0 3 7 (89527927366841) false).map Grid.toRows)
private def box27686_22_gram990_left : Option (Grid 12) := box27686_22_gram990_leftRows.map Grid.ofRows
private theorem box27686_22_gram990_left_eq : splitChild? row27686Orientation.signs box27686_22_gram989_left 0 0 3 7 (89527927366841) false = box27686_22_gram990_left := by decide +kernel

private def box27686_22_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram989_left 0 0 3 7 (89527927366841) true).map Grid.toRows)
private def box27686_22_gram990_right : Option (Grid 12) := box27686_22_gram990_rightRows.map Grid.ofRows
private theorem box27686_22_gram990_right_eq : splitChild? row27686Orientation.signs box27686_22_gram989_left 0 0 3 7 (89527927366841) true = box27686_22_gram990_right := by decide +kernel

private theorem box27686_22_gram991_run : box27686_22_gram990_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram990_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram990_left

private def box27686_22_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram990_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram991_left : Option (Grid 12) := box27686_22_gram991_leftRows.map Grid.ofRows
private theorem box27686_22_gram991_left_eq : splitChild? row27686Orientation.signs box27686_22_gram990_left 0 0 1 7 (-93948630028777) false = box27686_22_gram991_left := by decide +kernel

private def box27686_22_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram990_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram991_right : Option (Grid 12) := box27686_22_gram991_rightRows.map Grid.ofRows
private theorem box27686_22_gram991_right_eq : splitChild? row27686Orientation.signs box27686_22_gram990_left 0 0 1 7 (-93948630028777) true = box27686_22_gram991_right := by decide +kernel

private def box27686_22_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram991_left.bind (run row27686Orientation.signs 20 0x21303210a271923121303210827321303210a2512130321091732173a47143713271873170319230))).map Grid.toRows)
private def box27686_22_gram992_run0 : Option (Grid 12) := box27686_22_gram992_run0Rows.map Grid.ofRows
private theorem box27686_22_gram992_run0_eq : (box27686_22_gram991_left.bind (run row27686Orientation.signs 20 0x21303210a271923121303210827321303210a2512130321091732173a47143713271873170319230)) = box27686_22_gram992_run0 := by decide +kernel

private theorem box27686_22_gram992_run : box27686_22_gram991_left.bind (run row27686Orientation.signs 20 0x21303210a271923121303210827321303210a2512130321091732173a47143713271873170319230) = box27686_22_gram992_run0 :=
  box27686_22_gram992_run0_eq

private def box27686_22_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram992_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram992_left : Option (Grid 12) := box27686_22_gram992_leftRows.map Grid.ofRows
private theorem box27686_22_gram992_left_eq : splitChild? row27686Orientation.signs box27686_22_gram992_run0 0 0 1 10 (48313523612990) false = box27686_22_gram992_left := by decide +kernel

private def box27686_22_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram992_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram992_right : Option (Grid 12) := box27686_22_gram992_rightRows.map Grid.ofRows
private theorem box27686_22_gram992_right_eq : splitChild? row27686Orientation.signs box27686_22_gram992_run0 0 0 1 10 (48313523612990) true = box27686_22_gram992_right := by decide +kernel

private def box27686_22_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram992_left.bind (run row27686Orientation.signs 14 0x9174978387a198a09830a983a083a07380739832873282a1a941a321))).map Grid.toRows)
private def box27686_22_gram993_run0 : Option (Grid 12) := box27686_22_gram993_run0Rows.map Grid.ofRows
private theorem box27686_22_gram993_run0_eq : (box27686_22_gram992_left.bind (run row27686Orientation.signs 14 0x9174978387a198a09830a983a083a07380739832873282a1a941a321)) = box27686_22_gram993_run0 := by decide +kernel

private theorem box27686_22_gram993_run : box27686_22_gram992_left.bind (run row27686Orientation.signs 14 0x9174978387a198a09830a983a083a07380739832873282a1a941a321) = box27686_22_gram993_run0 :=
  box27686_22_gram993_run0_eq

def box27686_22_gram993 : Tree 12 := .close 14 0x9174978387a198a09830a983a083a07380739832873282a1a941a321
private theorem box27686_22_gram993_checked : box27686_22_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram992_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram993_run (by decide +kernel)

private def box27686_22_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram992_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271))).map Grid.toRows)
private def box27686_22_gram994_run0 : Option (Grid 12) := box27686_22_gram994_run0Rows.map Grid.ofRows
private theorem box27686_22_gram994_run0_eq : (box27686_22_gram992_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271)) = box27686_22_gram994_run0 := by decide +kernel

private theorem box27686_22_gram994_run : box27686_22_gram992_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271) = box27686_22_gram994_run0 :=
  box27686_22_gram994_run0_eq

private def box27686_22_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram994_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram994_left : Option (Grid 12) := box27686_22_gram994_leftRows.map Grid.ofRows
private theorem box27686_22_gram994_left_eq : splitChild? row27686Orientation.signs box27686_22_gram994_run0 0 0 3 7 (77677080496701) false = box27686_22_gram994_left := by decide +kernel

private def box27686_22_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram994_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram994_right : Option (Grid 12) := box27686_22_gram994_rightRows.map Grid.ofRows
private theorem box27686_22_gram994_right_eq : splitChild? row27686Orientation.signs box27686_22_gram994_run0 0 0 3 7 (77677080496701) true = box27686_22_gram994_right := by decide +kernel

private def box27686_22_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram994_left.bind (run row27686Orientation.signs 20 0x907497839083807387a14081984184a08490983084a7849380739832873282a18273a073a3717031))).map Grid.toRows)
private def box27686_22_gram995_run0 : Option (Grid 12) := box27686_22_gram995_run0Rows.map Grid.ofRows
private theorem box27686_22_gram995_run0_eq : (box27686_22_gram994_left.bind (run row27686Orientation.signs 20 0x907497839083807387a14081984184a08490983084a7849380739832873282a18273a073a3717031)) = box27686_22_gram995_run0 := by decide +kernel

private theorem box27686_22_gram995_run : box27686_22_gram994_left.bind (run row27686Orientation.signs 20 0x907497839083807387a14081984184a08490983084a7849380739832873282a18273a073a3717031) = box27686_22_gram995_run0 :=
  box27686_22_gram995_run0_eq

def box27686_22_gram995 : Tree 12 := .close 20 0x907497839083807387a14081984184a08490983084a7849380739832873282a18273a073a3717031
private theorem box27686_22_gram995_checked : box27686_22_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram995_run (by decide +kernel)

private def box27686_22_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram994_right.bind (run row27686Orientation.signs 8 0x87a187a081a7a0738073a37187317031))).map Grid.toRows)
private def box27686_22_gram996_run0 : Option (Grid 12) := box27686_22_gram996_run0Rows.map Grid.ofRows
private theorem box27686_22_gram996_run0_eq : (box27686_22_gram994_right.bind (run row27686Orientation.signs 8 0x87a187a081a7a0738073a37187317031)) = box27686_22_gram996_run0 := by decide +kernel

private theorem box27686_22_gram996_run : box27686_22_gram994_right.bind (run row27686Orientation.signs 8 0x87a187a081a7a0738073a37187317031) = box27686_22_gram996_run0 :=
  box27686_22_gram996_run0_eq

def box27686_22_gram996 : Tree 12 := .close 8 0x87a187a081a7a0738073a37187317031
private theorem box27686_22_gram996_checked : box27686_22_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram996_run (by decide +kernel)

def box27686_22_gram994 : Tree 12 := .split 4 0xa083a321a471a271 3 7 (77677080496701) box27686_22_gram995 box27686_22_gram996
private theorem box27686_22_gram994_checked : box27686_22_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram992_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram994_run box27686_22_gram994_left_eq box27686_22_gram994_right_eq box27686_22_gram995_checked box27686_22_gram996_checked

def box27686_22_gram992 : Tree 12 := .split 20 0x21303210a271923121303210827321303210a2512130321091732173a47143713271873170319230 1 10 (48313523612990) box27686_22_gram993 box27686_22_gram994
private theorem box27686_22_gram992_checked : box27686_22_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram991_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram992_run box27686_22_gram992_left_eq box27686_22_gram992_right_eq box27686_22_gram993_checked box27686_22_gram994_checked

private def box27686_22_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram991_right.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_22_gram997_run0 : Option (Grid 12) := box27686_22_gram997_run0Rows.map Grid.ofRows
private theorem box27686_22_gram997_run0_eq : (box27686_22_gram991_right.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_22_gram997_run0 := by decide +kernel

private theorem box27686_22_gram997_run : box27686_22_gram991_right.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_22_gram997_run0 :=
  box27686_22_gram997_run0_eq

private def box27686_22_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram997_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram997_left : Option (Grid 12) := box27686_22_gram997_leftRows.map Grid.ofRows
private theorem box27686_22_gram997_left_eq : splitChild? row27686Orientation.signs box27686_22_gram997_run0 0 0 1 10 (48313523612990) false = box27686_22_gram997_left := by decide +kernel

private def box27686_22_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram997_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram997_right : Option (Grid 12) := box27686_22_gram997_rightRows.map Grid.ofRows
private theorem box27686_22_gram997_right_eq : splitChild? row27686Orientation.signs box27686_22_gram997_run0 0 0 1 10 (48313523612990) true = box27686_22_gram997_right := by decide +kernel

private def box27686_22_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram997_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_22_gram998_run0 : Option (Grid 12) := box27686_22_gram998_run0Rows.map Grid.ofRows
private theorem box27686_22_gram998_run0_eq : (box27686_22_gram997_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_22_gram998_run0 := by decide +kernel

private theorem box27686_22_gram998_run : box27686_22_gram997_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_22_gram998_run0 :=
  box27686_22_gram998_run0_eq

def box27686_22_gram998 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_22_gram998_checked : box27686_22_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram997_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram998_run (by decide +kernel)

private def box27686_22_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram997_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_22_gram999_run0 : Option (Grid 12) := box27686_22_gram999_run0Rows.map Grid.ofRows
private theorem box27686_22_gram999_run0_eq : (box27686_22_gram997_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_22_gram999_run0 := by decide +kernel

private theorem box27686_22_gram999_run : box27686_22_gram997_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_22_gram999_run0 :=
  box27686_22_gram999_run0_eq

private def box27686_22_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram999_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram999_left : Option (Grid 12) := box27686_22_gram999_leftRows.map Grid.ofRows
private theorem box27686_22_gram999_left_eq : splitChild? row27686Orientation.signs box27686_22_gram999_run0 0 0 3 7 (77677080496701) false = box27686_22_gram999_left := by decide +kernel

private def box27686_22_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram999_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram999_right : Option (Grid 12) := box27686_22_gram999_rightRows.map Grid.ofRows
private theorem box27686_22_gram999_right_eq : splitChild? row27686Orientation.signs box27686_22_gram999_run0 0 0 3 7 (77677080496701) true = box27686_22_gram999_right := by decide +kernel

private def box27686_22_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram999_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_22_gram1000_run0 : Option (Grid 12) := box27686_22_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1000_run0_eq : (box27686_22_gram999_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_22_gram1000_run0 := by decide +kernel

private theorem box27686_22_gram1000_run : box27686_22_gram999_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_22_gram1000_run0 :=
  box27686_22_gram1000_run0_eq

def box27686_22_gram1000 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_22_gram1000_checked : box27686_22_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram999_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1000_run (by decide +kernel)

private def box27686_22_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram999_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_22_gram1001_run0 : Option (Grid 12) := box27686_22_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1001_run0_eq : (box27686_22_gram999_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_22_gram1001_run0 := by decide +kernel

private theorem box27686_22_gram1001_run : box27686_22_gram999_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_22_gram1001_run0 :=
  box27686_22_gram1001_run0_eq

def box27686_22_gram1001 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_22_gram1001_checked : box27686_22_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram999_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1001_run (by decide +kernel)

def box27686_22_gram999 : Tree 12 := .split 2 0xa341a471 3 7 (77677080496701) box27686_22_gram1000 box27686_22_gram1001
private theorem box27686_22_gram999_checked : box27686_22_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram997_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram999_run box27686_22_gram999_left_eq box27686_22_gram999_right_eq box27686_22_gram1000_checked box27686_22_gram1001_checked

def box27686_22_gram997 : Tree 12 := .split 3 0x847143717031 1 10 (48313523612990) box27686_22_gram998 box27686_22_gram999
private theorem box27686_22_gram997_checked : box27686_22_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram991_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram997_run box27686_22_gram997_left_eq box27686_22_gram997_right_eq box27686_22_gram998_checked box27686_22_gram999_checked

def box27686_22_gram991 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram992 box27686_22_gram997
private theorem box27686_22_gram991_checked : box27686_22_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram990_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram991_run box27686_22_gram991_left_eq box27686_22_gram991_right_eq box27686_22_gram992_checked box27686_22_gram997_checked

private def box27686_22_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram990_right.bind (run row27686Orientation.signs 16 0x82a1a2712130321021303210213032108273a251213032102130321021733271))).map Grid.toRows)
private def box27686_22_gram1002_run0 : Option (Grid 12) := box27686_22_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1002_run0_eq : (box27686_22_gram990_right.bind (run row27686Orientation.signs 16 0x82a1a2712130321021303210213032108273a251213032102130321021733271)) = box27686_22_gram1002_run0 := by decide +kernel

private theorem box27686_22_gram1002_run : box27686_22_gram990_right.bind (run row27686Orientation.signs 16 0x82a1a2712130321021303210213032108273a251213032102130321021733271) = box27686_22_gram1002_run0 :=
  box27686_22_gram1002_run0_eq

private def box27686_22_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1002_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram1002_left : Option (Grid 12) := box27686_22_gram1002_leftRows.map Grid.ofRows
private theorem box27686_22_gram1002_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1002_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram1002_left := by decide +kernel

private def box27686_22_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1002_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram1002_right : Option (Grid 12) := box27686_22_gram1002_rightRows.map Grid.ofRows
private theorem box27686_22_gram1002_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1002_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram1002_right := by decide +kernel

private def box27686_22_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1002_left.bind (run row27686Orientation.signs 3 0x87a187318721))).map Grid.toRows)
private def box27686_22_gram1003_run0 : Option (Grid 12) := box27686_22_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1003_run0_eq : (box27686_22_gram1002_left.bind (run row27686Orientation.signs 3 0x87a187318721)) = box27686_22_gram1003_run0 := by decide +kernel

private theorem box27686_22_gram1003_run : box27686_22_gram1002_left.bind (run row27686Orientation.signs 3 0x87a187318721) = box27686_22_gram1003_run0 :=
  box27686_22_gram1003_run0_eq

def box27686_22_gram1003 : Tree 12 := .close 3 0x87a187318721
private theorem box27686_22_gram1003_checked : box27686_22_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1002_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1003_run (by decide +kernel)

private def box27686_22_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1002_right.bind (run row27686Orientation.signs 4 0x71a887a187318721))).map Grid.toRows)
private def box27686_22_gram1004_run0 : Option (Grid 12) := box27686_22_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1004_run0_eq : (box27686_22_gram1002_right.bind (run row27686Orientation.signs 4 0x71a887a187318721)) = box27686_22_gram1004_run0 := by decide +kernel

private theorem box27686_22_gram1004_run : box27686_22_gram1002_right.bind (run row27686Orientation.signs 4 0x71a887a187318721) = box27686_22_gram1004_run0 :=
  box27686_22_gram1004_run0_eq

def box27686_22_gram1004 : Tree 12 := .close 4 0x71a887a187318721
private theorem box27686_22_gram1004_checked : box27686_22_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1002_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1004_run (by decide +kernel)

def box27686_22_gram1002 : Tree 12 := .split 16 0x82a1a2712130321021303210213032108273a251213032102130321021733271 1 7 (-93948630028777) box27686_22_gram1003 box27686_22_gram1004
private theorem box27686_22_gram1002_checked : box27686_22_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram990_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1002_run box27686_22_gram1002_left_eq box27686_22_gram1002_right_eq box27686_22_gram1003_checked box27686_22_gram1004_checked

def box27686_22_gram990 : Tree 12 := .split 0 0x0 3 7 (89527927366841) box27686_22_gram991 box27686_22_gram1002
private theorem box27686_22_gram990_checked : box27686_22_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram989_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram990_run box27686_22_gram990_left_eq box27686_22_gram990_right_eq box27686_22_gram991_checked box27686_22_gram1002_checked

private theorem box27686_22_gram1005_run : box27686_22_gram989_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram989_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram989_right

private def box27686_22_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram989_right 0 0 3 7 (89527927366841) false).map Grid.toRows)
private def box27686_22_gram1005_left : Option (Grid 12) := box27686_22_gram1005_leftRows.map Grid.ofRows
private theorem box27686_22_gram1005_left_eq : splitChild? row27686Orientation.signs box27686_22_gram989_right 0 0 3 7 (89527927366841) false = box27686_22_gram1005_left := by decide +kernel

private def box27686_22_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram989_right 0 0 3 7 (89527927366841) true).map Grid.toRows)
private def box27686_22_gram1005_right : Option (Grid 12) := box27686_22_gram1005_rightRows.map Grid.ofRows
private theorem box27686_22_gram1005_right_eq : splitChild? row27686Orientation.signs box27686_22_gram989_right 0 0 3 7 (89527927366841) true = box27686_22_gram1005_right := by decide +kernel

private theorem box27686_22_gram1006_run : box27686_22_gram1005_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1005_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1005_left

private def box27686_22_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1005_left 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram1006_left : Option (Grid 12) := box27686_22_gram1006_leftRows.map Grid.ofRows
private theorem box27686_22_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1005_left 0 0 1 10 (93948630028776) false = box27686_22_gram1006_left := by decide +kernel

private def box27686_22_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1005_left 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram1006_right : Option (Grid 12) := box27686_22_gram1006_rightRows.map Grid.ofRows
private theorem box27686_22_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1005_left 0 0 1 10 (93948630028776) true = box27686_22_gram1006_right := by decide +kernel

private theorem box27686_22_gram1007_run : box27686_22_gram1006_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1006_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1006_left

private def box27686_22_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1006_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram1007_left : Option (Grid 12) := box27686_22_gram1007_leftRows.map Grid.ofRows
private theorem box27686_22_gram1007_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1006_left 0 0 1 7 (-93948630028777) false = box27686_22_gram1007_left := by decide +kernel

private def box27686_22_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1006_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram1007_right : Option (Grid 12) := box27686_22_gram1007_rightRows.map Grid.ofRows
private theorem box27686_22_gram1007_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1006_left 0 0 1 7 (-93948630028777) true = box27686_22_gram1007_right := by decide +kernel

private def box27686_22_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1007_left.bind (run row27686Orientation.signs 20 0xa27121303210a3414031213032104351a0512130a273507375a154a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_22_gram1008_run0 : Option (Grid 12) := box27686_22_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1008_run0_eq : (box27686_22_gram1007_left.bind (run row27686Orientation.signs 20 0xa27121303210a3414031213032104351a0512130a273507375a154a1a471a3714371327187317031)) = box27686_22_gram1008_run0 := by decide +kernel

private theorem box27686_22_gram1008_run : box27686_22_gram1007_left.bind (run row27686Orientation.signs 20 0xa27121303210a3414031213032104351a0512130a273507375a154a1a471a3714371327187317031) = box27686_22_gram1008_run0 :=
  box27686_22_gram1008_run0_eq

private def box27686_22_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1008_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1008_left : Option (Grid 12) := box27686_22_gram1008_leftRows.map Grid.ofRows
private theorem box27686_22_gram1008_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1008_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1008_left := by decide +kernel

private def box27686_22_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1008_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1008_right : Option (Grid 12) := box27686_22_gram1008_rightRows.map Grid.ofRows
private theorem box27686_22_gram1008_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1008_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1008_right := by decide +kernel

private def box27686_22_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1008_left.bind (run row27686Orientation.signs 8 0x8493a341403198309173807343717031))).map Grid.toRows)
private def box27686_22_gram1009_run0 : Option (Grid 12) := box27686_22_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1009_run0_eq : (box27686_22_gram1008_left.bind (run row27686Orientation.signs 8 0x8493a341403198309173807343717031)) = box27686_22_gram1009_run0 := by decide +kernel

private theorem box27686_22_gram1009_run : box27686_22_gram1008_left.bind (run row27686Orientation.signs 8 0x8493a341403198309173807343717031) = box27686_22_gram1009_run0 :=
  box27686_22_gram1009_run0_eq

private def box27686_22_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1009_run0 0 0 1 10 (82539853424829) false).map Grid.toRows)
private def box27686_22_gram1009_left : Option (Grid 12) := box27686_22_gram1009_leftRows.map Grid.ofRows
private theorem box27686_22_gram1009_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1009_run0 0 0 1 10 (82539853424829) false = box27686_22_gram1009_left := by decide +kernel

private def box27686_22_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1009_run0 0 0 1 10 (82539853424829) true).map Grid.toRows)
private def box27686_22_gram1009_right : Option (Grid 12) := box27686_22_gram1009_rightRows.map Grid.ofRows
private theorem box27686_22_gram1009_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1009_run0 0 0 1 10 (82539853424829) true = box27686_22_gram1009_right := by decide +kernel

private def box27686_22_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1009_left.bind (run row27686Orientation.signs 13 0x907497839083807387a1984184a084a787a3a073a471a051a321))).map Grid.toRows)
private def box27686_22_gram1010_run0 : Option (Grid 12) := box27686_22_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1010_run0_eq : (box27686_22_gram1009_left.bind (run row27686Orientation.signs 13 0x907497839083807387a1984184a084a787a3a073a471a051a321)) = box27686_22_gram1010_run0 := by decide +kernel

private theorem box27686_22_gram1010_run : box27686_22_gram1009_left.bind (run row27686Orientation.signs 13 0x907497839083807387a1984184a084a787a3a073a471a051a321) = box27686_22_gram1010_run0 :=
  box27686_22_gram1010_run0_eq

def box27686_22_gram1010 : Tree 12 := .close 13 0x907497839083807387a1984184a084a787a3a073a471a051a321
private theorem box27686_22_gram1010_checked : box27686_22_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1009_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1010_run (by decide +kernel)

private def box27686_22_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1009_right.bind (run row27686Orientation.signs 14 0x907497839083807387a1984184a084a787a3a073a471a051a341a321))).map Grid.toRows)
private def box27686_22_gram1011_run0 : Option (Grid 12) := box27686_22_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1011_run0_eq : (box27686_22_gram1009_right.bind (run row27686Orientation.signs 14 0x907497839083807387a1984184a084a787a3a073a471a051a341a321)) = box27686_22_gram1011_run0 := by decide +kernel

private theorem box27686_22_gram1011_run : box27686_22_gram1009_right.bind (run row27686Orientation.signs 14 0x907497839083807387a1984184a084a787a3a073a471a051a341a321) = box27686_22_gram1011_run0 :=
  box27686_22_gram1011_run0_eq

def box27686_22_gram1011 : Tree 12 := .close 14 0x907497839083807387a1984184a084a787a3a073a471a051a341a321
private theorem box27686_22_gram1011_checked : box27686_22_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1009_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1011_run (by decide +kernel)

def box27686_22_gram1009 : Tree 12 := .split 8 0x8493a341403198309173807343717031 1 10 (82539853424829) box27686_22_gram1010 box27686_22_gram1011
private theorem box27686_22_gram1009_checked : box27686_22_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1008_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1009_run box27686_22_gram1009_left_eq box27686_22_gram1009_right_eq box27686_22_gram1010_checked box27686_22_gram1011_checked

private def box27686_22_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1008_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031))).map Grid.toRows)
private def box27686_22_gram1012_run0 : Option (Grid 12) := box27686_22_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1012_run0_eq : (box27686_22_gram1008_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031)) = box27686_22_gram1012_run0 := by decide +kernel

private theorem box27686_22_gram1012_run : box27686_22_gram1008_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031) = box27686_22_gram1012_run0 :=
  box27686_22_gram1012_run0_eq

def box27686_22_gram1012 : Tree 12 := .close 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031
private theorem box27686_22_gram1012_checked : box27686_22_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1008_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1012_run (by decide +kernel)

def box27686_22_gram1008 : Tree 12 := .split 20 0xa27121303210a3414031213032104351a0512130a273507375a154a1a471a3714371327187317031 3 7 (77677080496701) box27686_22_gram1009 box27686_22_gram1012
private theorem box27686_22_gram1008_checked : box27686_22_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1007_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1008_run box27686_22_gram1008_left_eq box27686_22_gram1008_right_eq box27686_22_gram1009_checked box27686_22_gram1012_checked

private def box27686_22_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1007_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_22_gram1013_run0 : Option (Grid 12) := box27686_22_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1013_run0_eq : (box27686_22_gram1007_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_22_gram1013_run0 := by decide +kernel

private theorem box27686_22_gram1013_run : box27686_22_gram1007_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_22_gram1013_run0 :=
  box27686_22_gram1013_run0_eq

private def box27686_22_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1013_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1013_left : Option (Grid 12) := box27686_22_gram1013_leftRows.map Grid.ofRows
private theorem box27686_22_gram1013_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1013_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1013_left := by decide +kernel

private def box27686_22_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1013_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1013_right : Option (Grid 12) := box27686_22_gram1013_rightRows.map Grid.ofRows
private theorem box27686_22_gram1013_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1013_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1013_right := by decide +kernel

private def box27686_22_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1013_left.bind (run row27686Orientation.signs 13 0x817487418490983084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_22_gram1014_run0 : Option (Grid 12) := box27686_22_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1014_run0_eq : (box27686_22_gram1013_left.bind (run row27686Orientation.signs 13 0x817487418490983084a7807387a1403187a38493a37143717031)) = box27686_22_gram1014_run0 := by decide +kernel

private theorem box27686_22_gram1014_run : box27686_22_gram1013_left.bind (run row27686Orientation.signs 13 0x817487418490983084a7807387a1403187a38493a37143717031) = box27686_22_gram1014_run0 :=
  box27686_22_gram1014_run0_eq

def box27686_22_gram1014 : Tree 12 := .close 13 0x817487418490983084a7807387a1403187a38493a37143717031
private theorem box27686_22_gram1014_checked : box27686_22_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1013_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1014_run (by decide +kernel)

private def box27686_22_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1013_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_22_gram1015_run0 : Option (Grid 12) := box27686_22_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1015_run0_eq : (box27686_22_gram1013_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_22_gram1015_run0 := by decide +kernel

private theorem box27686_22_gram1015_run : box27686_22_gram1013_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_22_gram1015_run0 :=
  box27686_22_gram1015_run0_eq

private def box27686_22_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1015_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1015_left : Option (Grid 12) := box27686_22_gram1015_leftRows.map Grid.ofRows
private theorem box27686_22_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1015_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1015_left := by decide +kernel

private def box27686_22_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1015_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1015_right : Option (Grid 12) := box27686_22_gram1015_rightRows.map Grid.ofRows
private theorem box27686_22_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1015_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1015_right := by decide +kernel

private def box27686_22_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1015_left.bind (run row27686Orientation.signs 14 0x9074978387a14031984084a787a384938073a471a371437187317031))).map Grid.toRows)
private def box27686_22_gram1016_run0 : Option (Grid 12) := box27686_22_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1016_run0_eq : (box27686_22_gram1015_left.bind (run row27686Orientation.signs 14 0x9074978387a14031984084a787a384938073a471a371437187317031)) = box27686_22_gram1016_run0 := by decide +kernel

private theorem box27686_22_gram1016_run : box27686_22_gram1015_left.bind (run row27686Orientation.signs 14 0x9074978387a14031984084a787a384938073a471a371437187317031) = box27686_22_gram1016_run0 :=
  box27686_22_gram1016_run0_eq

def box27686_22_gram1016 : Tree 12 := .close 14 0x9074978387a14031984084a787a384938073a471a371437187317031
private theorem box27686_22_gram1016_checked : box27686_22_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1015_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1016_run (by decide +kernel)

private def box27686_22_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1015_right.bind (run row27686Orientation.signs 15 0x81748493817387a18471984084a787a384938073a471a371437187317031))).map Grid.toRows)
private def box27686_22_gram1017_run0 : Option (Grid 12) := box27686_22_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1017_run0_eq : (box27686_22_gram1015_right.bind (run row27686Orientation.signs 15 0x81748493817387a18471984084a787a384938073a471a371437187317031)) = box27686_22_gram1017_run0 := by decide +kernel

private theorem box27686_22_gram1017_run : box27686_22_gram1015_right.bind (run row27686Orientation.signs 15 0x81748493817387a18471984084a787a384938073a471a371437187317031) = box27686_22_gram1017_run0 :=
  box27686_22_gram1017_run0_eq

def box27686_22_gram1017 : Tree 12 := .close 15 0x81748493817387a18471984084a787a384938073a471a371437187317031
private theorem box27686_22_gram1017_checked : box27686_22_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1015_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1017_run (by decide +kernel)

def box27686_22_gram1015 : Tree 12 := .split 2 0x40314371 1 7 (-82539853424831) box27686_22_gram1016 box27686_22_gram1017
private theorem box27686_22_gram1015_checked : box27686_22_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1013_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1015_run box27686_22_gram1015_left_eq box27686_22_gram1015_right_eq box27686_22_gram1016_checked box27686_22_gram1017_checked

def box27686_22_gram1013 : Tree 12 := .split 3 0x435154a1a471 3 7 (77677080496701) box27686_22_gram1014 box27686_22_gram1015
private theorem box27686_22_gram1013_checked : box27686_22_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1007_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1013_run box27686_22_gram1013_left_eq box27686_22_gram1013_right_eq box27686_22_gram1014_checked box27686_22_gram1015_checked

def box27686_22_gram1007 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram1008 box27686_22_gram1013
private theorem box27686_22_gram1007_checked : box27686_22_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1006_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1007_run box27686_22_gram1007_left_eq box27686_22_gram1007_right_eq box27686_22_gram1008_checked box27686_22_gram1013_checked

private theorem box27686_22_gram1018_run : box27686_22_gram1006_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1006_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1006_right

private def box27686_22_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1006_right 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram1018_left : Option (Grid 12) := box27686_22_gram1018_leftRows.map Grid.ofRows
private theorem box27686_22_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1006_right 0 0 1 7 (-93948630028777) false = box27686_22_gram1018_left := by decide +kernel

private def box27686_22_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1006_right 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram1018_right : Option (Grid 12) := box27686_22_gram1018_rightRows.map Grid.ofRows
private theorem box27686_22_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1006_right 0 0 1 7 (-93948630028777) true = box27686_22_gram1018_right := by decide +kernel

private def box27686_22_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1018_left.bind (run row27686Orientation.signs 11 0xa34140314351a051a941507375a154a1a47143717031))).map Grid.toRows)
private def box27686_22_gram1019_run0 : Option (Grid 12) := box27686_22_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1019_run0_eq : (box27686_22_gram1018_left.bind (run row27686Orientation.signs 11 0xa34140314351a051a941507375a154a1a47143717031)) = box27686_22_gram1019_run0 := by decide +kernel

private theorem box27686_22_gram1019_run : box27686_22_gram1018_left.bind (run row27686Orientation.signs 11 0xa34140314351a051a941507375a154a1a47143717031) = box27686_22_gram1019_run0 :=
  box27686_22_gram1019_run0_eq

private def box27686_22_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1019_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1019_left : Option (Grid 12) := box27686_22_gram1019_leftRows.map Grid.ofRows
private theorem box27686_22_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1019_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1019_left := by decide +kernel

private def box27686_22_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1019_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1019_right : Option (Grid 12) := box27686_22_gram1019_rightRows.map Grid.ofRows
private theorem box27686_22_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1019_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1019_right := by decide +kernel

private def box27686_22_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1019_left.bind (run row27686Orientation.signs 24 0x9174978387a1874198a087a084a0807387a08490807387a0983084a78493a983807387a0a94098309173a07380737031))).map Grid.toRows)
private def box27686_22_gram1020_run0 : Option (Grid 12) := box27686_22_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1020_run0_eq : (box27686_22_gram1019_left.bind (run row27686Orientation.signs 24 0x9174978387a1874198a087a084a0807387a08490807387a0983084a78493a983807387a0a94098309173a07380737031)) = box27686_22_gram1020_run0 := by decide +kernel

private theorem box27686_22_gram1020_run : box27686_22_gram1019_left.bind (run row27686Orientation.signs 24 0x9174978387a1874198a087a084a0807387a08490807387a0983084a78493a983807387a0a94098309173a07380737031) = box27686_22_gram1020_run0 :=
  box27686_22_gram1020_run0_eq

def box27686_22_gram1020 : Tree 12 := .close 24 0x9174978387a1874198a087a084a0807387a08490807387a0983084a78493a983807387a0a94098309173a07380737031
private theorem box27686_22_gram1020_checked : box27686_22_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1019_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1020_run (by decide +kernel)

private def box27686_22_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1019_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031))).map Grid.toRows)
private def box27686_22_gram1021_run0 : Option (Grid 12) := box27686_22_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1021_run0_eq : (box27686_22_gram1019_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031)) = box27686_22_gram1021_run0 := by decide +kernel

private theorem box27686_22_gram1021_run : box27686_22_gram1019_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031) = box27686_22_gram1021_run0 :=
  box27686_22_gram1021_run0_eq

def box27686_22_gram1021 : Tree 12 := .close 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031
private theorem box27686_22_gram1021_checked : box27686_22_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1019_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1021_run (by decide +kernel)

def box27686_22_gram1019 : Tree 12 := .split 11 0xa34140314351a051a941507375a154a1a47143717031 3 7 (77677080496701) box27686_22_gram1020 box27686_22_gram1021
private theorem box27686_22_gram1019_checked : box27686_22_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1018_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1019_run box27686_22_gram1019_left_eq box27686_22_gram1019_right_eq box27686_22_gram1020_checked box27686_22_gram1021_checked

private def box27686_22_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1018_right.bind (run row27686Orientation.signs 8 0x4351a051a941507375a154a1a4717031))).map Grid.toRows)
private def box27686_22_gram1022_run0 : Option (Grid 12) := box27686_22_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1022_run0_eq : (box27686_22_gram1018_right.bind (run row27686Orientation.signs 8 0x4351a051a941507375a154a1a4717031)) = box27686_22_gram1022_run0 := by decide +kernel

private theorem box27686_22_gram1022_run : box27686_22_gram1018_right.bind (run row27686Orientation.signs 8 0x4351a051a941507375a154a1a4717031) = box27686_22_gram1022_run0 :=
  box27686_22_gram1022_run0_eq

private def box27686_22_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1022_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1022_left : Option (Grid 12) := box27686_22_gram1022_leftRows.map Grid.ofRows
private theorem box27686_22_gram1022_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1022_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1022_left := by decide +kernel

private def box27686_22_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1022_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1022_right : Option (Grid 12) := box27686_22_gram1022_rightRows.map Grid.ofRows
private theorem box27686_22_gram1022_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1022_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1022_right := by decide +kernel

private def box27686_22_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1022_left.bind (run row27686Orientation.signs 4 0x9741403191734371))).map Grid.toRows)
private def box27686_22_gram1023_run0 : Option (Grid 12) := box27686_22_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1023_run0_eq : (box27686_22_gram1022_left.bind (run row27686Orientation.signs 4 0x9741403191734371)) = box27686_22_gram1023_run0 := by decide +kernel

private theorem box27686_22_gram1023_run : box27686_22_gram1022_left.bind (run row27686Orientation.signs 4 0x9741403191734371) = box27686_22_gram1023_run0 :=
  box27686_22_gram1023_run0_eq

private def box27686_22_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1023_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1023_left : Option (Grid 12) := box27686_22_gram1023_leftRows.map Grid.ofRows
private theorem box27686_22_gram1023_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1023_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1023_left := by decide +kernel

private def box27686_22_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1023_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1023_right : Option (Grid 12) := box27686_22_gram1023_rightRows.map Grid.ofRows
private theorem box27686_22_gram1023_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1023_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1023_right := by decide +kernel

private def box27686_22_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1023_left.bind (run row27686Orientation.signs 23 0xa980a94090a8a0848493a983807387a19871403184a0a940974084a787a3a07380739143a471a371437187317031))).map Grid.toRows)
private def box27686_22_gram1024_run0 : Option (Grid 12) := box27686_22_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1024_run0_eq : (box27686_22_gram1023_left.bind (run row27686Orientation.signs 23 0xa980a94090a8a0848493a983807387a19871403184a0a940974084a787a3a07380739143a471a371437187317031)) = box27686_22_gram1024_run0 := by decide +kernel

private theorem box27686_22_gram1024_run : box27686_22_gram1023_left.bind (run row27686Orientation.signs 23 0xa980a94090a8a0848493a983807387a19871403184a0a940974084a787a3a07380739143a471a371437187317031) = box27686_22_gram1024_run0 :=
  box27686_22_gram1024_run0_eq

def box27686_22_gram1024 : Tree 12 := .close 23 0xa980a94090a8a0848493a983807387a19871403184a0a940974084a787a3a07380739143a471a371437187317031
private theorem box27686_22_gram1024_checked : box27686_22_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1023_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1024_run (by decide +kernel)

private def box27686_22_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1023_right.bind (run row27686Orientation.signs 32 0x409884a7a48780a4907497839873807387a184a1a08187419731917484938193978391739843874184a09810917484939783807387a198714031974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram1025_run0 : Option (Grid 12) := box27686_22_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1025_run0_eq : (box27686_22_gram1023_right.bind (run row27686Orientation.signs 32 0x409884a7a48780a4907497839873807387a184a1a08187419731917484938193978391739843874184a09810917484939783807387a198714031974087a3a0739143a471a37143717031)) = box27686_22_gram1025_run0 := by decide +kernel

private def box27686_22_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1025_run0.bind (run row27686Orientation.signs 5 0x409884a7a48780a49074))).map Grid.toRows)
private def box27686_22_gram1025_run32 : Option (Grid 12) := box27686_22_gram1025_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1025_run32_eq : (box27686_22_gram1025_run0.bind (run row27686Orientation.signs 5 0x409884a7a48780a49074)) = box27686_22_gram1025_run32 := by decide +kernel

private theorem box27686_22_gram1025_run : box27686_22_gram1023_right.bind (run row27686Orientation.signs 37 0x409884a7a48780a4907497839873807387a184a1a08187419731917484938193978391739843874184a09810917484939783807387a198714031974087a3a0739143a471a37143717031) = box27686_22_gram1025_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409884a7a48780a4907497839873807387a184a1a08187419731917484938193978391739843874184a09810917484939783807387a198714031974087a3a0739143a471a37143717031 box27686_22_gram1025_run0_eq (box27686_22_gram1025_run32_eq)

def box27686_22_gram1025 : Tree 12 := .close 37 0x409884a7a48780a4907497839873807387a184a1a08187419731917484938193978391739843874184a09810917484939783807387a198714031974087a3a0739143a471a37143717031
private theorem box27686_22_gram1025_checked : box27686_22_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1023_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1025_run (by decide +kernel)

def box27686_22_gram1023 : Tree 12 := .split 4 0x9741403191734371 1 7 (-82539853424831) box27686_22_gram1024 box27686_22_gram1025
private theorem box27686_22_gram1023_checked : box27686_22_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1022_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1023_run box27686_22_gram1023_left_eq box27686_22_gram1023_right_eq box27686_22_gram1024_checked box27686_22_gram1025_checked

private def box27686_22_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1022_right.bind (run row27686Orientation.signs 3 0x983080737031))).map Grid.toRows)
private def box27686_22_gram1026_run0 : Option (Grid 12) := box27686_22_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1026_run0_eq : (box27686_22_gram1022_right.bind (run row27686Orientation.signs 3 0x983080737031)) = box27686_22_gram1026_run0 := by decide +kernel

private theorem box27686_22_gram1026_run : box27686_22_gram1022_right.bind (run row27686Orientation.signs 3 0x983080737031) = box27686_22_gram1026_run0 :=
  box27686_22_gram1026_run0_eq

private def box27686_22_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1026_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1026_left : Option (Grid 12) := box27686_22_gram1026_leftRows.map Grid.ofRows
private theorem box27686_22_gram1026_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1026_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1026_left := by decide +kernel

private def box27686_22_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1026_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1026_right : Option (Grid 12) := box27686_22_gram1026_rightRows.map Grid.ofRows
private theorem box27686_22_gram1026_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1026_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1026_right := by decide +kernel

private def box27686_22_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1026_left.bind (run row27686Orientation.signs 26 0xa084807387a187a084a0a49084938193a9838073403198a0a940984084a787a38493a983a07380739143a471a371437187317031))).map Grid.toRows)
private def box27686_22_gram1027_run0 : Option (Grid 12) := box27686_22_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1027_run0_eq : (box27686_22_gram1026_left.bind (run row27686Orientation.signs 26 0xa084807387a187a084a0a49084938193a9838073403198a0a940984084a787a38493a983a07380739143a471a371437187317031)) = box27686_22_gram1027_run0 := by decide +kernel

private theorem box27686_22_gram1027_run : box27686_22_gram1026_left.bind (run row27686Orientation.signs 26 0xa084807387a187a084a0a49084938193a9838073403198a0a940984084a787a38493a983a07380739143a471a371437187317031) = box27686_22_gram1027_run0 :=
  box27686_22_gram1027_run0_eq

def box27686_22_gram1027 : Tree 12 := .close 26 0xa084807387a187a084a0a49084938193a9838073403198a0a940984084a787a38493a983a07380739143a471a371437187317031
private theorem box27686_22_gram1027_checked : box27686_22_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1026_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1027_run (by decide +kernel)

private def box27686_22_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1026_right.bind (run row27686Orientation.signs 31 0x81a787a48193917387a1874184a0a4908490a980a084917481939783984398a084a08490807387a14031a94084a787a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram1028_run0 : Option (Grid 12) := box27686_22_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1028_run0_eq : (box27686_22_gram1026_right.bind (run row27686Orientation.signs 31 0x81a787a48193917387a1874184a0a4908490a980a084917481939783984398a084a08490807387a14031a94084a787a38493a0739143a471a37143717031)) = box27686_22_gram1028_run0 := by decide +kernel

private theorem box27686_22_gram1028_run : box27686_22_gram1026_right.bind (run row27686Orientation.signs 31 0x81a787a48193917387a1874184a0a4908490a980a084917481939783984398a084a08490807387a14031a94084a787a38493a0739143a471a37143717031) = box27686_22_gram1028_run0 :=
  box27686_22_gram1028_run0_eq

def box27686_22_gram1028 : Tree 12 := .close 31 0x81a787a48193917387a1874184a0a4908490a980a084917481939783984398a084a08490807387a14031a94084a787a38493a0739143a471a37143717031
private theorem box27686_22_gram1028_checked : box27686_22_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1026_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1028_run (by decide +kernel)

def box27686_22_gram1026 : Tree 12 := .split 3 0x983080737031 1 7 (-82539853424831) box27686_22_gram1027 box27686_22_gram1028
private theorem box27686_22_gram1026_checked : box27686_22_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1022_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1026_run box27686_22_gram1026_left_eq box27686_22_gram1026_right_eq box27686_22_gram1027_checked box27686_22_gram1028_checked

def box27686_22_gram1022 : Tree 12 := .split 8 0x4351a051a941507375a154a1a4717031 3 7 (77677080496701) box27686_22_gram1023 box27686_22_gram1026
private theorem box27686_22_gram1022_checked : box27686_22_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1018_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1022_run box27686_22_gram1022_left_eq box27686_22_gram1022_right_eq box27686_22_gram1023_checked box27686_22_gram1026_checked

def box27686_22_gram1018 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram1019 box27686_22_gram1022
private theorem box27686_22_gram1018_checked : box27686_22_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1006_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1018_run box27686_22_gram1018_left_eq box27686_22_gram1018_right_eq box27686_22_gram1019_checked box27686_22_gram1022_checked

def box27686_22_gram1006 : Tree 12 := .split 0 0x0 1 10 (93948630028776) box27686_22_gram1007 box27686_22_gram1018
private theorem box27686_22_gram1006_checked : box27686_22_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1005_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1006_run box27686_22_gram1006_left_eq box27686_22_gram1006_right_eq box27686_22_gram1007_checked box27686_22_gram1018_checked

private def box27686_22_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1005_right.bind (run row27686Orientation.signs 14 0x2130827392313210a273213032109230823021303210917321733271))).map Grid.toRows)
private def box27686_22_gram1029_run0 : Option (Grid 12) := box27686_22_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1029_run0_eq : (box27686_22_gram1005_right.bind (run row27686Orientation.signs 14 0x2130827392313210a273213032109230823021303210917321733271)) = box27686_22_gram1029_run0 := by decide +kernel

private theorem box27686_22_gram1029_run : box27686_22_gram1005_right.bind (run row27686Orientation.signs 14 0x2130827392313210a273213032109230823021303210917321733271) = box27686_22_gram1029_run0 :=
  box27686_22_gram1029_run0_eq

private def box27686_22_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1029_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram1029_left : Option (Grid 12) := box27686_22_gram1029_leftRows.map Grid.ofRows
private theorem box27686_22_gram1029_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1029_run0 0 0 1 10 (93948630028776) false = box27686_22_gram1029_left := by decide +kernel

private def box27686_22_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1029_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram1029_right : Option (Grid 12) := box27686_22_gram1029_rightRows.map Grid.ofRows
private theorem box27686_22_gram1029_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1029_run0 0 0 1 10 (93948630028776) true = box27686_22_gram1029_right := by decide +kernel

private def box27686_22_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1029_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_22_gram1030_run0 : Option (Grid 12) := box27686_22_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1030_run0_eq : (box27686_22_gram1029_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_22_gram1030_run0 := by decide +kernel

private theorem box27686_22_gram1030_run : box27686_22_gram1029_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_22_gram1030_run0 :=
  box27686_22_gram1030_run0_eq

private def box27686_22_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1030_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram1030_left : Option (Grid 12) := box27686_22_gram1030_leftRows.map Grid.ofRows
private theorem box27686_22_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1030_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram1030_left := by decide +kernel

private def box27686_22_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1030_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram1030_right : Option (Grid 12) := box27686_22_gram1030_rightRows.map Grid.ofRows
private theorem box27686_22_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1030_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram1030_right := by decide +kernel

private def box27686_22_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1030_left.bind (run row27686Orientation.signs 8 0xa38787a5a375857387a175a187317531))).map Grid.toRows)
private def box27686_22_gram1031_run0 : Option (Grid 12) := box27686_22_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1031_run0_eq : (box27686_22_gram1030_left.bind (run row27686Orientation.signs 8 0xa38787a5a375857387a175a187317531)) = box27686_22_gram1031_run0 := by decide +kernel

private theorem box27686_22_gram1031_run : box27686_22_gram1030_left.bind (run row27686Orientation.signs 8 0xa38787a5a375857387a175a187317531) = box27686_22_gram1031_run0 :=
  box27686_22_gram1031_run0_eq

def box27686_22_gram1031 : Tree 12 := .close 8 0xa38787a5a375857387a175a187317531
private theorem box27686_22_gram1031_checked : box27686_22_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1030_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1031_run (by decide +kernel)

private def box27686_22_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1030_right.bind (run row27686Orientation.signs 28 0x917397a1a9809810a0879174978370838173a073807387a1a081a051984084a784938073504387a2983282a1a471a3714371a27187317031))).map Grid.toRows)
private def box27686_22_gram1032_run0 : Option (Grid 12) := box27686_22_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1032_run0_eq : (box27686_22_gram1030_right.bind (run row27686Orientation.signs 28 0x917397a1a9809810a0879174978370838173a073807387a1a081a051984084a784938073504387a2983282a1a471a3714371a27187317031)) = box27686_22_gram1032_run0 := by decide +kernel

private theorem box27686_22_gram1032_run : box27686_22_gram1030_right.bind (run row27686Orientation.signs 28 0x917397a1a9809810a0879174978370838173a073807387a1a081a051984084a784938073504387a2983282a1a471a3714371a27187317031) = box27686_22_gram1032_run0 :=
  box27686_22_gram1032_run0_eq

def box27686_22_gram1032 : Tree 12 := .close 28 0x917397a1a9809810a0879174978370838173a073807387a1a081a051984084a784938073504387a2983282a1a471a3714371a27187317031
private theorem box27686_22_gram1032_checked : box27686_22_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1030_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1032_run (by decide +kernel)

def box27686_22_gram1030 : Tree 12 := .split 3 0x435154a1a471 1 7 (-93948630028777) box27686_22_gram1031 box27686_22_gram1032
private theorem box27686_22_gram1030_checked : box27686_22_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1029_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1030_run box27686_22_gram1030_left_eq box27686_22_gram1030_right_eq box27686_22_gram1031_checked box27686_22_gram1032_checked

private theorem box27686_22_gram1033_run : box27686_22_gram1029_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1029_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1029_right

private def box27686_22_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1029_right 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram1033_left : Option (Grid 12) := box27686_22_gram1033_leftRows.map Grid.ofRows
private theorem box27686_22_gram1033_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1029_right 0 0 1 7 (-93948630028777) false = box27686_22_gram1033_left := by decide +kernel

private def box27686_22_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1029_right 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram1033_right : Option (Grid 12) := box27686_22_gram1033_rightRows.map Grid.ofRows
private theorem box27686_22_gram1033_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1029_right 0 0 1 7 (-93948630028777) true = box27686_22_gram1033_right := by decide +kernel

private def box27686_22_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1033_left.bind (run row27686Orientation.signs 5 0xa175713275a132717531))).map Grid.toRows)
private def box27686_22_gram1034_run0 : Option (Grid 12) := box27686_22_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1034_run0_eq : (box27686_22_gram1033_left.bind (run row27686Orientation.signs 5 0xa175713275a132717531)) = box27686_22_gram1034_run0 := by decide +kernel

private theorem box27686_22_gram1034_run : box27686_22_gram1033_left.bind (run row27686Orientation.signs 5 0xa175713275a132717531) = box27686_22_gram1034_run0 :=
  box27686_22_gram1034_run0_eq

def box27686_22_gram1034 : Tree 12 := .close 5 0xa175713275a132717531
private theorem box27686_22_gram1034_checked : box27686_22_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1033_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1034_run (by decide +kernel)

private def box27686_22_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1033_right.bind (run row27686Orientation.signs 9 0x43515471a05184a7507375a1a47187317031))).map Grid.toRows)
private def box27686_22_gram1035_run0 : Option (Grid 12) := box27686_22_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1035_run0_eq : (box27686_22_gram1033_right.bind (run row27686Orientation.signs 9 0x43515471a05184a7507375a1a47187317031)) = box27686_22_gram1035_run0 := by decide +kernel

private theorem box27686_22_gram1035_run : box27686_22_gram1033_right.bind (run row27686Orientation.signs 9 0x43515471a05184a7507375a1a47187317031) = box27686_22_gram1035_run0 :=
  box27686_22_gram1035_run0_eq

private def box27686_22_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1035_run0 0 0 3 7 (101378774236981) false).map Grid.toRows)
private def box27686_22_gram1035_left : Option (Grid 12) := box27686_22_gram1035_leftRows.map Grid.ofRows
private theorem box27686_22_gram1035_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1035_run0 0 0 3 7 (101378774236981) false = box27686_22_gram1035_left := by decide +kernel

private def box27686_22_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1035_run0 0 0 3 7 (101378774236981) true).map Grid.toRows)
private def box27686_22_gram1035_right : Option (Grid 12) := box27686_22_gram1035_rightRows.map Grid.ofRows
private theorem box27686_22_gram1035_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1035_run0 0 0 3 7 (101378774236981) true = box27686_22_gram1035_right := by decide +kernel

private def box27686_22_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1035_left.bind (run row27686Orientation.signs 25 0x87a1873181939174978387a187a09840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_22_gram1036_run0 : Option (Grid 12) := box27686_22_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1036_run0_eq : (box27686_22_gram1035_left.bind (run row27686Orientation.signs 25 0x87a1873181939174978387a187a09840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_22_gram1036_run0 := by decide +kernel

private theorem box27686_22_gram1036_run : box27686_22_gram1035_left.bind (run row27686Orientation.signs 25 0x87a1873181939174978387a187a09840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_22_gram1036_run0 :=
  box27686_22_gram1036_run0_eq

def box27686_22_gram1036 : Tree 12 := .close 25 0x87a1873181939174978387a187a09840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031
private theorem box27686_22_gram1036_checked : box27686_22_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1035_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1036_run (by decide +kernel)

private def box27686_22_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1035_right.bind (run row27686Orientation.signs 32 0x9174917397a1a980984090a8a08491749783807387a1408198a087a084a0a4908490a980a9409840a983a0738073403187a09840a37584939173a0738073a3714371705175317031))).map Grid.toRows)
private def box27686_22_gram1037_run0 : Option (Grid 12) := box27686_22_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1037_run0_eq : (box27686_22_gram1035_right.bind (run row27686Orientation.signs 32 0x9174917397a1a980984090a8a08491749783807387a1408198a087a084a0a4908490a980a9409840a983a0738073403187a09840a37584939173a0738073a3714371705175317031)) = box27686_22_gram1037_run0 := by decide +kernel

private def box27686_22_gram1037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1037_run0.bind (run row27686Orientation.signs 4 0x9174917397a1a980))).map Grid.toRows)
private def box27686_22_gram1037_run32 : Option (Grid 12) := box27686_22_gram1037_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1037_run32_eq : (box27686_22_gram1037_run0.bind (run row27686Orientation.signs 4 0x9174917397a1a980)) = box27686_22_gram1037_run32 := by decide +kernel

private theorem box27686_22_gram1037_run : box27686_22_gram1035_right.bind (run row27686Orientation.signs 36 0x9174917397a1a980984090a8a08491749783807387a1408198a087a084a0a4908490a980a9409840a983a0738073403187a09840a37584939173a0738073a3714371705175317031) = box27686_22_gram1037_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9174917397a1a980984090a8a08491749783807387a1408198a087a084a0a4908490a980a9409840a983a0738073403187a09840a37584939173a0738073a3714371705175317031 box27686_22_gram1037_run0_eq (box27686_22_gram1037_run32_eq)

def box27686_22_gram1037 : Tree 12 := .close 36 0x9174917397a1a980984090a8a08491749783807387a1408198a087a084a0a4908490a980a9409840a983a0738073403187a09840a37584939173a0738073a3714371705175317031
private theorem box27686_22_gram1037_checked : box27686_22_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1035_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1037_run (by decide +kernel)

def box27686_22_gram1035 : Tree 12 := .split 9 0x43515471a05184a7507375a1a47187317031 3 7 (101378774236981) box27686_22_gram1036 box27686_22_gram1037
private theorem box27686_22_gram1035_checked : box27686_22_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1033_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1035_run box27686_22_gram1035_left_eq box27686_22_gram1035_right_eq box27686_22_gram1036_checked box27686_22_gram1037_checked

def box27686_22_gram1033 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram1034 box27686_22_gram1035
private theorem box27686_22_gram1033_checked : box27686_22_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1029_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1033_run box27686_22_gram1033_left_eq box27686_22_gram1033_right_eq box27686_22_gram1034_checked box27686_22_gram1035_checked

def box27686_22_gram1029 : Tree 12 := .split 14 0x2130827392313210a273213032109230823021303210917321733271 1 10 (93948630028776) box27686_22_gram1030 box27686_22_gram1033
private theorem box27686_22_gram1029_checked : box27686_22_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1005_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1029_run box27686_22_gram1029_left_eq box27686_22_gram1029_right_eq box27686_22_gram1030_checked box27686_22_gram1033_checked

def box27686_22_gram1005 : Tree 12 := .split 0 0x0 3 7 (89527927366841) box27686_22_gram1006 box27686_22_gram1029
private theorem box27686_22_gram1005_checked : box27686_22_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram989_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1005_run box27686_22_gram1005_left_eq box27686_22_gram1005_right_eq box27686_22_gram1006_checked box27686_22_gram1029_checked

def box27686_22_gram989 : Tree 12 := .split 5 0x32102130321021303210 1 10 (71131076820883) box27686_22_gram990 box27686_22_gram1005
theorem box27686_22_gram989_checked : box27686_22_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram988_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram989_run box27686_22_gram989_left_eq box27686_22_gram989_right_eq box27686_22_gram990_checked box27686_22_gram1005_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
