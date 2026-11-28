module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

/-! # Gram checks for row 27688 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram15_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_13_gram75_run0 : Option (Grid 12) := box27688_13_gram75_run0Rows.map Grid.ofRows
private theorem box27688_13_gram75_run0_eq : (box27688_13_gram15_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_13_gram75_run0 := by decide +kernel

private theorem box27688_13_gram75_run : box27688_13_gram15_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_13_gram75_run0 :=
  box27688_13_gram75_run0_eq

private def box27688_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram75_run0 0 0 3 7 (65394931767721) false).map Grid.toRows)
private def box27688_13_gram75_left : Option (Grid 12) := box27688_13_gram75_leftRows.map Grid.ofRows
private theorem box27688_13_gram75_left_eq : splitChild? row27688Orientation.signs box27688_13_gram75_run0 0 0 3 7 (65394931767721) false = box27688_13_gram75_left := by decide +kernel

private def box27688_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram75_run0 0 0 3 7 (65394931767721) true).map Grid.toRows)
private def box27688_13_gram75_right : Option (Grid 12) := box27688_13_gram75_rightRows.map Grid.ofRows
private theorem box27688_13_gram75_right_eq : splitChild? row27688Orientation.signs box27688_13_gram75_run0 0 0 3 7 (65394931767721) true = box27688_13_gram75_right := by decide +kernel

private theorem box27688_13_gram76_run : box27688_13_gram75_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram75_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram75_left

private def box27688_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram75_left 0 0 1 7 (-49564264991084) false).map Grid.toRows)
private def box27688_13_gram76_left : Option (Grid 12) := box27688_13_gram76_leftRows.map Grid.ofRows
private theorem box27688_13_gram76_left_eq : splitChild? row27688Orientation.signs box27688_13_gram75_left 0 0 1 7 (-49564264991084) false = box27688_13_gram76_left := by decide +kernel

private def box27688_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram75_left 0 0 1 7 (-49564264991084) true).map Grid.toRows)
private def box27688_13_gram76_right : Option (Grid 12) := box27688_13_gram76_rightRows.map Grid.ofRows
private theorem box27688_13_gram76_right_eq : splitChild? row27688Orientation.signs box27688_13_gram75_left 0 0 1 7 (-49564264991084) true = box27688_13_gram76_right := by decide +kernel

private theorem box27688_13_gram77_run : box27688_13_gram76_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram76_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram76_left

private def box27688_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram76_left 0 0 3 7 (46538611935024) false).map Grid.toRows)
private def box27688_13_gram77_left : Option (Grid 12) := box27688_13_gram77_leftRows.map Grid.ofRows
private theorem box27688_13_gram77_left_eq : splitChild? row27688Orientation.signs box27688_13_gram76_left 0 0 3 7 (46538611935024) false = box27688_13_gram77_left := by decide +kernel

private def box27688_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram76_left 0 0 3 7 (46538611935024) true).map Grid.toRows)
private def box27688_13_gram77_right : Option (Grid 12) := box27688_13_gram77_rightRows.map Grid.ofRows
private theorem box27688_13_gram77_right_eq : splitChild? row27688Orientation.signs box27688_13_gram76_left 0 0 3 7 (46538611935024) true = box27688_13_gram77_right := by decide +kernel

private def box27688_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram77_left.bind (run row27688Orientation.signs 4 0x43a7a471a387a187))).map Grid.toRows)
private def box27688_13_gram78_run0 : Option (Grid 12) := box27688_13_gram78_run0Rows.map Grid.ofRows
private theorem box27688_13_gram78_run0_eq : (box27688_13_gram77_left.bind (run row27688Orientation.signs 4 0x43a7a471a387a187)) = box27688_13_gram78_run0 := by decide +kernel

private theorem box27688_13_gram78_run : box27688_13_gram77_left.bind (run row27688Orientation.signs 4 0x43a7a471a387a187) = box27688_13_gram78_run0 :=
  box27688_13_gram78_run0_eq

private def box27688_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram78_run0 0 0 1 7 (-60505251435462) false).map Grid.toRows)
private def box27688_13_gram78_left : Option (Grid 12) := box27688_13_gram78_leftRows.map Grid.ofRows
private theorem box27688_13_gram78_left_eq : splitChild? row27688Orientation.signs box27688_13_gram78_run0 0 0 1 7 (-60505251435462) false = box27688_13_gram78_left := by decide +kernel

private def box27688_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram78_run0 0 0 1 7 (-60505251435462) true).map Grid.toRows)
private def box27688_13_gram78_right : Option (Grid 12) := box27688_13_gram78_rightRows.map Grid.ofRows
private theorem box27688_13_gram78_right_eq : splitChild? row27688Orientation.signs box27688_13_gram78_run0 0 0 1 7 (-60505251435462) true = box27688_13_gram78_right := by decide +kernel

private def box27688_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram78_left.bind (run row27688Orientation.signs 8 0xb1a5b57375a1b0a7a187a087a1737031))).map Grid.toRows)
private def box27688_13_gram79_run0 : Option (Grid 12) := box27688_13_gram79_run0Rows.map Grid.ofRows
private theorem box27688_13_gram79_run0_eq : (box27688_13_gram78_left.bind (run row27688Orientation.signs 8 0xb1a5b57375a1b0a7a187a087a1737031)) = box27688_13_gram79_run0 := by decide +kernel

private theorem box27688_13_gram79_run : box27688_13_gram78_left.bind (run row27688Orientation.signs 8 0xb1a5b57375a1b0a7a187a087a1737031) = box27688_13_gram79_run0 :=
  box27688_13_gram79_run0_eq

private def box27688_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram79_run0 0 0 3 7 (37110452018676) false).map Grid.toRows)
private def box27688_13_gram79_left : Option (Grid 12) := box27688_13_gram79_leftRows.map Grid.ofRows
private theorem box27688_13_gram79_left_eq : splitChild? row27688Orientation.signs box27688_13_gram79_run0 0 0 3 7 (37110452018676) false = box27688_13_gram79_left := by decide +kernel

private def box27688_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram79_run0 0 0 3 7 (37110452018676) true).map Grid.toRows)
private def box27688_13_gram79_right : Option (Grid 12) := box27688_13_gram79_rightRows.map Grid.ofRows
private theorem box27688_13_gram79_right_eq : splitChild? row27688Orientation.signs box27688_13_gram79_run0 0 0 3 7 (37110452018676) true = box27688_13_gram79_right := by decide +kernel

private def box27688_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram79_left.bind (run row27688Orientation.signs 23 0xb49090a3b173b073b371a940b1a5a173a073b571a4714031a387a187a087b493b17381738073b371a37143717031))).map Grid.toRows)
private def box27688_13_gram80_run0 : Option (Grid 12) := box27688_13_gram80_run0Rows.map Grid.ofRows
private theorem box27688_13_gram80_run0_eq : (box27688_13_gram79_left.bind (run row27688Orientation.signs 23 0xb49090a3b173b073b371a940b1a5a173a073b571a4714031a387a187a087b493b17381738073b371a37143717031)) = box27688_13_gram80_run0 := by decide +kernel

private theorem box27688_13_gram80_run : box27688_13_gram79_left.bind (run row27688Orientation.signs 23 0xb49090a3b173b073b371a940b1a5a173a073b571a4714031a387a187a087b493b17381738073b371a37143717031) = box27688_13_gram80_run0 :=
  box27688_13_gram80_run0_eq

private def box27688_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram80_run0 0 0 1 7 (-65975744657651) false).map Grid.toRows)
private def box27688_13_gram80_left : Option (Grid 12) := box27688_13_gram80_leftRows.map Grid.ofRows
private theorem box27688_13_gram80_left_eq : splitChild? row27688Orientation.signs box27688_13_gram80_run0 0 0 1 7 (-65975744657651) false = box27688_13_gram80_left := by decide +kernel

private def box27688_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram80_run0 0 0 1 7 (-65975744657651) true).map Grid.toRows)
private def box27688_13_gram80_right : Option (Grid 12) := box27688_13_gram80_rightRows.map Grid.ofRows
private theorem box27688_13_gram80_right_eq : splitChild? row27688Orientation.signs box27688_13_gram80_run0 0 0 1 7 (-65975744657651) true = box27688_13_gram80_right := by decide +kernel

private def box27688_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram80_left.bind (run row27688Orientation.signs 32 0xa251a18752b671a521a5a17575a3b273b5627532b571b371537152b6b265b394b193b2737532b571b371b49052b6b394b193b573b2735273b073b3715371b4909140a287b1a5b394b19482732173b073904375a1b371a3714031b49082703270a187b1a5b394b193a1738173b073807391439043b37143717031))).map Grid.toRows)
private def box27688_13_gram81_run0 : Option (Grid 12) := box27688_13_gram81_run0Rows.map Grid.ofRows
private theorem box27688_13_gram81_run0_eq : (box27688_13_gram80_left.bind (run row27688Orientation.signs 32 0xa251a18752b671a521a5a17575a3b273b5627532b571b371537152b6b265b394b193b2737532b571b371b49052b6b394b193b573b2735273b073b3715371b4909140a287b1a5b394b19482732173b073904375a1b371a3714031b49082703270a187b1a5b394b193a1738173b073807391439043b37143717031)) = box27688_13_gram81_run0 := by decide +kernel

private def box27688_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram81_run0.bind (run row27688Orientation.signs 29 0xa251a18752b671a521a5a17575a3b273b5627532b571b371537152b6b265b394b193b2737532b571b371b49052b6b394b193b573b2735273b073))).map Grid.toRows)
private def box27688_13_gram81_run32 : Option (Grid 12) := box27688_13_gram81_run32Rows.map Grid.ofRows
private theorem box27688_13_gram81_run32_eq : (box27688_13_gram81_run0.bind (run row27688Orientation.signs 29 0xa251a18752b671a521a5a17575a3b273b5627532b571b371537152b6b265b394b193b2737532b571b371b49052b6b394b193b573b2735273b073)) = box27688_13_gram81_run32 := by decide +kernel

private theorem box27688_13_gram81_run : box27688_13_gram80_left.bind (run row27688Orientation.signs 61 0xa251a18752b671a521a5a17575a3b273b5627532b571b371537152b6b265b394b193b2737532b571b371b49052b6b394b193b573b2735273b073b3715371b4909140a287b1a5b394b19482732173b073904375a1b371a3714031b49082703270a187b1a5b394b193a1738173b073807391439043b37143717031) = box27688_13_gram81_run32 :=
  run_from_eq row27688Orientation.signs 32 29 0xa251a18752b671a521a5a17575a3b273b5627532b571b371537152b6b265b394b193b2737532b571b371b49052b6b394b193b573b2735273b073b3715371b4909140a287b1a5b394b19482732173b073904375a1b371a3714031b49082703270a187b1a5b394b193a1738173b073807391439043b37143717031 box27688_13_gram81_run0_eq (box27688_13_gram81_run32_eq)

def box27688_13_gram81 : Tree 12 := .close 61 0xa251a18752b671a521a5a17575a3b273b5627532b571b371537152b6b265b394b193b2737532b571b371b49052b6b394b193b573b2735273b073b3715371b4909140a287b1a5b394b19482732173b073904375a1b371a3714031b49082703270a187b1a5b394b193a1738173b073807391439043b37143717031
private theorem box27688_13_gram81_checked : box27688_13_gram81.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram81_run (by decide +kernel)

private def box27688_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram80_right.bind (run row27688Orientation.signs 17 0x71a5753252b6b573b27352735371b39475a1b4903270a187b0739043b37143717031))).map Grid.toRows)
private def box27688_13_gram82_run0 : Option (Grid 12) := box27688_13_gram82_run0Rows.map Grid.ofRows
private theorem box27688_13_gram82_run0_eq : (box27688_13_gram80_right.bind (run row27688Orientation.signs 17 0x71a5753252b6b573b27352735371b39475a1b4903270a187b0739043b37143717031)) = box27688_13_gram82_run0 := by decide +kernel

private theorem box27688_13_gram82_run : box27688_13_gram80_right.bind (run row27688Orientation.signs 17 0x71a5753252b6b573b27352735371b39475a1b4903270a187b0739043b37143717031) = box27688_13_gram82_run0 :=
  box27688_13_gram82_run0_eq

def box27688_13_gram82 : Tree 12 := .close 17 0x71a5753252b6b573b27352735371b39475a1b4903270a187b0739043b37143717031
private theorem box27688_13_gram82_checked : box27688_13_gram82.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram82_run (by decide +kernel)

def box27688_13_gram80 : Tree 12 := .split 23 0xb49090a3b173b073b371a940b1a5a173a073b571a4714031a387a187a087b493b17381738073b371a37143717031 1 7 (-65975744657651) box27688_13_gram81 box27688_13_gram82
private theorem box27688_13_gram80_checked : box27688_13_gram80.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram80_run box27688_13_gram80_left_eq box27688_13_gram80_right_eq box27688_13_gram81_checked box27688_13_gram82_checked

private def box27688_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram79_right.bind (run row27688Orientation.signs 14 0xb173b3a9b37575a35371a94075a3a471a173a0734031a38743717031))).map Grid.toRows)
private def box27688_13_gram83_run0 : Option (Grid 12) := box27688_13_gram83_run0Rows.map Grid.ofRows
private theorem box27688_13_gram83_run0_eq : (box27688_13_gram79_right.bind (run row27688Orientation.signs 14 0xb173b3a9b37575a35371a94075a3a471a173a0734031a38743717031)) = box27688_13_gram83_run0 := by decide +kernel

private theorem box27688_13_gram83_run : box27688_13_gram79_right.bind (run row27688Orientation.signs 14 0xb173b3a9b37575a35371a94075a3a471a173a0734031a38743717031) = box27688_13_gram83_run0 :=
  box27688_13_gram83_run0_eq

private def box27688_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram83_run0 0 0 1 7 (-65975744657651) false).map Grid.toRows)
private def box27688_13_gram83_left : Option (Grid 12) := box27688_13_gram83_leftRows.map Grid.ofRows
private theorem box27688_13_gram83_left_eq : splitChild? row27688Orientation.signs box27688_13_gram83_run0 0 0 1 7 (-65975744657651) false = box27688_13_gram83_left := by decide +kernel

private def box27688_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram83_run0 0 0 1 7 (-65975744657651) true).map Grid.toRows)
private def box27688_13_gram83_right : Option (Grid 12) := box27688_13_gram83_rightRows.map Grid.ofRows
private theorem box27688_13_gram83_right_eq : splitChild? row27688Orientation.signs box27688_13_gram83_run0 0 0 1 7 (-65975744657651) true = box27688_13_gram83_right := by decide +kernel

private def box27688_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram83_left.bind (run row27688Orientation.signs 32 0xb562b571b27152b621a5a175b265b193b273a2735273b5627532b5719140b3a952b6b26575a3b193b2735273b571b371537140313270a940b1a575a3b193a17391439043b571a471537143717031))).map Grid.toRows)
private def box27688_13_gram84_run0 : Option (Grid 12) := box27688_13_gram84_run0Rows.map Grid.ofRows
private theorem box27688_13_gram84_run0_eq : (box27688_13_gram83_left.bind (run row27688Orientation.signs 32 0xb562b571b27152b621a5a175b265b193b273a2735273b5627532b5719140b3a952b6b26575a3b193b2735273b571b371537140313270a940b1a575a3b193a17391439043b571a471537143717031)) = box27688_13_gram84_run0 := by decide +kernel

private def box27688_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram84_run0.bind (run row27688Orientation.signs 7 0xb562b571b27152b621a5a175b265))).map Grid.toRows)
private def box27688_13_gram84_run32 : Option (Grid 12) := box27688_13_gram84_run32Rows.map Grid.ofRows
private theorem box27688_13_gram84_run32_eq : (box27688_13_gram84_run0.bind (run row27688Orientation.signs 7 0xb562b571b27152b621a5a175b265)) = box27688_13_gram84_run32 := by decide +kernel

private theorem box27688_13_gram84_run : box27688_13_gram83_left.bind (run row27688Orientation.signs 39 0xb562b571b27152b621a5a175b265b193b273a2735273b5627532b5719140b3a952b6b26575a3b193b2735273b571b371537140313270a940b1a575a3b193a17391439043b571a471537143717031) = box27688_13_gram84_run32 :=
  run_from_eq row27688Orientation.signs 32 7 0xb562b571b27152b621a5a175b265b193b273a2735273b5627532b5719140b3a952b6b26575a3b193b2735273b571b371537140313270a940b1a575a3b193a17391439043b571a471537143717031 box27688_13_gram84_run0_eq (box27688_13_gram84_run32_eq)

def box27688_13_gram84 : Tree 12 := .close 39 0xb562b571b27152b621a5a175b265b193b273a2735273b5627532b5719140b3a952b6b26575a3b193b2735273b571b371537140313270a940b1a575a3b193a17391439043b571a471537143717031
private theorem box27688_13_gram84_checked : box27688_13_gram84.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram84_run (by decide +kernel)

private def box27688_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram83_right.bind (run row27688Orientation.signs 19 0x7152753252b675a3b27352732173b57153713270b1a5b37575a3b193b5739143537143717031))).map Grid.toRows)
private def box27688_13_gram85_run0 : Option (Grid 12) := box27688_13_gram85_run0Rows.map Grid.ofRows
private theorem box27688_13_gram85_run0_eq : (box27688_13_gram83_right.bind (run row27688Orientation.signs 19 0x7152753252b675a3b27352732173b57153713270b1a5b37575a3b193b5739143537143717031)) = box27688_13_gram85_run0 := by decide +kernel

private theorem box27688_13_gram85_run : box27688_13_gram83_right.bind (run row27688Orientation.signs 19 0x7152753252b675a3b27352732173b57153713270b1a5b37575a3b193b5739143537143717031) = box27688_13_gram85_run0 :=
  box27688_13_gram85_run0_eq

def box27688_13_gram85 : Tree 12 := .close 19 0x7152753252b675a3b27352732173b57153713270b1a5b37575a3b193b5739143537143717031
private theorem box27688_13_gram85_checked : box27688_13_gram85.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram85_run (by decide +kernel)

def box27688_13_gram83 : Tree 12 := .split 14 0xb173b3a9b37575a35371a94075a3a471a173a0734031a38743717031 1 7 (-65975744657651) box27688_13_gram84 box27688_13_gram85
private theorem box27688_13_gram83_checked : box27688_13_gram83.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram83_run box27688_13_gram83_left_eq box27688_13_gram83_right_eq box27688_13_gram84_checked box27688_13_gram85_checked

def box27688_13_gram79 : Tree 12 := .split 8 0xb1a5b57375a1b0a7a187a087a1737031 3 7 (37110452018676) box27688_13_gram80 box27688_13_gram83
private theorem box27688_13_gram79_checked : box27688_13_gram79.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram79_run box27688_13_gram79_left_eq box27688_13_gram79_right_eq box27688_13_gram80_checked box27688_13_gram83_checked

private def box27688_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram78_right.bind (run row27688Orientation.signs 21 0xa9404031b571b471a471537143719541327043a7b1a7b0a7a187a087b174a17380737581a47175417031))).map Grid.toRows)
private def box27688_13_gram86_run0 : Option (Grid 12) := box27688_13_gram86_run0Rows.map Grid.ofRows
private theorem box27688_13_gram86_run0_eq : (box27688_13_gram78_right.bind (run row27688Orientation.signs 21 0xa9404031b571b471a471537143719541327043a7b1a7b0a7a187a087b174a17380737581a47175417031)) = box27688_13_gram86_run0 := by decide +kernel

private theorem box27688_13_gram86_run : box27688_13_gram78_right.bind (run row27688Orientation.signs 21 0xa9404031b571b471a471537143719541327043a7b1a7b0a7a187a087b174a17380737581a47175417031) = box27688_13_gram86_run0 :=
  box27688_13_gram86_run0_eq

private def box27688_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram86_run0 0 0 3 7 (37110452018676) false).map Grid.toRows)
private def box27688_13_gram86_left : Option (Grid 12) := box27688_13_gram86_leftRows.map Grid.ofRows
private theorem box27688_13_gram86_left_eq : splitChild? row27688Orientation.signs box27688_13_gram86_run0 0 0 3 7 (37110452018676) false = box27688_13_gram86_left := by decide +kernel

private def box27688_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram86_run0 0 0 3 7 (37110452018676) true).map Grid.toRows)
private def box27688_13_gram86_right : Option (Grid 12) := box27688_13_gram86_rightRows.map Grid.ofRows
private theorem box27688_13_gram86_right_eq : splitChild? row27688Orientation.signs box27688_13_gram86_run0 0 0 3 7 (37110452018676) true = box27688_13_gram86_right := by decide +kernel

private def box27688_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram86_left.bind (run row27688Orientation.signs 32 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a94098409140321084a761a597b4b39475a390a38273b17391732173b073a65386536352a471b3715371b490a4902180a9403210b3a9b1a597b475a390a382735273b173a1732173b073a07363728671a471b37153714031218082703270a940b3a9a387a187a087b1a575a390a370838273a1738173a0738073a371537143717031))).map Grid.toRows)
private def box27688_13_gram87_run0 : Option (Grid 12) := box27688_13_gram87_run0Rows.map Grid.ofRows
private theorem box27688_13_gram87_run0_eq : (box27688_13_gram86_left.bind (run row27688Orientation.signs 32 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a94098409140321084a761a597b4b39475a390a38273b17391732173b073a65386536352a471b3715371b490a4902180a9403210b3a9b1a597b475a390a382735273b173a1732173b073a07363728671a471b37153714031218082703270a940b3a9a387a187a087b1a575a390a370838273a1738173a0738073a371537143717031)) = box27688_13_gram87_run0 := by decide +kernel

private def box27688_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram87_run0.bind (run row27688Orientation.signs 32 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a94098409140321084a761a597b4b39475a390a38273b17391732173b073a65386536352a471b3715371b490a4902180a9403210b3a9b1a597b475a390a382735273))).map Grid.toRows)
private def box27688_13_gram87_run32 : Option (Grid 12) := box27688_13_gram87_run32Rows.map Grid.ofRows
private theorem box27688_13_gram87_run32_eq : (box27688_13_gram87_run0.bind (run row27688Orientation.signs 32 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a94098409140321084a761a597b4b39475a390a38273b17391732173b073a65386536352a471b3715371b490a4902180a9403210b3a9b1a597b475a390a382735273)) = box27688_13_gram87_run32 := by decide +kernel

private def box27688_13_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram87_run32.bind (run row27688Orientation.signs 32 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a940))).map Grid.toRows)
private def box27688_13_gram87_run64 : Option (Grid 12) := box27688_13_gram87_run64Rows.map Grid.ofRows
private theorem box27688_13_gram87_run64_eq : (box27688_13_gram87_run32.bind (run row27688Orientation.signs 32 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a940)) = box27688_13_gram87_run64 := by decide +kernel

private def box27688_13_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram87_run64.bind (run row27688Orientation.signs 32 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b371))).map Grid.toRows)
private def box27688_13_gram87_run96 : Option (Grid 12) := box27688_13_gram87_run96Rows.map Grid.ofRows
private theorem box27688_13_gram87_run96_eq : (box27688_13_gram87_run64.bind (run row27688Orientation.signs 32 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b371)) = box27688_13_gram87_run96 := by decide +kernel

private def box27688_13_gram87_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram87_run96.bind (run row27688Orientation.signs 10 0x76535372763275815371321085ba63b752b6b576))).map Grid.toRows)
private def box27688_13_gram87_run128 : Option (Grid 12) := box27688_13_gram87_run128Rows.map Grid.ofRows
private theorem box27688_13_gram87_run128_eq : (box27688_13_gram87_run96.bind (run row27688Orientation.signs 10 0x76535372763275815371321085ba63b752b6b576)) = box27688_13_gram87_run128 := by decide +kernel

private theorem box27688_13_gram87_run : box27688_13_gram86_left.bind (run row27688Orientation.signs 138 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a94098409140321084a761a597b4b39475a390a38273b17391732173b073a65386536352a471b3715371b490a4902180a9403210b3a9b1a597b475a390a382735273b173a1732173b073a07363728671a471b37153714031218082703270a940b3a9a387a187a087b1a575a390a370838273a1738173a0738073a371537143717031) = box27688_13_gram87_run128 :=
  run_from_eq row27688Orientation.signs 32 106 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a94098409140321084a761a597b4b39475a390a38273b17391732173b073a65386536352a471b3715371b490a4902180a9403210b3a9b1a597b475a390a382735273b173a1732173b073a07363728671a471b37153714031218082703270a940b3a9a387a187a087b1a575a390a370838273a1738173a0738073a371537143717031 box27688_13_gram87_run0_eq (run_from_eq row27688Orientation.signs 32 74 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a94098409140321084a761a597b4b39475a390a38273b17391732173b073a65386536352a471b3715371b490a4902180a9403210b3a9b1a597b475a390a382735273 box27688_13_gram87_run32_eq (run_from_eq row27688Orientation.signs 32 42 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a940 box27688_13_gram87_run64_eq (run_from_eq row27688Orientation.signs 32 10 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b371 box27688_13_gram87_run96_eq (box27688_13_gram87_run128_eq))))

def box27688_13_gram87 : Tree 12 := .close 138 0x76535372763275815371321085ba63b752b6b57621a5b39475a3b2732173765376327532b871b571b3715371b490321063b9a28752b6b39475a390a39673b573b27382735273b1732173b073635276327532b37153719731b4902180a9409140321063b952b6968597b4b394b19495a375a390a39873b573b2738273527391732173b0739571b371537197318621b4902180a94098409140321084a761a597b4b39475a390a38273b17391732173b073a65386536352a471b3715371b490a4902180a9403210b3a9b1a597b475a390a382735273b173a1732173b073a07363728671a471b37153714031218082703270a940b3a9a387a187a087b1a575a390a370838273a1738173a0738073a371537143717031
private theorem box27688_13_gram87_checked : box27688_13_gram87.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram87_run (by decide +kernel)

private def box27688_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram86_right.bind (run row27688Orientation.signs 32 0x32b73275b26575a3b5735273b562537152b6b26575a3b573b27352737532b37153713210b3a952b6b17575a3b573b2735273b1732173b3713270a940b3a9a387a087b1a57031))).map Grid.toRows)
private def box27688_13_gram88_run0 : Option (Grid 12) := box27688_13_gram88_run0Rows.map Grid.ofRows
private theorem box27688_13_gram88_run0_eq : (box27688_13_gram86_right.bind (run row27688Orientation.signs 32 0x32b73275b26575a3b5735273b562537152b6b26575a3b573b27352737532b37153713210b3a952b6b17575a3b573b2735273b1732173b3713270a940b3a9a387a087b1a57031)) = box27688_13_gram88_run0 := by decide +kernel

private def box27688_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram88_run0.bind (run row27688Orientation.signs 3 0x32b73275b265))).map Grid.toRows)
private def box27688_13_gram88_run32 : Option (Grid 12) := box27688_13_gram88_run32Rows.map Grid.ofRows
private theorem box27688_13_gram88_run32_eq : (box27688_13_gram88_run0.bind (run row27688Orientation.signs 3 0x32b73275b265)) = box27688_13_gram88_run32 := by decide +kernel

private theorem box27688_13_gram88_run : box27688_13_gram86_right.bind (run row27688Orientation.signs 35 0x32b73275b26575a3b5735273b562537152b6b26575a3b573b27352737532b37153713210b3a952b6b17575a3b573b2735273b1732173b3713270a940b3a9a387a087b1a57031) = box27688_13_gram88_run32 :=
  run_from_eq row27688Orientation.signs 32 3 0x32b73275b26575a3b5735273b562537152b6b26575a3b573b27352737532b37153713210b3a952b6b17575a3b573b2735273b1732173b3713270a940b3a9a387a087b1a57031 box27688_13_gram88_run0_eq (box27688_13_gram88_run32_eq)

def box27688_13_gram88 : Tree 12 := .close 35 0x32b73275b26575a3b5735273b562537152b6b26575a3b573b27352737532b37153713210b3a952b6b17575a3b573b2735273b1732173b3713270a940b3a9a387a087b1a57031
private theorem box27688_13_gram88_checked : box27688_13_gram88.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram88_run (by decide +kernel)

def box27688_13_gram86 : Tree 12 := .split 21 0xa9404031b571b471a471537143719541327043a7b1a7b0a7a187a087b174a17380737581a47175417031 3 7 (37110452018676) box27688_13_gram87 box27688_13_gram88
private theorem box27688_13_gram86_checked : box27688_13_gram86.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram86_run box27688_13_gram86_left_eq box27688_13_gram86_right_eq box27688_13_gram87_checked box27688_13_gram88_checked

def box27688_13_gram78 : Tree 12 := .split 4 0x43a7a471a387a187 1 7 (-60505251435462) box27688_13_gram79 box27688_13_gram86
private theorem box27688_13_gram78_checked : box27688_13_gram78.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram78_run box27688_13_gram78_left_eq box27688_13_gram78_right_eq box27688_13_gram79_checked box27688_13_gram86_checked

private def box27688_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram77_right.bind (run row27688Orientation.signs 8 0x43a7b37575a3a471a173a387a0877031))).map Grid.toRows)
private def box27688_13_gram89_run0 : Option (Grid 12) := box27688_13_gram89_run0Rows.map Grid.ofRows
private theorem box27688_13_gram89_run0_eq : (box27688_13_gram77_right.bind (run row27688Orientation.signs 8 0x43a7b37575a3a471a173a387a0877031)) = box27688_13_gram89_run0 := by decide +kernel

private theorem box27688_13_gram89_run : box27688_13_gram77_right.bind (run row27688Orientation.signs 8 0x43a7b37575a3a471a173a387a0877031) = box27688_13_gram89_run0 :=
  box27688_13_gram89_run0_eq

private def box27688_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram89_run0 0 0 1 7 (-60505251435462) false).map Grid.toRows)
private def box27688_13_gram89_left : Option (Grid 12) := box27688_13_gram89_leftRows.map Grid.ofRows
private theorem box27688_13_gram89_left_eq : splitChild? row27688Orientation.signs box27688_13_gram89_run0 0 0 1 7 (-60505251435462) false = box27688_13_gram89_left := by decide +kernel

private def box27688_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram89_run0 0 0 1 7 (-60505251435462) true).map Grid.toRows)
private def box27688_13_gram89_right : Option (Grid 12) := box27688_13_gram89_rightRows.map Grid.ofRows
private theorem box27688_13_gram89_right_eq : splitChild? row27688Orientation.signs box27688_13_gram89_run0 0 0 1 7 (-60505251435462) true = box27688_13_gram89_right := by decide +kernel

private def box27688_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram89_left.bind (run row27688Orientation.signs 8 0xa940a4714031a1878173a07343717031))).map Grid.toRows)
private def box27688_13_gram90_run0 : Option (Grid 12) := box27688_13_gram90_run0Rows.map Grid.ofRows
private theorem box27688_13_gram90_run0_eq : (box27688_13_gram89_left.bind (run row27688Orientation.signs 8 0xa940a4714031a1878173a07343717031)) = box27688_13_gram90_run0 := by decide +kernel

private theorem box27688_13_gram90_run : box27688_13_gram89_left.bind (run row27688Orientation.signs 8 0xa940a4714031a1878173a07343717031) = box27688_13_gram90_run0 :=
  box27688_13_gram90_run0_eq

private def box27688_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram90_run0 0 0 3 7 (55966771851372) false).map Grid.toRows)
private def box27688_13_gram90_left : Option (Grid 12) := box27688_13_gram90_leftRows.map Grid.ofRows
private theorem box27688_13_gram90_left_eq : splitChild? row27688Orientation.signs box27688_13_gram90_run0 0 0 3 7 (55966771851372) false = box27688_13_gram90_left := by decide +kernel

private def box27688_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram90_run0 0 0 3 7 (55966771851372) true).map Grid.toRows)
private def box27688_13_gram90_right : Option (Grid 12) := box27688_13_gram90_rightRows.map Grid.ofRows
private theorem box27688_13_gram90_right_eq : splitChild? row27688Orientation.signs box27688_13_gram90_run0 0 0 3 7 (55966771851372) true = box27688_13_gram90_right := by decide +kernel

private def box27688_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram90_left.bind (run row27688Orientation.signs 20 0x327575a35372a352537152b675a3b573b273a273527353713270b3a9a387b37575a3b57353717031))).map Grid.toRows)
private def box27688_13_gram91_run0 : Option (Grid 12) := box27688_13_gram91_run0Rows.map Grid.ofRows
private theorem box27688_13_gram91_run0_eq : (box27688_13_gram90_left.bind (run row27688Orientation.signs 20 0x327575a35372a352537152b675a3b573b273a273527353713270b3a9a387b37575a3b57353717031)) = box27688_13_gram91_run0 := by decide +kernel

private theorem box27688_13_gram91_run : box27688_13_gram90_left.bind (run row27688Orientation.signs 20 0x327575a35372a352537152b675a3b573b273a273527353713270b3a9a387b37575a3b57353717031) = box27688_13_gram91_run0 :=
  box27688_13_gram91_run0_eq

def box27688_13_gram91 : Tree 12 := .close 20 0x327575a35372a352537152b675a3b573b273a273527353713270b3a9a387b37575a3b57353717031
private theorem box27688_13_gram91_checked : box27688_13_gram91.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram91_run (by decide +kernel)

private def box27688_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram90_right.bind (run row27688Orientation.signs 17 0x52b6b5a352a3b573b273a273b37153713270b3a7b1a7a387b17575a3b173a1737031))).map Grid.toRows)
private def box27688_13_gram92_run0 : Option (Grid 12) := box27688_13_gram92_run0Rows.map Grid.ofRows
private theorem box27688_13_gram92_run0_eq : (box27688_13_gram90_right.bind (run row27688Orientation.signs 17 0x52b6b5a352a3b573b273a273b37153713270b3a7b1a7a387b17575a3b173a1737031)) = box27688_13_gram92_run0 := by decide +kernel

private theorem box27688_13_gram92_run : box27688_13_gram90_right.bind (run row27688Orientation.signs 17 0x52b6b5a352a3b573b273a273b37153713270b3a7b1a7a387b17575a3b173a1737031) = box27688_13_gram92_run0 :=
  box27688_13_gram92_run0_eq

def box27688_13_gram92 : Tree 12 := .close 17 0x52b6b5a352a3b573b273a273b37153713270b3a7b1a7a387b17575a3b173a1737031
private theorem box27688_13_gram92_checked : box27688_13_gram92.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram92_run (by decide +kernel)

def box27688_13_gram90 : Tree 12 := .split 8 0xa940a4714031a1878173a07343717031 3 7 (55966771851372) box27688_13_gram91 box27688_13_gram92
private theorem box27688_13_gram90_checked : box27688_13_gram90.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram90_run box27688_13_gram90_left_eq box27688_13_gram90_right_eq box27688_13_gram91_checked box27688_13_gram92_checked

private theorem box27688_13_gram93_run : box27688_13_gram89_right.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram89_right :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram89_right

private def box27688_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram89_right 0 0 3 7 (55966771851372) false).map Grid.toRows)
private def box27688_13_gram93_left : Option (Grid 12) := box27688_13_gram93_leftRows.map Grid.ofRows
private theorem box27688_13_gram93_left_eq : splitChild? row27688Orientation.signs box27688_13_gram89_right 0 0 3 7 (55966771851372) false = box27688_13_gram93_left := by decide +kernel

private def box27688_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram89_right 0 0 3 7 (55966771851372) true).map Grid.toRows)
private def box27688_13_gram93_right : Option (Grid 12) := box27688_13_gram93_rightRows.map Grid.ofRows
private theorem box27688_13_gram93_right_eq : splitChild? row27688Orientation.signs box27688_13_gram89_right 0 0 3 7 (55966771851372) true = box27688_13_gram93_right := by decide +kernel

private def box27688_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram93_left.bind (run row27688Orientation.signs 12 0x52b6b573b27352733270b3a9a387b37575a3a97353717031))).map Grid.toRows)
private def box27688_13_gram94_run0 : Option (Grid 12) := box27688_13_gram94_run0Rows.map Grid.ofRows
private theorem box27688_13_gram94_run0_eq : (box27688_13_gram93_left.bind (run row27688Orientation.signs 12 0x52b6b573b27352733270b3a9a387b37575a3a97353717031)) = box27688_13_gram94_run0 := by decide +kernel

private theorem box27688_13_gram94_run : box27688_13_gram93_left.bind (run row27688Orientation.signs 12 0x52b6b573b27352733270b3a9a387b37575a3a97353717031) = box27688_13_gram94_run0 :=
  box27688_13_gram94_run0_eq

def box27688_13_gram94 : Tree 12 := .close 12 0x52b6b573b27352733270b3a9a387b37575a3a97353717031
private theorem box27688_13_gram94_checked : box27688_13_gram94.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram94_run (by decide +kernel)

private def box27688_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram93_right.bind (run row27688Orientation.signs 10 0x52b6b5a352a3b573b273a2733270b3a7a3877031))).map Grid.toRows)
private def box27688_13_gram95_run0 : Option (Grid 12) := box27688_13_gram95_run0Rows.map Grid.ofRows
private theorem box27688_13_gram95_run0_eq : (box27688_13_gram93_right.bind (run row27688Orientation.signs 10 0x52b6b5a352a3b573b273a2733270b3a7a3877031)) = box27688_13_gram95_run0 := by decide +kernel

private theorem box27688_13_gram95_run : box27688_13_gram93_right.bind (run row27688Orientation.signs 10 0x52b6b5a352a3b573b273a2733270b3a7a3877031) = box27688_13_gram95_run0 :=
  box27688_13_gram95_run0_eq

def box27688_13_gram95 : Tree 12 := .close 10 0x52b6b5a352a3b573b273a2733270b3a7a3877031
private theorem box27688_13_gram95_checked : box27688_13_gram95.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram95_run (by decide +kernel)

def box27688_13_gram93 : Tree 12 := .split 0 0x0 3 7 (55966771851372) box27688_13_gram94 box27688_13_gram95
private theorem box27688_13_gram93_checked : box27688_13_gram93.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram93_run box27688_13_gram93_left_eq box27688_13_gram93_right_eq box27688_13_gram94_checked box27688_13_gram95_checked

def box27688_13_gram89 : Tree 12 := .split 8 0x43a7b37575a3a471a173a387a0877031 1 7 (-60505251435462) box27688_13_gram90 box27688_13_gram93
private theorem box27688_13_gram89_checked : box27688_13_gram89.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram89_run box27688_13_gram89_left_eq box27688_13_gram89_right_eq box27688_13_gram90_checked box27688_13_gram93_checked

def box27688_13_gram77 : Tree 12 := .split 0 0x0 3 7 (46538611935024) box27688_13_gram78 box27688_13_gram89
private theorem box27688_13_gram77_checked : box27688_13_gram77.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram77_run box27688_13_gram77_left_eq box27688_13_gram77_right_eq box27688_13_gram78_checked box27688_13_gram89_checked

private def box27688_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram76_right.bind (run row27688Orientation.signs 19 0x21733210217321303210217332102173321021732130a4713270b1a7a187b174758175417031))).map Grid.toRows)
private def box27688_13_gram96_run0 : Option (Grid 12) := box27688_13_gram96_run0Rows.map Grid.ofRows
private theorem box27688_13_gram96_run0_eq : (box27688_13_gram76_right.bind (run row27688Orientation.signs 19 0x21733210217321303210217332102173321021732130a4713270b1a7a187b174758175417031)) = box27688_13_gram96_run0 := by decide +kernel

private theorem box27688_13_gram96_run : box27688_13_gram76_right.bind (run row27688Orientation.signs 19 0x21733210217321303210217332102173321021732130a4713270b1a7a187b174758175417031) = box27688_13_gram96_run0 :=
  box27688_13_gram96_run0_eq

private def box27688_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram96_run0 0 0 3 7 (46538611935024) false).map Grid.toRows)
private def box27688_13_gram96_left : Option (Grid 12) := box27688_13_gram96_leftRows.map Grid.ofRows
private theorem box27688_13_gram96_left_eq : splitChild? row27688Orientation.signs box27688_13_gram96_run0 0 0 3 7 (46538611935024) false = box27688_13_gram96_left := by decide +kernel

private def box27688_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram96_run0 0 0 3 7 (46538611935024) true).map Grid.toRows)
private def box27688_13_gram96_right : Option (Grid 12) := box27688_13_gram96_rightRows.map Grid.ofRows
private theorem box27688_13_gram96_right_eq : splitChild? row27688Orientation.signs box27688_13_gram96_run0 0 0 3 7 (46538611935024) true = box27688_13_gram96_right := by decide +kernel

private def box27688_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram96_left.bind (run row27688Orientation.signs 30 0x719491738173217397b421303210b4a7a471973121303210a18771949174917321732130321097b42173b4a7a471973121303210a187917481732173))).map Grid.toRows)
private def box27688_13_gram97_run0 : Option (Grid 12) := box27688_13_gram97_run0Rows.map Grid.ofRows
private theorem box27688_13_gram97_run0_eq : (box27688_13_gram96_left.bind (run row27688Orientation.signs 30 0x719491738173217397b421303210b4a7a471973121303210a18771949174917321732130321097b42173b4a7a471973121303210a187917481732173)) = box27688_13_gram97_run0 := by decide +kernel

private theorem box27688_13_gram97_run : box27688_13_gram96_left.bind (run row27688Orientation.signs 30 0x719491738173217397b421303210b4a7a471973121303210a18771949174917321732130321097b42173b4a7a471973121303210a187917481732173) = box27688_13_gram97_run0 :=
  box27688_13_gram97_run0_eq

private def box27688_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram97_run0 0 0 1 7 (-39128351171558) false).map Grid.toRows)
private def box27688_13_gram97_left : Option (Grid 12) := box27688_13_gram97_leftRows.map Grid.ofRows
private theorem box27688_13_gram97_left_eq : splitChild? row27688Orientation.signs box27688_13_gram97_run0 0 0 1 7 (-39128351171558) false = box27688_13_gram97_left := by decide +kernel

private def box27688_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram97_run0 0 0 1 7 (-39128351171558) true).map Grid.toRows)
private def box27688_13_gram97_right : Option (Grid 12) := box27688_13_gram97_rightRows.map Grid.ofRows
private theorem box27688_13_gram97_right_eq : splitChild? row27688Orientation.signs box27688_13_gram97_run0 0 0 1 7 (-39128351171558) true = box27688_13_gram97_right := by decide +kernel

private def box27688_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram97_left.bind (run row27688Orientation.signs 19 0xa175753252b6b273b3a9a9745273b571a471b371a37197313210b1a7a1872173537121303210))).map Grid.toRows)
private def box27688_13_gram98_run0 : Option (Grid 12) := box27688_13_gram98_run0Rows.map Grid.ofRows
private theorem box27688_13_gram98_run0_eq : (box27688_13_gram97_left.bind (run row27688Orientation.signs 19 0xa175753252b6b273b3a9a9745273b571a471b371a37197313210b1a7a1872173537121303210)) = box27688_13_gram98_run0 := by decide +kernel

private theorem box27688_13_gram98_run : box27688_13_gram97_left.bind (run row27688Orientation.signs 19 0xa175753252b6b273b3a9a9745273b571a471b371a37197313210b1a7a1872173537121303210) = box27688_13_gram98_run0 :=
  box27688_13_gram98_run0_eq

def box27688_13_gram98 : Tree 12 := .close 19 0xa175753252b6b273b3a9a9745273b571a471b371a37197313210b1a7a1872173537121303210
private theorem box27688_13_gram98_checked : box27688_13_gram98.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram98_run (by decide +kernel)

private def box27688_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram97_right.bind (run row27688Orientation.signs 3 0x40a9a4878471))).map Grid.toRows)
private def box27688_13_gram99_run0 : Option (Grid 12) := box27688_13_gram99_run0Rows.map Grid.ofRows
private theorem box27688_13_gram99_run0_eq : (box27688_13_gram97_right.bind (run row27688Orientation.signs 3 0x40a9a4878471)) = box27688_13_gram99_run0 := by decide +kernel

private theorem box27688_13_gram99_run : box27688_13_gram97_right.bind (run row27688Orientation.signs 3 0x40a9a4878471) = box27688_13_gram99_run0 :=
  box27688_13_gram99_run0_eq

def box27688_13_gram99 : Tree 12 := .close 3 0x40a9a4878471
private theorem box27688_13_gram99_checked : box27688_13_gram99.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram99_run (by decide +kernel)

def box27688_13_gram97 : Tree 12 := .split 30 0x719491738173217397b421303210b4a7a471973121303210a18771949174917321732130321097b42173b4a7a471973121303210a187917481732173 1 7 (-39128351171558) box27688_13_gram98 box27688_13_gram99
private theorem box27688_13_gram97_checked : box27688_13_gram97.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram97_run box27688_13_gram97_left_eq box27688_13_gram97_right_eq box27688_13_gram98_checked box27688_13_gram99_checked

private def box27688_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram96_right.bind (run row27688Orientation.signs 32 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b696a3b27352732173a953a6536352b571b37153712130321063b952b6a67575a3b2735273b1732173b571b371537121303210b3a996b775a3b1932173a95363729571b3715371973121303210b3a975a3b17391732173b3715371a94021303210b3a9917497a32173a0734031a9402130321043a7a387a0872173703121303210))).map Grid.toRows)
private def box27688_13_gram100_run0 : Option (Grid 12) := box27688_13_gram100_run0Rows.map Grid.ofRows
private theorem box27688_13_gram100_run0_eq : (box27688_13_gram96_right.bind (run row27688Orientation.signs 32 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b696a3b27352732173a953a6536352b571b37153712130321063b952b6a67575a3b2735273b1732173b571b371537121303210b3a996b775a3b1932173a95363729571b3715371973121303210b3a975a3b17391732173b3715371a94021303210b3a9917497a32173a0734031a9402130321043a7a387a0872173703121303210)) = box27688_13_gram100_run0 := by decide +kernel

private def box27688_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram100_run0.bind (run row27688Orientation.signs 32 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b696a3b27352732173a953a6536352b571b37153712130321063b952b6a67575a3b2735273b1732173b571b371537121303210b3a996b775a3b1932173a9536372))).map Grid.toRows)
private def box27688_13_gram100_run32 : Option (Grid 12) := box27688_13_gram100_run32Rows.map Grid.ofRows
private theorem box27688_13_gram100_run32_eq : (box27688_13_gram100_run0.bind (run row27688Orientation.signs 32 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b696a3b27352732173a953a6536352b571b37153712130321063b952b6a67575a3b2735273b1732173b571b371537121303210b3a996b775a3b1932173a9536372)) = box27688_13_gram100_run32 := by decide +kernel

private def box27688_13_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram100_run32.bind (run row27688Orientation.signs 20 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b6))).map Grid.toRows)
private def box27688_13_gram100_run64 : Option (Grid 12) := box27688_13_gram100_run64Rows.map Grid.ofRows
private theorem box27688_13_gram100_run64_eq : (box27688_13_gram100_run32.bind (run row27688Orientation.signs 20 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b6)) = box27688_13_gram100_run64 := by decide +kernel

private theorem box27688_13_gram100_run : box27688_13_gram96_right.bind (run row27688Orientation.signs 84 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b696a3b27352732173a953a6536352b571b37153712130321063b952b6a67575a3b2735273b1732173b571b371537121303210b3a996b775a3b1932173a95363729571b3715371973121303210b3a975a3b17391732173b3715371a94021303210b3a9917497a32173a0734031a9402130321043a7a387a0872173703121303210) = box27688_13_gram100_run64 :=
  run_from_eq row27688Orientation.signs 32 52 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b696a3b27352732173a953a6536352b571b37153712130321063b952b6a67575a3b2735273b1732173b571b371537121303210b3a996b775a3b1932173a95363729571b3715371973121303210b3a975a3b17391732173b3715371a94021303210b3a9917497a32173a0734031a9402130321043a7a387a0872173703121303210 box27688_13_gram100_run0_eq (run_from_eq row27688Orientation.signs 32 20 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b696a3b27352732173a953a6536352b571b37153712130321063b952b6a67575a3b2735273b1732173b571b371537121303210b3a996b775a3b1932173a9536372 box27688_13_gram100_run32_eq (box27688_13_gram100_run64_eq))

def box27688_13_gram100 : Tree 12 := .close 84 0x106363726072706276b1603163b961b7b176617596a375a3a673a65363527632321063b9b3a952b696a3b27352732173a953a6536352b571b37153712130321063b952b6a67575a3b2735273b1732173b571b371537121303210b3a996b775a3b1932173a95363729571b3715371973121303210b3a975a3b17391732173b3715371a94021303210b3a9917497a32173a0734031a9402130321043a7a387a0872173703121303210
private theorem box27688_13_gram100_checked : box27688_13_gram100.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram100_run (by decide +kernel)

def box27688_13_gram96 : Tree 12 := .split 19 0x21733210217321303210217332102173321021732130a4713270b1a7a187b174758175417031 3 7 (46538611935024) box27688_13_gram97 box27688_13_gram100
private theorem box27688_13_gram96_checked : box27688_13_gram96.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram96_run box27688_13_gram96_left_eq box27688_13_gram96_right_eq box27688_13_gram97_checked box27688_13_gram100_checked

def box27688_13_gram76 : Tree 12 := .split 0 0x0 1 7 (-49564264991084) box27688_13_gram77 box27688_13_gram96
private theorem box27688_13_gram76_checked : box27688_13_gram76.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram76_run box27688_13_gram76_left_eq box27688_13_gram76_right_eq box27688_13_gram77_checked box27688_13_gram96_checked

private def box27688_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram75_right.bind (run row27688Orientation.signs 19 0x73855083857380737031a387538773857583b57385735387738597a3758375a3b3a7b397a387))).map Grid.toRows)
private def box27688_13_gram101_run0 : Option (Grid 12) := box27688_13_gram101_run0Rows.map Grid.ofRows
private theorem box27688_13_gram101_run0_eq : (box27688_13_gram75_right.bind (run row27688Orientation.signs 19 0x73855083857380737031a387538773857583b57385735387738597a3758375a3b3a7b397a387)) = box27688_13_gram101_run0 := by decide +kernel

private theorem box27688_13_gram101_run : box27688_13_gram75_right.bind (run row27688Orientation.signs 19 0x73855083857380737031a387538773857583b57385735387738597a3758375a3b3a7b397a387) = box27688_13_gram101_run0 :=
  box27688_13_gram101_run0_eq

private def box27688_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram101_run0 0 0 1 7 (-49564264991084) false).map Grid.toRows)
private def box27688_13_gram101_left : Option (Grid 12) := box27688_13_gram101_leftRows.map Grid.ofRows
private theorem box27688_13_gram101_left_eq : splitChild? row27688Orientation.signs box27688_13_gram101_run0 0 0 1 7 (-49564264991084) false = box27688_13_gram101_left := by decide +kernel

private def box27688_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram101_run0 0 0 1 7 (-49564264991084) true).map Grid.toRows)
private def box27688_13_gram101_right : Option (Grid 12) := box27688_13_gram101_rightRows.map Grid.ofRows
private theorem box27688_13_gram101_right_eq : splitChild? row27688Orientation.signs box27688_13_gram101_run0 0 0 1 7 (-49564264991084) true = box27688_13_gram101_right := by decide +kernel

private def box27688_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram101_left.bind (run row27688Orientation.signs 24 0x70515031538752b6b5a375a38573a3875387b3a5738575a38573a3875387738575a38573a3875387738575a3b3a7a387))).map Grid.toRows)
private def box27688_13_gram102_run0 : Option (Grid 12) := box27688_13_gram102_run0Rows.map Grid.ofRows
private theorem box27688_13_gram102_run0_eq : (box27688_13_gram101_left.bind (run row27688Orientation.signs 24 0x70515031538752b6b5a375a38573a3875387b3a5738575a38573a3875387738575a38573a3875387738575a3b3a7a387)) = box27688_13_gram102_run0 := by decide +kernel

private theorem box27688_13_gram102_run : box27688_13_gram101_left.bind (run row27688Orientation.signs 24 0x70515031538752b6b5a375a38573a3875387b3a5738575a38573a3875387738575a38573a3875387738575a3b3a7a387) = box27688_13_gram102_run0 :=
  box27688_13_gram102_run0_eq

private def box27688_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram102_run0 0 0 3 7 (76619414413206) false).map Grid.toRows)
private def box27688_13_gram102_left : Option (Grid 12) := box27688_13_gram102_leftRows.map Grid.ofRows
private theorem box27688_13_gram102_left_eq : splitChild? row27688Orientation.signs box27688_13_gram102_run0 0 0 3 7 (76619414413206) false = box27688_13_gram102_left := by decide +kernel

private def box27688_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram102_run0 0 0 3 7 (76619414413206) true).map Grid.toRows)
private def box27688_13_gram102_right : Option (Grid 12) := box27688_13_gram102_rightRows.map Grid.ofRows
private theorem box27688_13_gram102_right_eq : splitChild? row27688Orientation.signs box27688_13_gram102_run0 0 0 3 7 (76619414413206) true = box27688_13_gram102_right := by decide +kernel

private def box27688_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram102_left.bind (run row27688Orientation.signs 20 0x7532325132702150538752b6b265b5a375a3b2735273705150313270b3a7a387538775a385737031))).map Grid.toRows)
private def box27688_13_gram103_run0 : Option (Grid 12) := box27688_13_gram103_run0Rows.map Grid.ofRows
private theorem box27688_13_gram103_run0_eq : (box27688_13_gram102_left.bind (run row27688Orientation.signs 20 0x7532325132702150538752b6b265b5a375a3b2735273705150313270b3a7a387538775a385737031)) = box27688_13_gram103_run0 := by decide +kernel

private theorem box27688_13_gram103_run : box27688_13_gram102_left.bind (run row27688Orientation.signs 20 0x7532325132702150538752b6b265b5a375a3b2735273705150313270b3a7a387538775a385737031) = box27688_13_gram103_run0 :=
  box27688_13_gram103_run0_eq

def box27688_13_gram103 : Tree 12 := .close 20 0x7532325132702150538752b6b265b5a375a3b2735273705150313270b3a7a387538775a385737031
private theorem box27688_13_gram103_checked : box27688_13_gram103.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram103_run (by decide +kernel)

private def box27688_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram102_right.bind (run row27688Orientation.signs 10 0x52b6b265b5a3b27352733270b3a7a38753877385))).map Grid.toRows)
private def box27688_13_gram104_run0 : Option (Grid 12) := box27688_13_gram104_run0Rows.map Grid.ofRows
private theorem box27688_13_gram104_run0_eq : (box27688_13_gram102_right.bind (run row27688Orientation.signs 10 0x52b6b265b5a3b27352733270b3a7a38753877385)) = box27688_13_gram104_run0 := by decide +kernel

private theorem box27688_13_gram104_run : box27688_13_gram102_right.bind (run row27688Orientation.signs 10 0x52b6b265b5a3b27352733270b3a7a38753877385) = box27688_13_gram104_run0 :=
  box27688_13_gram104_run0_eq

def box27688_13_gram104 : Tree 12 := .close 10 0x52b6b265b5a3b27352733270b3a7a38753877385
private theorem box27688_13_gram104_checked : box27688_13_gram104.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram104_run (by decide +kernel)

def box27688_13_gram102 : Tree 12 := .split 24 0x70515031538752b6b5a375a38573a3875387b3a5738575a38573a3875387738575a38573a3875387738575a3b3a7a387 3 7 (76619414413206) box27688_13_gram103 box27688_13_gram104
private theorem box27688_13_gram102_checked : box27688_13_gram102.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram101_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram102_run box27688_13_gram102_left_eq box27688_13_gram102_right_eq box27688_13_gram103_checked box27688_13_gram104_checked

private def box27688_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram101_right.bind (run row27688Orientation.signs 18 0x1095917497a395a3a953a97195715371a3875387a1877385917497a37583857391735371))).map Grid.toRows)
private def box27688_13_gram105_run0 : Option (Grid 12) := box27688_13_gram105_run0Rows.map Grid.ofRows
private theorem box27688_13_gram105_run0_eq : (box27688_13_gram101_right.bind (run row27688Orientation.signs 18 0x1095917497a395a3a953a97195715371a3875387a1877385917497a37583857391735371)) = box27688_13_gram105_run0 := by decide +kernel

private theorem box27688_13_gram105_run : box27688_13_gram101_right.bind (run row27688Orientation.signs 18 0x1095917497a395a3a953a97195715371a3875387a1877385917497a37583857391735371) = box27688_13_gram105_run0 :=
  box27688_13_gram105_run0_eq

def box27688_13_gram105 : Tree 12 := .close 18 0x1095917497a395a3a953a97195715371a3875387a1877385917497a37583857391735371
private theorem box27688_13_gram105_checked : box27688_13_gram105.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram105_run (by decide +kernel)

def box27688_13_gram101 : Tree 12 := .split 19 0x73855083857380737031a387538773857583b57385735387738597a3758375a3b3a7b397a387 1 7 (-49564264991084) box27688_13_gram102 box27688_13_gram105
private theorem box27688_13_gram101_checked : box27688_13_gram101.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram101_run box27688_13_gram101_left_eq box27688_13_gram101_right_eq box27688_13_gram102_checked box27688_13_gram105_checked

def box27688_13_gram75 : Tree 12 := .split 1 0x7541 3 7 (65394931767721) box27688_13_gram76 box27688_13_gram101
theorem box27688_13_gram75_checked : box27688_13_gram75.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram75_run box27688_13_gram75_left_eq box27688_13_gram75_right_eq box27688_13_gram76_checked box27688_13_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
