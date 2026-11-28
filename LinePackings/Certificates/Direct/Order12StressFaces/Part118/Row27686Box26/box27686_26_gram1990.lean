module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1989_left.bind (run row27686Orientation.signs 6 0x61a5a62161a5a27354a1a371))).map Grid.toRows)
private def box27686_26_gram1990_run0 : Option (Grid 12) := box27686_26_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1990_run0_eq : (box27686_26_gram1989_left.bind (run row27686Orientation.signs 6 0x61a5a62161a5a27354a1a371)) = box27686_26_gram1990_run0 := by decide +kernel

private theorem box27686_26_gram1990_run : box27686_26_gram1989_left.bind (run row27686Orientation.signs 6 0x61a5a62161a5a27354a1a371) = box27686_26_gram1990_run0 :=
  box27686_26_gram1990_run0_eq

private def box27686_26_gram1990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1990_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1990_left : Option (Grid 12) := box27686_26_gram1990_leftRows.map Grid.ofRows
private theorem box27686_26_gram1990_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1990_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1990_left := by decide +kernel

private def box27686_26_gram1990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1990_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1990_right : Option (Grid 12) := box27686_26_gram1990_rightRows.map Grid.ofRows
private theorem box27686_26_gram1990_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1990_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1990_right := by decide +kernel

private def box27686_26_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1990_left.bind (run row27686Orientation.signs 11 0x87a1817387a1537143a7617587a375a1a471a3717621))).map Grid.toRows)
private def box27686_26_gram1991_run0 : Option (Grid 12) := box27686_26_gram1991_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1991_run0_eq : (box27686_26_gram1990_left.bind (run row27686Orientation.signs 11 0x87a1817387a1537143a7617587a375a1a471a3717621)) = box27686_26_gram1991_run0 := by decide +kernel

private theorem box27686_26_gram1991_run : box27686_26_gram1990_left.bind (run row27686Orientation.signs 11 0x87a1817387a1537143a7617587a375a1a471a3717621) = box27686_26_gram1991_run0 :=
  box27686_26_gram1991_run0_eq

private def box27686_26_gram1991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1991_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1991_left : Option (Grid 12) := box27686_26_gram1991_leftRows.map Grid.ofRows
private theorem box27686_26_gram1991_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1991_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1991_left := by decide +kernel

private def box27686_26_gram1991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1991_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1991_right : Option (Grid 12) := box27686_26_gram1991_rightRows.map Grid.ofRows
private theorem box27686_26_gram1991_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1991_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1991_right := by decide +kernel

private def box27686_26_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1991_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621984086b996b884a798b661a582735273817387a196719731a62186217621984091402130321084a761a582a3a273827381732173807391434031a6212130321043a787a3a2732173a371537143717031))).map Grid.toRows)
private def box27686_26_gram1992_run0 : Option (Grid 12) := box27686_26_gram1992_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1992_run0_eq : (box27686_26_gram1991_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621984086b996b884a798b661a582735273817387a196719731a62186217621984091402130321084a761a582a3a273827381732173807391434031a6212130321043a787a3a2732173a371537143717031)) = box27686_26_gram1992_run0 := by decide +kernel

private def box27686_26_gram1992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1992_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6635296718621984086b996b884a798b661a582735273))).map Grid.toRows)
private def box27686_26_gram1992_run32 : Option (Grid 12) := box27686_26_gram1992_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1992_run32_eq : (box27686_26_gram1992_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6635296718621984086b996b884a798b661a582735273)) = box27686_26_gram1992_run32 := by decide +kernel

private theorem box27686_26_gram1992_run : box27686_26_gram1991_left.bind (run row27686Orientation.signs 47 0x63b996b8b39898b6635296718621984086b996b884a798b661a582735273817387a196719731a62186217621984091402130321084a761a582a3a273827381732173807391434031a6212130321043a787a3a2732173a371537143717031) = box27686_26_gram1992_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b6635296718621984086b996b884a798b661a582735273817387a196719731a62186217621984091402130321084a761a582a3a273827381732173807391434031a6212130321043a787a3a2732173a371537143717031 box27686_26_gram1992_run0_eq (box27686_26_gram1992_run32_eq)

def box27686_26_gram1992 : Tree 12 := .close 47 0x63b996b8b39898b6635296718621984086b996b884a798b661a582735273817387a196719731a62186217621984091402130321084a761a582a3a273827381732173807391434031a6212130321043a787a3a2732173a371537143717031
private theorem box27686_26_gram1992_checked : box27686_26_gram1992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1991_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1992_run (by decide +kernel)

private def box27686_26_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1991_right.bind (run row27686Orientation.signs 32 0x216552a3a2735273a38261828261321086b996b898b661a5a27382738173217387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031))).map Grid.toRows)
private def box27686_26_gram1993_run0 : Option (Grid 12) := box27686_26_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1993_run0_eq : (box27686_26_gram1991_right.bind (run row27686Orientation.signs 32 0x216552a3a2735273a38261828261321086b996b898b661a5a27382738173217387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031)) = box27686_26_gram1993_run0 := by decide +kernel

private def box27686_26_gram1993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1993_run0.bind (run row27686Orientation.signs 15 0x216552a3a2735273a38261828261321086b996b898b661a5a27382738173))).map Grid.toRows)
private def box27686_26_gram1993_run32 : Option (Grid 12) := box27686_26_gram1993_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1993_run32_eq : (box27686_26_gram1993_run0.bind (run row27686Orientation.signs 15 0x216552a3a2735273a38261828261321086b996b898b661a5a27382738173)) = box27686_26_gram1993_run32 := by decide +kernel

private theorem box27686_26_gram1993_run : box27686_26_gram1991_right.bind (run row27686Orientation.signs 47 0x216552a3a2735273a38261828261321086b996b898b661a5a27382738173217387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031) = box27686_26_gram1993_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x216552a3a2735273a38261828261321086b996b898b661a5a27382738173217387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031 box27686_26_gram1993_run0_eq (box27686_26_gram1993_run32_eq)

def box27686_26_gram1993 : Tree 12 := .close 47 0x216552a3a2735273a38261828261321086b996b898b661a5a27382738173217387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031
private theorem box27686_26_gram1993_checked : box27686_26_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1991_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1993_run (by decide +kernel)

def box27686_26_gram1991 : Tree 12 := .split 11 0x87a1817387a1537143a7617587a375a1a471a3717621 3 7 (37794724737578) box27686_26_gram1992 box27686_26_gram1993
private theorem box27686_26_gram1991_checked : box27686_26_gram1991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1990_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1991_run box27686_26_gram1991_left_eq box27686_26_gram1991_right_eq box27686_26_gram1992_checked box27686_26_gram1993_checked

private def box27686_26_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1990_right.bind (run row27686Orientation.signs 3 0x917443719731))).map Grid.toRows)
private def box27686_26_gram1994_run0 : Option (Grid 12) := box27686_26_gram1994_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1994_run0_eq : (box27686_26_gram1990_right.bind (run row27686Orientation.signs 3 0x917443719731)) = box27686_26_gram1994_run0 := by decide +kernel

private theorem box27686_26_gram1994_run : box27686_26_gram1990_right.bind (run row27686Orientation.signs 3 0x917443719731) = box27686_26_gram1994_run0 :=
  box27686_26_gram1994_run0_eq

private def box27686_26_gram1994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1994_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1994_left : Option (Grid 12) := box27686_26_gram1994_leftRows.map Grid.ofRows
private theorem box27686_26_gram1994_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1994_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1994_left := by decide +kernel

private def box27686_26_gram1994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1994_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1994_right : Option (Grid 12) := box27686_26_gram1994_rightRows.map Grid.ofRows
private theorem box27686_26_gram1994_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1994_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1994_right := by decide +kernel

private def box27686_26_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1994_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273a6212130321061a5a6212130321061a5a27382732173a0737032a6212130321061a521303210a974a2738173217387a153719731a62191402130321075a3a273217397539543537140312130321043a7957487a375a32173a37153719731))).map Grid.toRows)
private def box27686_26_gram1995_run0 : Option (Grid 12) := box27686_26_gram1995_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1995_run0_eq : (box27686_26_gram1994_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273a6212130321061a5a6212130321061a5a27382732173a0737032a6212130321061a521303210a974a2738173217387a153719731a62191402130321075a3a273217397539543537140312130321043a7957487a375a32173a37153719731)) = box27686_26_gram1995_run0 := by decide +kernel

private def box27686_26_gram1995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1995_run0.bind (run row27686Orientation.signs 21 0x61a5a62161a5a62161a5a273a6212130321061a5a6212130321061a5a27382732173a0737032a6212130))).map Grid.toRows)
private def box27686_26_gram1995_run32 : Option (Grid 12) := box27686_26_gram1995_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1995_run32_eq : (box27686_26_gram1995_run0.bind (run row27686Orientation.signs 21 0x61a5a62161a5a62161a5a273a6212130321061a5a6212130321061a5a27382732173a0737032a6212130)) = box27686_26_gram1995_run32 := by decide +kernel

private theorem box27686_26_gram1995_run : box27686_26_gram1994_left.bind (run row27686Orientation.signs 53 0x61a5a62161a5a62161a5a273a6212130321061a5a6212130321061a5a27382732173a0737032a6212130321061a521303210a974a2738173217387a153719731a62191402130321075a3a273217397539543537140312130321043a7957487a375a32173a37153719731) = box27686_26_gram1995_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x61a5a62161a5a62161a5a273a6212130321061a5a6212130321061a5a27382732173a0737032a6212130321061a521303210a974a2738173217387a153719731a62191402130321075a3a273217397539543537140312130321043a7957487a375a32173a37153719731 box27686_26_gram1995_run0_eq (box27686_26_gram1995_run32_eq)

private def box27686_26_gram1995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1995_run32 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram1995_left : Option (Grid 12) := box27686_26_gram1995_leftRows.map Grid.ofRows
private theorem box27686_26_gram1995_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1995_run32 0 0 1 10 (123887935485335) false = box27686_26_gram1995_left := by decide +kernel

private def box27686_26_gram1995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1995_run32 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram1995_right : Option (Grid 12) := box27686_26_gram1995_rightRows.map Grid.ofRows
private theorem box27686_26_gram1995_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1995_run32 0 0 1 10 (123887935485335) true = box27686_26_gram1995_right := by decide +kernel

private def box27686_26_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1995_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b698a263718621964064a561a5a97492a382a3928354a182a1a4716471a371a62176216021))).map Grid.toRows)
private def box27686_26_gram1996_run0 : Option (Grid 12) := box27686_26_gram1996_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1996_run0_eq : (box27686_26_gram1995_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b698a263718621964064a561a5a97492a382a3928354a182a1a4716471a371a62176216021)) = box27686_26_gram1996_run0 := by decide +kernel

private theorem box27686_26_gram1996_run : box27686_26_gram1995_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b698a263718621964064a561a5a97492a382a3928354a182a1a4716471a371a62176216021) = box27686_26_gram1996_run0 :=
  box27686_26_gram1996_run0_eq

def box27686_26_gram1996 : Tree 12 := .close 22 0x63b996b8b39898b698a263718621964064a561a5a97492a382a3928354a182a1a4716471a371a62176216021
private theorem box27686_26_gram1996_checked : box27686_26_gram1996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1995_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1996_run (by decide +kernel)

private def box27686_26_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1995_right.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6527398a25371862192a0964061a56475a97492a382a390a39283a2738173a07397539543607287a175a164a154a182a1a4716471a371a6217621a0216021))).map Grid.toRows)
private def box27686_26_gram1997_run0 : Option (Grid 12) := box27686_26_gram1997_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1997_run0_eq : (box27686_26_gram1995_right.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6527398a25371862192a0964061a56475a97492a382a390a39283a2738173a07397539543607287a175a164a154a182a1a4716471a371a6217621a0216021)) = box27686_26_gram1997_run0 := by decide +kernel

private def box27686_26_gram1997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1997_run0.bind (run row27686Orientation.signs 4 0x536263b996b8b398))).map Grid.toRows)
private def box27686_26_gram1997_run32 : Option (Grid 12) := box27686_26_gram1997_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1997_run32_eq : (box27686_26_gram1997_run0.bind (run row27686Orientation.signs 4 0x536263b996b8b398)) = box27686_26_gram1997_run32 := by decide +kernel

private theorem box27686_26_gram1997_run : box27686_26_gram1995_right.bind (run row27686Orientation.signs 36 0x536263b996b8b39898b6527398a25371862192a0964061a56475a97492a382a390a39283a2738173a07397539543607287a175a164a154a182a1a4716471a371a6217621a0216021) = box27686_26_gram1997_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x536263b996b8b39898b6527398a25371862192a0964061a56475a97492a382a390a39283a2738173a07397539543607287a175a164a154a182a1a4716471a371a6217621a0216021 box27686_26_gram1997_run0_eq (box27686_26_gram1997_run32_eq)

def box27686_26_gram1997 : Tree 12 := .close 36 0x536263b996b8b39898b6527398a25371862192a0964061a56475a97492a382a390a39283a2738173a07397539543607287a175a164a154a182a1a4716471a371a6217621a0216021
private theorem box27686_26_gram1997_checked : box27686_26_gram1997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1995_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1997_run (by decide +kernel)

def box27686_26_gram1995 : Tree 12 := .split 53 0x61a5a62161a5a62161a5a273a6212130321061a5a6212130321061a5a27382732173a0737032a6212130321061a521303210a974a2738173217387a153719731a62191402130321075a3a273217397539543537140312130321043a7957487a375a32173a37153719731 1 10 (123887935485335) box27686_26_gram1996 box27686_26_gram1997
private theorem box27686_26_gram1995_checked : box27686_26_gram1995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1994_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1995_run box27686_26_gram1995_left_eq box27686_26_gram1995_right_eq box27686_26_gram1996_checked box27686_26_gram1997_checked

private def box27686_26_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1994_right.bind (run row27686Orientation.signs 32 0x7621602161a56471a62176212130321061a5a273a6212130321061a5a27381732173703287a1213032108173217387a121303210957482738173217397314031a6212130321043a787a321739143a37143717031))).map Grid.toRows)
private def box27686_26_gram1998_run0 : Option (Grid 12) := box27686_26_gram1998_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1998_run0_eq : (box27686_26_gram1994_right.bind (run row27686Orientation.signs 32 0x7621602161a56471a62176212130321061a5a273a6212130321061a5a27381732173703287a1213032108173217387a121303210957482738173217397314031a6212130321043a787a321739143a37143717031)) = box27686_26_gram1998_run0 := by decide +kernel

private def box27686_26_gram1998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1998_run0.bind (run row27686Orientation.signs 10 0x7621602161a56471a62176212130321061a5a273))).map Grid.toRows)
private def box27686_26_gram1998_run32 : Option (Grid 12) := box27686_26_gram1998_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1998_run32_eq : (box27686_26_gram1998_run0.bind (run row27686Orientation.signs 10 0x7621602161a56471a62176212130321061a5a273)) = box27686_26_gram1998_run32 := by decide +kernel

private theorem box27686_26_gram1998_run : box27686_26_gram1994_right.bind (run row27686Orientation.signs 42 0x7621602161a56471a62176212130321061a5a273a6212130321061a5a27381732173703287a1213032108173217387a121303210957482738173217397314031a6212130321043a787a321739143a37143717031) = box27686_26_gram1998_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x7621602161a56471a62176212130321061a5a273a6212130321061a5a27381732173703287a1213032108173217387a121303210957482738173217397314031a6212130321043a787a321739143a37143717031 box27686_26_gram1998_run0_eq (box27686_26_gram1998_run32_eq)

private def box27686_26_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1998_run32 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram1998_left : Option (Grid 12) := box27686_26_gram1998_leftRows.map Grid.ofRows
private theorem box27686_26_gram1998_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1998_run32 0 0 1 10 (123887935485335) false = box27686_26_gram1998_left := by decide +kernel

private def box27686_26_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1998_run32 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram1998_right : Option (Grid 12) := box27686_26_gram1998_rightRows.map Grid.ofRows
private theorem box27686_26_gram1998_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1998_run32 0 0 1 10 (123887935485335) true = box27686_26_gram1998_right := by decide +kernel

private def box27686_26_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1998_left.bind (run row27686Orientation.signs 30 0x7632768186b963b996b8b39898b661a5817387a16371a621862176219840964084a764a561a587a382a380a3a273a073807354a182a1a471a371a621))).map Grid.toRows)
private def box27686_26_gram1999_run0 : Option (Grid 12) := box27686_26_gram1999_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1999_run0_eq : (box27686_26_gram1998_left.bind (run row27686Orientation.signs 30 0x7632768186b963b996b8b39898b661a5817387a16371a621862176219840964084a764a561a587a382a380a3a273a073807354a182a1a471a371a621)) = box27686_26_gram1999_run0 := by decide +kernel

private theorem box27686_26_gram1999_run : box27686_26_gram1998_left.bind (run row27686Orientation.signs 30 0x7632768186b963b996b8b39898b661a5817387a16371a621862176219840964084a764a561a587a382a380a3a273a073807354a182a1a471a371a621) = box27686_26_gram1999_run0 :=
  box27686_26_gram1999_run0_eq

def box27686_26_gram1999 : Tree 12 := .close 30 0x7632768186b963b996b8b39898b661a5817387a16371a621862176219840964084a764a561a587a382a380a3a273a073807354a182a1a471a371a621
private theorem box27686_26_gram1999_checked : box27686_26_gram1999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1998_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1999_run (by decide +kernel)

private def box27686_26_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1998_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6917661a5b1756175b16596a375a3b193b783a6738173a6537653a38287327632637182619731862176219840914086b963b996b8b39898b6b58661a5a97485738173807397539543914387a184a153714031a62186219840964084a743a761a564756175957487a382a3a273817380739753954387a175a164a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_26_gram2000_run0 : Option (Grid 12) := box27686_26_gram2000_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2000_run0_eq : (box27686_26_gram1998_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6917661a5b1756175b16596a375a3b193b783a6738173a6537653a38287327632637182619731862176219840914086b963b996b8b39898b6b58661a5a97485738173807397539543914387a184a153714031a62186219840964084a743a761a564756175957487a382a3a273817380739753954387a175a164a154a182a1a471a371a621)) = box27686_26_gram2000_run0 := by decide +kernel

private def box27686_26_gram2000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2000_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6917661a5b1756175b16596a375a3b193b783a6738173a6537653a38287327632637182619731862176219840914086b963b996b8b39898b6b58661a5a974857381738073))).map Grid.toRows)
private def box27686_26_gram2000_run32 : Option (Grid 12) := box27686_26_gram2000_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2000_run32_eq : (box27686_26_gram2000_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6917661a5b1756175b16596a375a3b193b783a6738173a6537653a38287327632637182619731862176219840914086b963b996b8b39898b6b58661a5a974857381738073)) = box27686_26_gram2000_run32 := by decide +kernel

private def box27686_26_gram2000_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2000_run32.bind (run row27686Orientation.signs 5 0x61b8b19898b6917661a5))).map Grid.toRows)
private def box27686_26_gram2000_run64 : Option (Grid 12) := box27686_26_gram2000_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2000_run64_eq : (box27686_26_gram2000_run32.bind (run row27686Orientation.signs 5 0x61b8b19898b6917661a5)) = box27686_26_gram2000_run64 := by decide +kernel

private theorem box27686_26_gram2000_run : box27686_26_gram1998_right.bind (run row27686Orientation.signs 69 0x61b8b19898b6917661a5b1756175b16596a375a3b193b783a6738173a6537653a38287327632637182619731862176219840914086b963b996b8b39898b6b58661a5a97485738173807397539543914387a184a153714031a62186219840964084a743a761a564756175957487a382a3a273817380739753954387a175a164a154a182a1a471a371a621) = box27686_26_gram2000_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x61b8b19898b6917661a5b1756175b16596a375a3b193b783a6738173a6537653a38287327632637182619731862176219840914086b963b996b8b39898b6b58661a5a97485738173807397539543914387a184a153714031a62186219840964084a743a761a564756175957487a382a3a273817380739753954387a175a164a154a182a1a471a371a621 box27686_26_gram2000_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x61b8b19898b6917661a5b1756175b16596a375a3b193b783a6738173a6537653a38287327632637182619731862176219840914086b963b996b8b39898b6b58661a5a974857381738073 box27686_26_gram2000_run32_eq (box27686_26_gram2000_run64_eq))

def box27686_26_gram2000 : Tree 12 := .close 69 0x61b8b19898b6917661a5b1756175b16596a375a3b193b783a6738173a6537653a38287327632637182619731862176219840914086b963b996b8b39898b6b58661a5a97485738173807397539543914387a184a153714031a62186219840964084a743a761a564756175957487a382a3a273817380739753954387a175a164a154a182a1a471a371a621
private theorem box27686_26_gram2000_checked : box27686_26_gram2000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1998_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2000_run (by decide +kernel)

def box27686_26_gram1998 : Tree 12 := .split 42 0x7621602161a56471a62176212130321061a5a273a6212130321061a5a27381732173703287a1213032108173217387a121303210957482738173217397314031a6212130321043a787a321739143a37143717031 1 10 (123887935485335) box27686_26_gram1999 box27686_26_gram2000
private theorem box27686_26_gram1998_checked : box27686_26_gram1998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1994_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1998_run box27686_26_gram1998_left_eq box27686_26_gram1998_right_eq box27686_26_gram1999_checked box27686_26_gram2000_checked

def box27686_26_gram1994 : Tree 12 := .split 3 0x917443719731 3 7 (37794724737578) box27686_26_gram1995 box27686_26_gram1998
private theorem box27686_26_gram1994_checked : box27686_26_gram1994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1990_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1994_run box27686_26_gram1994_left_eq box27686_26_gram1994_right_eq box27686_26_gram1995_checked box27686_26_gram1998_checked

def box27686_26_gram1990 : Tree 12 := .split 6 0x61a5a62161a5a27354a1a371 1 7 (-38946335238856) box27686_26_gram1991 box27686_26_gram1994
theorem box27686_26_gram1990_checked : box27686_26_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1989_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1990_run box27686_26_gram1990_left_eq box27686_26_gram1990_right_eq box27686_26_gram1991_checked box27686_26_gram1994_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
