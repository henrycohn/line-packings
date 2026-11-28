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
private theorem box27686_26_gram34_run : box27686_26_gram33_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram33_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram33_left

private def box27686_26_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram33_left 0 0 1 7 (-163502023937162) false).map Grid.toRows)
private def box27686_26_gram34_left : Option (Grid 12) := box27686_26_gram34_leftRows.map Grid.ofRows
private theorem box27686_26_gram34_left_eq : splitChild? row27686Orientation.signs box27686_26_gram33_left 0 0 1 7 (-163502023937162) false = box27686_26_gram34_left := by decide +kernel

private def box27686_26_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram33_left 0 0 1 7 (-163502023937162) true).map Grid.toRows)
private def box27686_26_gram34_right : Option (Grid 12) := box27686_26_gram34_rightRows.map Grid.ofRows
private theorem box27686_26_gram34_right_eq : splitChild? row27686Orientation.signs box27686_26_gram33_left 0 0 1 7 (-163502023937162) true = box27686_26_gram34_right := by decide +kernel

private def box27686_26_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram34_left.bind (run row27686Orientation.signs 4 0x2170974071307031))).map Grid.toRows)
private def box27686_26_gram35_run0 : Option (Grid 12) := box27686_26_gram35_run0Rows.map Grid.ofRows
private theorem box27686_26_gram35_run0_eq : (box27686_26_gram34_left.bind (run row27686Orientation.signs 4 0x2170974071307031)) = box27686_26_gram35_run0 := by decide +kernel

private theorem box27686_26_gram35_run : box27686_26_gram34_left.bind (run row27686Orientation.signs 4 0x2170974071307031) = box27686_26_gram35_run0 :=
  box27686_26_gram35_run0_eq

private def box27686_26_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram35_run0 0 0 1 10 (72955536047272) false).map Grid.toRows)
private def box27686_26_gram35_left : Option (Grid 12) := box27686_26_gram35_leftRows.map Grid.ofRows
private theorem box27686_26_gram35_left_eq : splitChild? row27686Orientation.signs box27686_26_gram35_run0 0 0 1 10 (72955536047272) false = box27686_26_gram35_left := by decide +kernel

private def box27686_26_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram35_run0 0 0 1 10 (72955536047272) true).map Grid.toRows)
private def box27686_26_gram35_right : Option (Grid 12) := box27686_26_gram35_rightRows.map Grid.ofRows
private theorem box27686_26_gram35_right_eq : splitChild? row27686Orientation.signs box27686_26_gram35_run0 0 0 1 10 (72955536047272) true = box27686_26_gram35_right := by decide +kernel

private def box27686_26_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram35_left.bind (run row27686Orientation.signs 3 0xa75275a1a271))).map Grid.toRows)
private def box27686_26_gram36_run0 : Option (Grid 12) := box27686_26_gram36_run0Rows.map Grid.ofRows
private theorem box27686_26_gram36_run0_eq : (box27686_26_gram35_left.bind (run row27686Orientation.signs 3 0xa75275a1a271)) = box27686_26_gram36_run0 := by decide +kernel

private theorem box27686_26_gram36_run : box27686_26_gram35_left.bind (run row27686Orientation.signs 3 0xa75275a1a271) = box27686_26_gram36_run0 :=
  box27686_26_gram36_run0_eq

def box27686_26_gram36 : Tree 12 := .close 3 0xa75275a1a271
private theorem box27686_26_gram36_checked : box27686_26_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram36_run (by decide +kernel)

private def box27686_26_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram35_right.bind (run row27686Orientation.signs 23 0x702121a7a251713021a791744351a2517021713021a7a251702121a75471a25175219230321021a7a97475a1a251))).map Grid.toRows)
private def box27686_26_gram37_run0 : Option (Grid 12) := box27686_26_gram37_run0Rows.map Grid.ofRows
private theorem box27686_26_gram37_run0_eq : (box27686_26_gram35_right.bind (run row27686Orientation.signs 23 0x702121a7a251713021a791744351a2517021713021a7a251702121a75471a25175219230321021a7a97475a1a251)) = box27686_26_gram37_run0 := by decide +kernel

private theorem box27686_26_gram37_run : box27686_26_gram35_right.bind (run row27686Orientation.signs 23 0x702121a7a251713021a791744351a2517021713021a7a251702121a75471a25175219230321021a7a97475a1a251) = box27686_26_gram37_run0 :=
  box27686_26_gram37_run0_eq

private def box27686_26_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram37_run0 0 0 3 7 (-50231221774121) false).map Grid.toRows)
private def box27686_26_gram37_left : Option (Grid 12) := box27686_26_gram37_leftRows.map Grid.ofRows
private theorem box27686_26_gram37_left_eq : splitChild? row27686Orientation.signs box27686_26_gram37_run0 0 0 3 7 (-50231221774121) false = box27686_26_gram37_left := by decide +kernel

private def box27686_26_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram37_run0 0 0 3 7 (-50231221774121) true).map Grid.toRows)
private def box27686_26_gram37_right : Option (Grid 12) := box27686_26_gram37_rightRows.map Grid.ofRows
private theorem box27686_26_gram37_right_eq : splitChild? row27686Orientation.signs box27686_26_gram37_run0 0 0 3 7 (-50231221774121) true = box27686_26_gram37_right := by decide +kernel

private def box27686_26_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram37_left.bind (run row27686Orientation.signs 17 0x73a88793a3417341983197409140713091739073a471734170314031437097407130))).map Grid.toRows)
private def box27686_26_gram38_run0 : Option (Grid 12) := box27686_26_gram38_run0Rows.map Grid.ofRows
private theorem box27686_26_gram38_run0_eq : (box27686_26_gram37_left.bind (run row27686Orientation.signs 17 0x73a88793a3417341983197409140713091739073a471734170314031437097407130)) = box27686_26_gram38_run0 := by decide +kernel

private theorem box27686_26_gram38_run : box27686_26_gram37_left.bind (run row27686Orientation.signs 17 0x73a88793a3417341983197409140713091739073a471734170314031437097407130) = box27686_26_gram38_run0 :=
  box27686_26_gram38_run0_eq

def box27686_26_gram38 : Tree 12 := .close 17 0x73a88793a3417341983197409140713091739073a471734170314031437097407130
private theorem box27686_26_gram38_checked : box27686_26_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram38_run (by decide +kernel)

private def box27686_26_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram37_right.bind (run row27686Orientation.signs 31 0x982182a7879392739821a97091402130321082a7927391739073a4714371a271a0419740713090737031403171302130a47143713271a071703171303210))).map Grid.toRows)
private def box27686_26_gram39_run0 : Option (Grid 12) := box27686_26_gram39_run0Rows.map Grid.ofRows
private theorem box27686_26_gram39_run0_eq : (box27686_26_gram37_right.bind (run row27686Orientation.signs 31 0x982182a7879392739821a97091402130321082a7927391739073a4714371a271a0419740713090737031403171302130a47143713271a071703171303210)) = box27686_26_gram39_run0 := by decide +kernel

private theorem box27686_26_gram39_run : box27686_26_gram37_right.bind (run row27686Orientation.signs 31 0x982182a7879392739821a97091402130321082a7927391739073a4714371a271a0419740713090737031403171302130a47143713271a071703171303210) = box27686_26_gram39_run0 :=
  box27686_26_gram39_run0_eq

private def box27686_26_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram39_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram39_left : Option (Grid 12) := box27686_26_gram39_leftRows.map Grid.ofRows
private theorem box27686_26_gram39_left_eq : splitChild? row27686Orientation.signs box27686_26_gram39_run0 0 0 1 10 (95592158019744) false = box27686_26_gram39_left := by decide +kernel

private def box27686_26_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram39_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram39_right : Option (Grid 12) := box27686_26_gram39_rightRows.map Grid.ofRows
private theorem box27686_26_gram39_right_eq : splitChild? row27686Orientation.signs box27686_26_gram39_run0 0 0 1 10 (95592158019744) true = box27686_26_gram39_right := by decide +kernel

private def box27686_26_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram39_left.bind (run row27686Orientation.signs 5 0xa19791a4a983a471a341))).map Grid.toRows)
private def box27686_26_gram40_run0 : Option (Grid 12) := box27686_26_gram40_run0Rows.map Grid.ofRows
private theorem box27686_26_gram40_run0_eq : (box27686_26_gram39_left.bind (run row27686Orientation.signs 5 0xa19791a4a983a471a341)) = box27686_26_gram40_run0 := by decide +kernel

private theorem box27686_26_gram40_run : box27686_26_gram39_left.bind (run row27686Orientation.signs 5 0xa19791a4a983a471a341) = box27686_26_gram40_run0 :=
  box27686_26_gram40_run0_eq

def box27686_26_gram40 : Tree 12 := .close 5 0xa19791a4a983a471a341
private theorem box27686_26_gram40_checked : box27686_26_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram39_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram40_run (by decide +kernel)

private def box27686_26_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram39_right.bind (run row27686Orientation.signs 8 0xa983a341a490a970a097a983a341a041))).map Grid.toRows)
private def box27686_26_gram41_run0 : Option (Grid 12) := box27686_26_gram41_run0Rows.map Grid.ofRows
private theorem box27686_26_gram41_run0_eq : (box27686_26_gram39_right.bind (run row27686Orientation.signs 8 0xa983a341a490a970a097a983a341a041)) = box27686_26_gram41_run0 := by decide +kernel

private theorem box27686_26_gram41_run : box27686_26_gram39_right.bind (run row27686Orientation.signs 8 0xa983a341a490a970a097a983a341a041) = box27686_26_gram41_run0 :=
  box27686_26_gram41_run0_eq

def box27686_26_gram41 : Tree 12 := .close 8 0xa983a341a490a970a097a983a341a041
private theorem box27686_26_gram41_checked : box27686_26_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram39_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram41_run (by decide +kernel)

def box27686_26_gram39 : Tree 12 := .split 31 0x982182a7879392739821a97091402130321082a7927391739073a4714371a271a0419740713090737031403171302130a47143713271a071703171303210 1 10 (95592158019744) box27686_26_gram40 box27686_26_gram41
private theorem box27686_26_gram39_checked : box27686_26_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram39_run box27686_26_gram39_left_eq box27686_26_gram39_right_eq box27686_26_gram40_checked box27686_26_gram41_checked

def box27686_26_gram37 : Tree 12 := .split 23 0x702121a7a251713021a791744351a2517021713021a7a251702121a75471a25175219230321021a7a97475a1a251 3 7 (-50231221774121) box27686_26_gram38 box27686_26_gram39
private theorem box27686_26_gram37_checked : box27686_26_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram37_run box27686_26_gram37_left_eq box27686_26_gram37_right_eq box27686_26_gram38_checked box27686_26_gram39_checked

def box27686_26_gram35 : Tree 12 := .split 4 0x2170974071307031 1 10 (72955536047272) box27686_26_gram36 box27686_26_gram37
private theorem box27686_26_gram35_checked : box27686_26_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram35_run box27686_26_gram35_left_eq box27686_26_gram35_right_eq box27686_26_gram36_checked box27686_26_gram37_checked

private theorem box27686_26_gram42_run : box27686_26_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram34_right

private def box27686_26_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram34_right 0 0 1 10 (72955536047272) false).map Grid.toRows)
private def box27686_26_gram42_left : Option (Grid 12) := box27686_26_gram42_leftRows.map Grid.ofRows
private theorem box27686_26_gram42_left_eq : splitChild? row27686Orientation.signs box27686_26_gram34_right 0 0 1 10 (72955536047272) false = box27686_26_gram42_left := by decide +kernel

private def box27686_26_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram34_right 0 0 1 10 (72955536047272) true).map Grid.toRows)
private def box27686_26_gram42_right : Option (Grid 12) := box27686_26_gram42_rightRows.map Grid.ofRows
private theorem box27686_26_gram42_right_eq : splitChild? row27686Orientation.signs box27686_26_gram34_right 0 0 1 10 (72955536047272) true = box27686_26_gram42_right := by decide +kernel

private theorem box27686_26_gram43_run : box27686_26_gram42_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram42_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram42_left

private def box27686_26_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram42_left 0 0 3 7 (-50643487233730) false).map Grid.toRows)
private def box27686_26_gram43_left : Option (Grid 12) := box27686_26_gram43_leftRows.map Grid.ofRows
private theorem box27686_26_gram43_left_eq : splitChild? row27686Orientation.signs box27686_26_gram42_left 0 0 3 7 (-50643487233730) false = box27686_26_gram43_left := by decide +kernel

private def box27686_26_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram42_left 0 0 3 7 (-50643487233730) true).map Grid.toRows)
private def box27686_26_gram43_right : Option (Grid 12) := box27686_26_gram43_rightRows.map Grid.ofRows
private theorem box27686_26_gram43_right_eq : splitChild? row27686Orientation.signs box27686_26_gram42_left 0 0 3 7 (-50643487233730) true = box27686_26_gram43_right := by decide +kernel

private theorem box27686_26_gram44_run : box27686_26_gram43_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram43_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram43_left

private def box27686_26_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram43_left 0 0 1 7 (-140865401964690) false).map Grid.toRows)
private def box27686_26_gram44_left : Option (Grid 12) := box27686_26_gram44_leftRows.map Grid.ofRows
private theorem box27686_26_gram44_left_eq : splitChild? row27686Orientation.signs box27686_26_gram43_left 0 0 1 7 (-140865401964690) false = box27686_26_gram44_left := by decide +kernel

private def box27686_26_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram43_left 0 0 1 7 (-140865401964690) true).map Grid.toRows)
private def box27686_26_gram44_right : Option (Grid 12) := box27686_26_gram44_rightRows.map Grid.ofRows
private theorem box27686_26_gram44_right_eq : splitChild? row27686Orientation.signs box27686_26_gram43_left 0 0 1 7 (-140865401964690) true = box27686_26_gram44_right := by decide +kernel

private def box27686_26_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram44_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471))).map Grid.toRows)
private def box27686_26_gram45_run0 : Option (Grid 12) := box27686_26_gram45_run0Rows.map Grid.ofRows
private theorem box27686_26_gram45_run0_eq : (box27686_26_gram44_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471)) = box27686_26_gram45_run0 := by decide +kernel

private theorem box27686_26_gram45_run : box27686_26_gram44_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471) = box27686_26_gram45_run0 :=
  box27686_26_gram45_run0_eq

def box27686_26_gram45 : Tree 12 := .close 4 0x4173437143a7a471
private theorem box27686_26_gram45_checked : box27686_26_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram45_run (by decide +kernel)

private def box27686_26_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram44_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371))).map Grid.toRows)
private def box27686_26_gram46_run0 : Option (Grid 12) := box27686_26_gram46_run0Rows.map Grid.ofRows
private theorem box27686_26_gram46_run0_eq : (box27686_26_gram44_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371)) = box27686_26_gram46_run0 := by decide +kernel

private theorem box27686_26_gram46_run : box27686_26_gram44_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371) = box27686_26_gram46_run0 :=
  box27686_26_gram46_run0_eq

def box27686_26_gram46 : Tree 12 := .close 5 0x7143437143a7a471a371
private theorem box27686_26_gram46_checked : box27686_26_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram46_run (by decide +kernel)

def box27686_26_gram44 : Tree 12 := .split 0 0x0 1 7 (-140865401964690) box27686_26_gram45 box27686_26_gram46
private theorem box27686_26_gram44_checked : box27686_26_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram44_run box27686_26_gram44_left_eq box27686_26_gram44_right_eq box27686_26_gram45_checked box27686_26_gram46_checked

private theorem box27686_26_gram47_run : box27686_26_gram43_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram43_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram43_right

private def box27686_26_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram43_right 0 0 1 7 (-140865401964690) false).map Grid.toRows)
private def box27686_26_gram47_left : Option (Grid 12) := box27686_26_gram47_leftRows.map Grid.ofRows
private theorem box27686_26_gram47_left_eq : splitChild? row27686Orientation.signs box27686_26_gram43_right 0 0 1 7 (-140865401964690) false = box27686_26_gram47_left := by decide +kernel

private def box27686_26_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram43_right 0 0 1 7 (-140865401964690) true).map Grid.toRows)
private def box27686_26_gram47_right : Option (Grid 12) := box27686_26_gram47_rightRows.map Grid.ofRows
private theorem box27686_26_gram47_right_eq : splitChild? row27686Orientation.signs box27686_26_gram43_right 0 0 1 7 (-140865401964690) true = box27686_26_gram47_right := by decide +kernel

private def box27686_26_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram47_left.bind (run row27686Orientation.signs 23 0x73a8879398319740914073a887939173907398319740403191734371a34143919740917390739740a47197417031))).map Grid.toRows)
private def box27686_26_gram48_run0 : Option (Grid 12) := box27686_26_gram48_run0Rows.map Grid.ofRows
private theorem box27686_26_gram48_run0_eq : (box27686_26_gram47_left.bind (run row27686Orientation.signs 23 0x73a8879398319740914073a887939173907398319740403191734371a34143919740917390739740a47197417031)) = box27686_26_gram48_run0 := by decide +kernel

private theorem box27686_26_gram48_run : box27686_26_gram47_left.bind (run row27686Orientation.signs 23 0x73a8879398319740914073a887939173907398319740403191734371a34143919740917390739740a47197417031) = box27686_26_gram48_run0 :=
  box27686_26_gram48_run0_eq

def box27686_26_gram48 : Tree 12 := .close 23 0x73a8879398319740914073a887939173907398319740403191734371a34143919740917390739740a47197417031
private theorem box27686_26_gram48_checked : box27686_26_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram47_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram48_run (by decide +kernel)

private def box27686_26_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram47_right.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_26_gram49_run0 : Option (Grid 12) := box27686_26_gram49_run0Rows.map Grid.ofRows
private theorem box27686_26_gram49_run0_eq : (box27686_26_gram47_right.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_26_gram49_run0 := by decide +kernel

private theorem box27686_26_gram49_run : box27686_26_gram47_right.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_26_gram49_run0 :=
  box27686_26_gram49_run0_eq

private def box27686_26_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram49_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram49_left : Option (Grid 12) := box27686_26_gram49_leftRows.map Grid.ofRows
private theorem box27686_26_gram49_left_eq : splitChild? row27686Orientation.signs box27686_26_gram49_run0 0 0 1 10 (50318914074800) false = box27686_26_gram49_left := by decide +kernel

private def box27686_26_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram49_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram49_right : Option (Grid 12) := box27686_26_gram49_rightRows.map Grid.ofRows
private theorem box27686_26_gram49_right_eq : splitChild? row27686Orientation.signs box27686_26_gram49_run0 0 0 1 10 (50318914074800) true = box27686_26_gram49_right := by decide +kernel

private def box27686_26_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram49_left.bind (run row27686Orientation.signs 18 0x987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941))).map Grid.toRows)
private def box27686_26_gram50_run0 : Option (Grid 12) := box27686_26_gram50_run0Rows.map Grid.ofRows
private theorem box27686_26_gram50_run0_eq : (box27686_26_gram49_left.bind (run row27686Orientation.signs 18 0x987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941)) = box27686_26_gram50_run0 := by decide +kernel

private theorem box27686_26_gram50_run : box27686_26_gram49_left.bind (run row27686Orientation.signs 18 0x987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941) = box27686_26_gram50_run0 :=
  box27686_26_gram50_run0_eq

def box27686_26_gram50 : Tree 12 := .close 18 0x987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941
private theorem box27686_26_gram50_checked : box27686_26_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram50_run (by decide +kernel)

private def box27686_26_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram49_right.bind (run row27686Orientation.signs 25 0x9074978398a187a1981087a380a3a983a08380919741a341a04198314031a940a07391434371a041437575a154a1a471a941))).map Grid.toRows)
private def box27686_26_gram51_run0 : Option (Grid 12) := box27686_26_gram51_run0Rows.map Grid.ofRows
private theorem box27686_26_gram51_run0_eq : (box27686_26_gram49_right.bind (run row27686Orientation.signs 25 0x9074978398a187a1981087a380a3a983a08380919741a341a04198314031a940a07391434371a041437575a154a1a471a941)) = box27686_26_gram51_run0 := by decide +kernel

private theorem box27686_26_gram51_run : box27686_26_gram49_right.bind (run row27686Orientation.signs 25 0x9074978398a187a1981087a380a3a983a08380919741a341a04198314031a940a07391434371a041437575a154a1a471a941) = box27686_26_gram51_run0 :=
  box27686_26_gram51_run0_eq

def box27686_26_gram51 : Tree 12 := .close 25 0x9074978398a187a1981087a380a3a983a08380919741a341a04198314031a940a07391434371a041437575a154a1a471a941
private theorem box27686_26_gram51_checked : box27686_26_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram49_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram51_run (by decide +kernel)

def box27686_26_gram49 : Tree 12 := .split 2 0xa4717031 1 10 (50318914074800) box27686_26_gram50 box27686_26_gram51
private theorem box27686_26_gram49_checked : box27686_26_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram47_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram49_run box27686_26_gram49_left_eq box27686_26_gram49_right_eq box27686_26_gram50_checked box27686_26_gram51_checked

def box27686_26_gram47 : Tree 12 := .split 0 0x0 1 7 (-140865401964690) box27686_26_gram48 box27686_26_gram49
private theorem box27686_26_gram47_checked : box27686_26_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram43_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram47_run box27686_26_gram47_left_eq box27686_26_gram47_right_eq box27686_26_gram48_checked box27686_26_gram49_checked

def box27686_26_gram43 : Tree 12 := .split 0 0x0 3 7 (-50643487233730) box27686_26_gram44 box27686_26_gram47
private theorem box27686_26_gram43_checked : box27686_26_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram42_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram43_run box27686_26_gram43_left_eq box27686_26_gram43_right_eq box27686_26_gram44_checked box27686_26_gram47_checked

private theorem box27686_26_gram52_run : box27686_26_gram42_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram42_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram42_right

private def box27686_26_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram42_right 0 0 3 7 (-50643487233730) false).map Grid.toRows)
private def box27686_26_gram52_left : Option (Grid 12) := box27686_26_gram52_leftRows.map Grid.ofRows
private theorem box27686_26_gram52_left_eq : splitChild? row27686Orientation.signs box27686_26_gram42_right 0 0 3 7 (-50643487233730) false = box27686_26_gram52_left := by decide +kernel

private def box27686_26_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram42_right 0 0 3 7 (-50643487233730) true).map Grid.toRows)
private def box27686_26_gram52_right : Option (Grid 12) := box27686_26_gram52_rightRows.map Grid.ofRows
private theorem box27686_26_gram52_right_eq : splitChild? row27686Orientation.signs box27686_26_gram42_right 0 0 3 7 (-50643487233730) true = box27686_26_gram52_right := by decide +kernel

private theorem box27686_26_gram53_run : box27686_26_gram52_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram52_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram52_left

private def box27686_26_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram52_left 0 0 1 7 (-140865401964690) false).map Grid.toRows)
private def box27686_26_gram53_left : Option (Grid 12) := box27686_26_gram53_leftRows.map Grid.ofRows
private theorem box27686_26_gram53_left_eq : splitChild? row27686Orientation.signs box27686_26_gram52_left 0 0 1 7 (-140865401964690) false = box27686_26_gram53_left := by decide +kernel

private def box27686_26_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram52_left 0 0 1 7 (-140865401964690) true).map Grid.toRows)
private def box27686_26_gram53_right : Option (Grid 12) := box27686_26_gram53_rightRows.map Grid.ofRows
private theorem box27686_26_gram53_right_eq : splitChild? row27686Orientation.signs box27686_26_gram52_left 0 0 1 7 (-140865401964690) true = box27686_26_gram53_right := by decide +kernel

private def box27686_26_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram53_left.bind (run row27686Orientation.signs 5 0x41734371435154a1a471))).map Grid.toRows)
private def box27686_26_gram54_run0 : Option (Grid 12) := box27686_26_gram54_run0Rows.map Grid.ofRows
private theorem box27686_26_gram54_run0_eq : (box27686_26_gram53_left.bind (run row27686Orientation.signs 5 0x41734371435154a1a471)) = box27686_26_gram54_run0 := by decide +kernel

private theorem box27686_26_gram54_run : box27686_26_gram53_left.bind (run row27686Orientation.signs 5 0x41734371435154a1a471) = box27686_26_gram54_run0 :=
  box27686_26_gram54_run0_eq

def box27686_26_gram54 : Tree 12 := .close 5 0x41734371435154a1a471
private theorem box27686_26_gram54_checked : box27686_26_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram53_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram54_run (by decide +kernel)

private def box27686_26_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram53_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471))).map Grid.toRows)
private def box27686_26_gram55_run0 : Option (Grid 12) := box27686_26_gram55_run0Rows.map Grid.ofRows
private theorem box27686_26_gram55_run0_eq : (box27686_26_gram53_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471)) = box27686_26_gram55_run0 := by decide +kernel

private theorem box27686_26_gram55_run : box27686_26_gram53_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471) = box27686_26_gram55_run0 :=
  box27686_26_gram55_run0_eq

def box27686_26_gram55 : Tree 12 := .close 6 0x71434371437575a154a1a471
private theorem box27686_26_gram55_checked : box27686_26_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram53_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram55_run (by decide +kernel)

def box27686_26_gram53 : Tree 12 := .split 0 0x0 1 7 (-140865401964690) box27686_26_gram54 box27686_26_gram55
private theorem box27686_26_gram53_checked : box27686_26_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram52_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram53_run box27686_26_gram53_left_eq box27686_26_gram53_right_eq box27686_26_gram54_checked box27686_26_gram55_checked

private theorem box27686_26_gram56_run : box27686_26_gram52_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram52_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram52_right

private def box27686_26_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram52_right 0 0 1 7 (-140865401964690) false).map Grid.toRows)
private def box27686_26_gram56_left : Option (Grid 12) := box27686_26_gram56_leftRows.map Grid.ofRows
private theorem box27686_26_gram56_left_eq : splitChild? row27686Orientation.signs box27686_26_gram52_right 0 0 1 7 (-140865401964690) false = box27686_26_gram56_left := by decide +kernel

private def box27686_26_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram52_right 0 0 1 7 (-140865401964690) true).map Grid.toRows)
private def box27686_26_gram56_right : Option (Grid 12) := box27686_26_gram56_rightRows.map Grid.ofRows
private theorem box27686_26_gram56_right_eq : splitChild? row27686Orientation.signs box27686_26_gram52_right 0 0 1 7 (-140865401964690) true = box27686_26_gram56_right := by decide +kernel

private def box27686_26_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram56_left.bind (run row27686Orientation.signs 17 0x87938091983191739073974091404031907343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_26_gram57_run0 : Option (Grid 12) := box27686_26_gram57_run0Rows.map Grid.ofRows
private theorem box27686_26_gram57_run0_eq : (box27686_26_gram56_left.bind (run row27686Orientation.signs 17 0x87938091983191739073974091404031907343714351a941974054a1a47197417031)) = box27686_26_gram57_run0 := by decide +kernel

private theorem box27686_26_gram57_run : box27686_26_gram56_left.bind (run row27686Orientation.signs 17 0x87938091983191739073974091404031907343714351a941974054a1a47197417031) = box27686_26_gram57_run0 :=
  box27686_26_gram57_run0_eq

private def box27686_26_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram57_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram57_left : Option (Grid 12) := box27686_26_gram57_leftRows.map Grid.ofRows
private theorem box27686_26_gram57_left_eq : splitChild? row27686Orientation.signs box27686_26_gram57_run0 0 0 1 10 (95592158019744) false = box27686_26_gram57_left := by decide +kernel

private def box27686_26_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram57_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram57_right : Option (Grid 12) := box27686_26_gram57_rightRows.map Grid.ofRows
private theorem box27686_26_gram57_right_eq : splitChild? row27686Orientation.signs box27686_26_gram57_run0 0 0 1 10 (95592158019744) true = box27686_26_gram57_right := by decide +kernel

private def box27686_26_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram57_left.bind (run row27686Orientation.signs 4 0x73a8879373a8a341))).map Grid.toRows)
private def box27686_26_gram58_run0 : Option (Grid 12) := box27686_26_gram58_run0Rows.map Grid.ofRows
private theorem box27686_26_gram58_run0_eq : (box27686_26_gram57_left.bind (run row27686Orientation.signs 4 0x73a8879373a8a341)) = box27686_26_gram58_run0 := by decide +kernel

private theorem box27686_26_gram58_run : box27686_26_gram57_left.bind (run row27686Orientation.signs 4 0x73a8879373a8a341) = box27686_26_gram58_run0 :=
  box27686_26_gram58_run0_eq

def box27686_26_gram58 : Tree 12 := .close 4 0x73a8879373a8a341
private theorem box27686_26_gram58_checked : box27686_26_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram58_run (by decide +kernel)

private def box27686_26_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram57_right.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490987087a380a3a983a341a490a983a083a341a490987087a380a3a983a083a341a4909870a94087a380a3a983a083a341a041a471))).map Grid.toRows)
private def box27686_26_gram59_run0 : Option (Grid 12) := box27686_26_gram59_run0Rows.map Grid.ofRows
private theorem box27686_26_gram59_run0_eq : (box27686_26_gram57_right.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490987087a380a3a983a341a490a983a083a341a490987087a380a3a983a083a341a4909870a94087a380a3a983a083a341a041a471)) = box27686_26_gram59_run0 := by decide +kernel

private theorem box27686_26_gram59_run : box27686_26_gram57_right.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490987087a380a3a983a341a490a983a083a341a490987087a380a3a983a083a341a4909870a94087a380a3a983a083a341a041a471) = box27686_26_gram59_run0 :=
  box27686_26_gram59_run0_eq

def box27686_26_gram59 : Tree 12 := .close 32 0xa09790a4a094a983a341a490987087a380a3a983a341a490a983a083a341a490987087a380a3a983a083a341a4909870a94087a380a3a983a083a341a041a471
private theorem box27686_26_gram59_checked : box27686_26_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram57_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram59_run (by decide +kernel)

def box27686_26_gram57 : Tree 12 := .split 17 0x87938091983191739073974091404031907343714351a941974054a1a47197417031 1 10 (95592158019744) box27686_26_gram58 box27686_26_gram59
private theorem box27686_26_gram57_checked : box27686_26_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram57_run box27686_26_gram57_left_eq box27686_26_gram57_right_eq box27686_26_gram58_checked box27686_26_gram59_checked

private def box27686_26_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram56_right.bind (run row27686Orientation.signs 16 0x87939831917397407031914097417341403191434371a941437575a154a1a471))).map Grid.toRows)
private def box27686_26_gram60_run0 : Option (Grid 12) := box27686_26_gram60_run0Rows.map Grid.ofRows
private theorem box27686_26_gram60_run0_eq : (box27686_26_gram56_right.bind (run row27686Orientation.signs 16 0x87939831917397407031914097417341403191434371a941437575a154a1a471)) = box27686_26_gram60_run0 := by decide +kernel

private theorem box27686_26_gram60_run : box27686_26_gram56_right.bind (run row27686Orientation.signs 16 0x87939831917397407031914097417341403191434371a941437575a154a1a471) = box27686_26_gram60_run0 :=
  box27686_26_gram60_run0_eq

private def box27686_26_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram60_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram60_left : Option (Grid 12) := box27686_26_gram60_leftRows.map Grid.ofRows
private theorem box27686_26_gram60_left_eq : splitChild? row27686Orientation.signs box27686_26_gram60_run0 0 0 1 10 (95592158019744) false = box27686_26_gram60_left := by decide +kernel

private def box27686_26_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram60_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram60_right : Option (Grid 12) := box27686_26_gram60_rightRows.map Grid.ofRows
private theorem box27686_26_gram60_right_eq : splitChild? row27686Orientation.signs box27686_26_gram60_run0 0 0 1 10 (95592158019744) true = box27686_26_gram60_right := by decide +kernel

private def box27686_26_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram60_left.bind (run row27686Orientation.signs 11 0x90749783987397a187a1703173a887a3a983a341a471))).map Grid.toRows)
private def box27686_26_gram61_run0 : Option (Grid 12) := box27686_26_gram61_run0Rows.map Grid.ofRows
private theorem box27686_26_gram61_run0_eq : (box27686_26_gram60_left.bind (run row27686Orientation.signs 11 0x90749783987397a187a1703173a887a3a983a341a471)) = box27686_26_gram61_run0 := by decide +kernel

private theorem box27686_26_gram61_run : box27686_26_gram60_left.bind (run row27686Orientation.signs 11 0x90749783987397a187a1703173a887a3a983a341a471) = box27686_26_gram61_run0 :=
  box27686_26_gram61_run0_eq

def box27686_26_gram61 : Tree 12 := .close 11 0x90749783987397a187a1703173a887a3a983a341a471
private theorem box27686_26_gram61_checked : box27686_26_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram60_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram61_run (by decide +kernel)

private def box27686_26_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram60_right.bind (run row27686Orientation.signs 2 0xa073a041))).map Grid.toRows)
private def box27686_26_gram62_run0 : Option (Grid 12) := box27686_26_gram62_run0Rows.map Grid.ofRows
private theorem box27686_26_gram62_run0_eq : (box27686_26_gram60_right.bind (run row27686Orientation.signs 2 0xa073a041)) = box27686_26_gram62_run0 := by decide +kernel

private theorem box27686_26_gram62_run : box27686_26_gram60_right.bind (run row27686Orientation.signs 2 0xa073a041) = box27686_26_gram62_run0 :=
  box27686_26_gram62_run0_eq

private def box27686_26_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram62_run0 0 0 1 7 (-129547090978454) false).map Grid.toRows)
private def box27686_26_gram62_left : Option (Grid 12) := box27686_26_gram62_leftRows.map Grid.ofRows
private theorem box27686_26_gram62_left_eq : splitChild? row27686Orientation.signs box27686_26_gram62_run0 0 0 1 7 (-129547090978454) false = box27686_26_gram62_left := by decide +kernel

private def box27686_26_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram62_run0 0 0 1 7 (-129547090978454) true).map Grid.toRows)
private def box27686_26_gram62_right : Option (Grid 12) := box27686_26_gram62_rightRows.map Grid.ofRows
private theorem box27686_26_gram62_right_eq : splitChild? row27686Orientation.signs box27686_26_gram62_run0 0 0 1 7 (-129547090978454) true = box27686_26_gram62_right := by decide +kernel

private def box27686_26_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram62_left.bind (run row27686Orientation.signs 18 0xa08484939873807387a1a041703197a0a4909870a09487a380a3a983a471a37173417031))).map Grid.toRows)
private def box27686_26_gram63_run0 : Option (Grid 12) := box27686_26_gram63_run0Rows.map Grid.ofRows
private theorem box27686_26_gram63_run0_eq : (box27686_26_gram62_left.bind (run row27686Orientation.signs 18 0xa08484939873807387a1a041703197a0a4909870a09487a380a3a983a471a37173417031)) = box27686_26_gram63_run0 := by decide +kernel

private theorem box27686_26_gram63_run : box27686_26_gram62_left.bind (run row27686Orientation.signs 18 0xa08484939873807387a1a041703197a0a4909870a09487a380a3a983a471a37173417031) = box27686_26_gram63_run0 :=
  box27686_26_gram63_run0_eq

def box27686_26_gram63 : Tree 12 := .close 18 0xa08484939873807387a1a041703197a0a4909870a09487a380a3a983a471a37173417031
private theorem box27686_26_gram63_checked : box27686_26_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram63_run (by decide +kernel)

private def box27686_26_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram62_right.bind (run row27686Orientation.signs 16 0xa094a0848493a98398738073981087a380a391438091a471a371437173417031))).map Grid.toRows)
private def box27686_26_gram64_run0 : Option (Grid 12) := box27686_26_gram64_run0Rows.map Grid.ofRows
private theorem box27686_26_gram64_run0_eq : (box27686_26_gram62_right.bind (run row27686Orientation.signs 16 0xa094a0848493a98398738073981087a380a391438091a471a371437173417031)) = box27686_26_gram64_run0 := by decide +kernel

private theorem box27686_26_gram64_run : box27686_26_gram62_right.bind (run row27686Orientation.signs 16 0xa094a0848493a98398738073981087a380a391438091a471a371437173417031) = box27686_26_gram64_run0 :=
  box27686_26_gram64_run0_eq

def box27686_26_gram64 : Tree 12 := .close 16 0xa094a0848493a98398738073981087a380a391438091a471a371437173417031
private theorem box27686_26_gram64_checked : box27686_26_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram62_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram64_run (by decide +kernel)

def box27686_26_gram62 : Tree 12 := .split 2 0xa073a041 1 7 (-129547090978454) box27686_26_gram63 box27686_26_gram64
private theorem box27686_26_gram62_checked : box27686_26_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram62_run box27686_26_gram62_left_eq box27686_26_gram62_right_eq box27686_26_gram63_checked box27686_26_gram64_checked

def box27686_26_gram60 : Tree 12 := .split 16 0x87939831917397407031914097417341403191434371a941437575a154a1a471 1 10 (95592158019744) box27686_26_gram61 box27686_26_gram62
private theorem box27686_26_gram60_checked : box27686_26_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram60_run box27686_26_gram60_left_eq box27686_26_gram60_right_eq box27686_26_gram61_checked box27686_26_gram62_checked

def box27686_26_gram56 : Tree 12 := .split 0 0x0 1 7 (-140865401964690) box27686_26_gram57 box27686_26_gram60
private theorem box27686_26_gram56_checked : box27686_26_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram52_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram56_run box27686_26_gram56_left_eq box27686_26_gram56_right_eq box27686_26_gram57_checked box27686_26_gram60_checked

def box27686_26_gram52 : Tree 12 := .split 0 0x0 3 7 (-50643487233730) box27686_26_gram53 box27686_26_gram56
private theorem box27686_26_gram52_checked : box27686_26_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram42_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram52_run box27686_26_gram52_left_eq box27686_26_gram52_right_eq box27686_26_gram53_checked box27686_26_gram56_checked

def box27686_26_gram42 : Tree 12 := .split 0 0x0 1 10 (72955536047272) box27686_26_gram43 box27686_26_gram52
private theorem box27686_26_gram42_checked : box27686_26_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram42_run box27686_26_gram42_left_eq box27686_26_gram42_right_eq box27686_26_gram43_checked box27686_26_gram52_checked

def box27686_26_gram34 : Tree 12 := .split 0 0x0 1 7 (-163502023937162) box27686_26_gram35 box27686_26_gram42
theorem box27686_26_gram34_checked : box27686_26_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram33_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram34_run box27686_26_gram34_left_eq box27686_26_gram34_right_eq box27686_26_gram35_checked box27686_26_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
