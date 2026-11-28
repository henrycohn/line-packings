module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27014 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27014_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27014Pattern row27014Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27014_1_start : Option (Grid 12) := box27014_1_startRows.map Grid.ofRows
private theorem box27014_1_start_eq : (some (angleStart row27014Pattern row27014Cuts (204157319045446, 204526754952379))) = box27014_1_start := by decide +kernel

private def box27014_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_start.bind (run row27014Orientation.signs 7 0x92b7b28763526152502132802150))).map Grid.toRows)
private def box27014_1_gram0_run0 : Option (Grid 12) := box27014_1_gram0_run0Rows.map Grid.ofRows
private theorem box27014_1_gram0_run0_eq : (box27014_1_start.bind (run row27014Orientation.signs 7 0x92b7b28763526152502132802150)) = box27014_1_gram0_run0 := by decide +kernel

private theorem box27014_1_gram0_run : box27014_1_start.bind (run row27014Orientation.signs 7 0x92b7b28763526152502132802150) = box27014_1_gram0_run0 :=
  box27014_1_gram0_run0_eq

private def box27014_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram0_run0 0 0 0 6 (109603744591009) false).map Grid.toRows)
private def box27014_1_gram0_left : Option (Grid 12) := box27014_1_gram0_leftRows.map Grid.ofRows
private theorem box27014_1_gram0_left_eq : splitChild? row27014Orientation.signs box27014_1_gram0_run0 0 0 0 6 (109603744591009) false = box27014_1_gram0_left := by decide +kernel

private def box27014_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram0_run0 0 0 0 6 (109603744591009) true).map Grid.toRows)
private def box27014_1_gram0_right : Option (Grid 12) := box27014_1_gram0_rightRows.map Grid.ofRows
private theorem box27014_1_gram0_right_eq : splitChild? row27014Orientation.signs box27014_1_gram0_run0 0 0 0 6 (109603744591009) true = box27014_1_gram0_right := by decide +kernel

private theorem box27014_1_gram1_run : box27014_1_gram0_left.bind (run row27014Orientation.signs 0 0x0) = box27014_1_gram0_left :=
  run_from_zero row27014Orientation.signs 0 box27014_1_gram0_left

private def box27014_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram0_left 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box27014_1_gram1_left : Option (Grid 12) := box27014_1_gram1_leftRows.map Grid.ofRows
private theorem box27014_1_gram1_left_eq : splitChild? row27014Orientation.signs box27014_1_gram0_left 0 0 4 6 (-109603744591010) false = box27014_1_gram1_left := by decide +kernel

private def box27014_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram0_left 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box27014_1_gram1_right : Option (Grid 12) := box27014_1_gram1_rightRows.map Grid.ofRows
private theorem box27014_1_gram1_right_eq : splitChild? row27014Orientation.signs box27014_1_gram0_left 0 0 4 6 (-109603744591010) true = box27014_1_gram1_right := by decide +kernel

private theorem box27014_1_gram2_run : box27014_1_gram1_left.bind (run row27014Orientation.signs 0 0x0) = box27014_1_gram1_left :=
  run_from_zero row27014Orientation.signs 0 box27014_1_gram1_left

private def box27014_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram1_left 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27014_1_gram2_left : Option (Grid 12) := box27014_1_gram2_leftRows.map Grid.ofRows
private theorem box27014_1_gram2_left_eq : splitChild? row27014Orientation.signs box27014_1_gram1_left 0 0 0 6 (62142239410324) false = box27014_1_gram2_left := by decide +kernel

private def box27014_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram1_left 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27014_1_gram2_right : Option (Grid 12) := box27014_1_gram2_rightRows.map Grid.ofRows
private theorem box27014_1_gram2_right_eq : splitChild? row27014Orientation.signs box27014_1_gram1_left 0 0 0 6 (62142239410324) true = box27014_1_gram2_right := by decide +kernel

private def box27014_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram2_left.bind (run row27014Orientation.signs 4 0x6350652050624260))).map Grid.toRows)
private def box27014_1_gram3_run0 : Option (Grid 12) := box27014_1_gram3_run0Rows.map Grid.ofRows
private theorem box27014_1_gram3_run0_eq : (box27014_1_gram2_left.bind (run row27014Orientation.signs 4 0x6350652050624260)) = box27014_1_gram3_run0 := by decide +kernel

private theorem box27014_1_gram3_run : box27014_1_gram2_left.bind (run row27014Orientation.signs 4 0x6350652050624260) = box27014_1_gram3_run0 :=
  box27014_1_gram3_run0_eq

private def box27014_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram3_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27014_1_gram3_left : Option (Grid 12) := box27014_1_gram3_leftRows.map Grid.ofRows
private theorem box27014_1_gram3_left_eq : splitChild? row27014Orientation.signs box27014_1_gram3_run0 0 0 4 6 (-157065249771695) false = box27014_1_gram3_left := by decide +kernel

private def box27014_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram3_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27014_1_gram3_right : Option (Grid 12) := box27014_1_gram3_rightRows.map Grid.ofRows
private theorem box27014_1_gram3_right_eq : splitChild? row27014Orientation.signs box27014_1_gram3_run0 0 0 4 6 (-157065249771695) true = box27014_1_gram3_right := by decide +kernel

private def box27014_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram3_left.bind (run row27014Orientation.signs 2 0x93646140))).map Grid.toRows)
private def box27014_1_gram4_run0 : Option (Grid 12) := box27014_1_gram4_run0Rows.map Grid.ofRows
private theorem box27014_1_gram4_run0_eq : (box27014_1_gram3_left.bind (run row27014Orientation.signs 2 0x93646140)) = box27014_1_gram4_run0 := by decide +kernel

private theorem box27014_1_gram4_run : box27014_1_gram3_left.bind (run row27014Orientation.signs 2 0x93646140) = box27014_1_gram4_run0 :=
  box27014_1_gram4_run0_eq

private def box27014_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram4_run0 0 0 0 6 (38411486819982) false).map Grid.toRows)
private def box27014_1_gram4_left : Option (Grid 12) := box27014_1_gram4_leftRows.map Grid.ofRows
private theorem box27014_1_gram4_left_eq : splitChild? row27014Orientation.signs box27014_1_gram4_run0 0 0 0 6 (38411486819982) false = box27014_1_gram4_left := by decide +kernel

private def box27014_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram4_run0 0 0 0 6 (38411486819982) true).map Grid.toRows)
private def box27014_1_gram4_right : Option (Grid 12) := box27014_1_gram4_rightRows.map Grid.ofRows
private theorem box27014_1_gram4_right_eq : splitChild? row27014Orientation.signs box27014_1_gram4_run0 0 0 0 6 (38411486819982) true = box27014_1_gram4_right := by decide +kernel

private def box27014_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram4_left.bind (run row27014Orientation.signs 10 0x5042425054204296925350624231326063406310))).map Grid.toRows)
private def box27014_1_gram5_run0 : Option (Grid 12) := box27014_1_gram5_run0Rows.map Grid.ofRows
private theorem box27014_1_gram5_run0_eq : (box27014_1_gram4_left.bind (run row27014Orientation.signs 10 0x5042425054204296925350624231326063406310)) = box27014_1_gram5_run0 := by decide +kernel

private theorem box27014_1_gram5_run : box27014_1_gram4_left.bind (run row27014Orientation.signs 10 0x5042425054204296925350624231326063406310) = box27014_1_gram5_run0 :=
  box27014_1_gram5_run0_eq

def box27014_1_gram5 : Tree 12 := .close 10 0x5042425054204296925350624231326063406310
private theorem box27014_1_gram5_checked : box27014_1_gram5.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram5_run (by decide +kernel)

private def box27014_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram4_right.bind (run row27014Orientation.signs 24 0x906464839083986384639062635280428032324184212140429621606094925390439364906242313260216063406140))).map Grid.toRows)
private def box27014_1_gram6_run0 : Option (Grid 12) := box27014_1_gram6_run0Rows.map Grid.ofRows
private theorem box27014_1_gram6_run0_eq : (box27014_1_gram4_right.bind (run row27014Orientation.signs 24 0x906464839083986384639062635280428032324184212140429621606094925390439364906242313260216063406140)) = box27014_1_gram6_run0 := by decide +kernel

private theorem box27014_1_gram6_run : box27014_1_gram4_right.bind (run row27014Orientation.signs 24 0x906464839083986384639062635280428032324184212140429621606094925390439364906242313260216063406140) = box27014_1_gram6_run0 :=
  box27014_1_gram6_run0_eq

def box27014_1_gram6 : Tree 12 := .close 24 0x906464839083986384639062635280428032324184212140429621606094925390439364906242313260216063406140
private theorem box27014_1_gram6_checked : box27014_1_gram6.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram6_run (by decide +kernel)

def box27014_1_gram4 : Tree 12 := .split 2 0x93646140 0 6 (38411486819982) box27014_1_gram5 box27014_1_gram6
private theorem box27014_1_gram4_checked : box27014_1_gram4.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram4_run box27014_1_gram4_left_eq box27014_1_gram4_right_eq box27014_1_gram5_checked box27014_1_gram6_checked

private def box27014_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram3_right.bind (run row27014Orientation.signs 19 0x5042504142312150524054205410321050424231546021603250215061404296614350415460))).map Grid.toRows)
private def box27014_1_gram7_run0 : Option (Grid 12) := box27014_1_gram7_run0Rows.map Grid.ofRows
private theorem box27014_1_gram7_run0_eq : (box27014_1_gram3_right.bind (run row27014Orientation.signs 19 0x5042504142312150524054205410321050424231546021603250215061404296614350415460)) = box27014_1_gram7_run0 := by decide +kernel

private theorem box27014_1_gram7_run : box27014_1_gram3_right.bind (run row27014Orientation.signs 19 0x5042504142312150524054205410321050424231546021603250215061404296614350415460) = box27014_1_gram7_run0 :=
  box27014_1_gram7_run0_eq

def box27014_1_gram7 : Tree 12 := .close 19 0x5042504142312150524054205410321050424231546021603250215061404296614350415460
private theorem box27014_1_gram7_checked : box27014_1_gram7.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram7_run (by decide +kernel)

def box27014_1_gram3 : Tree 12 := .split 4 0x6350652050624260 4 6 (-157065249771695) box27014_1_gram4 box27014_1_gram7
private theorem box27014_1_gram3_checked : box27014_1_gram3.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram3_run box27014_1_gram3_left_eq box27014_1_gram3_right_eq box27014_1_gram4_checked box27014_1_gram7_checked

private theorem box27014_1_gram8_run : box27014_1_gram2_right.bind (run row27014Orientation.signs 0 0x0) = box27014_1_gram2_right :=
  run_from_zero row27014Orientation.signs 0 box27014_1_gram2_right

private def box27014_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram2_right 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27014_1_gram8_left : Option (Grid 12) := box27014_1_gram8_leftRows.map Grid.ofRows
private theorem box27014_1_gram8_left_eq : splitChild? row27014Orientation.signs box27014_1_gram2_right 0 0 4 6 (-157065249771695) false = box27014_1_gram8_left := by decide +kernel

private def box27014_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram2_right 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27014_1_gram8_right : Option (Grid 12) := box27014_1_gram8_rightRows.map Grid.ofRows
private theorem box27014_1_gram8_right_eq : splitChild? row27014Orientation.signs box27014_1_gram2_right 0 0 4 6 (-157065249771695) true = box27014_1_gram8_right := by decide +kernel

private def box27014_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram8_left.bind (run row27014Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27014_1_gram9_run0 : Option (Grid 12) := box27014_1_gram9_run0Rows.map Grid.ofRows
private theorem box27014_1_gram9_run0_eq : (box27014_1_gram8_left.bind (run row27014Orientation.signs 1 0x6394)) = box27014_1_gram9_run0 := by decide +kernel

private theorem box27014_1_gram9_run : box27014_1_gram8_left.bind (run row27014Orientation.signs 1 0x6394) = box27014_1_gram9_run0 :=
  box27014_1_gram9_run0_eq

private def box27014_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram9_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27014_1_gram9_left : Option (Grid 12) := box27014_1_gram9_leftRows.map Grid.ofRows
private theorem box27014_1_gram9_left_eq : splitChild? row27014Orientation.signs box27014_1_gram9_run0 0 0 0 6 (85872992000666) false = box27014_1_gram9_left := by decide +kernel

private def box27014_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram9_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27014_1_gram9_right : Option (Grid 12) := box27014_1_gram9_rightRows.map Grid.ofRows
private theorem box27014_1_gram9_right_eq : splitChild? row27014Orientation.signs box27014_1_gram9_run0 0 0 0 6 (85872992000666) true = box27014_1_gram9_right := by decide +kernel

private def box27014_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram9_left.bind (run row27014Orientation.signs 4 0x9043936490626340))).map Grid.toRows)
private def box27014_1_gram10_run0 : Option (Grid 12) := box27014_1_gram10_run0Rows.map Grid.ofRows
private theorem box27014_1_gram10_run0_eq : (box27014_1_gram9_left.bind (run row27014Orientation.signs 4 0x9043936490626340)) = box27014_1_gram10_run0 := by decide +kernel

private theorem box27014_1_gram10_run : box27014_1_gram9_left.bind (run row27014Orientation.signs 4 0x9043936490626340) = box27014_1_gram10_run0 :=
  box27014_1_gram10_run0_eq

private def box27014_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram10_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27014_1_gram10_left : Option (Grid 12) := box27014_1_gram10_leftRows.map Grid.ofRows
private theorem box27014_1_gram10_left_eq : splitChild? row27014Orientation.signs box27014_1_gram10_run0 0 0 4 6 (-180796002362037) false = box27014_1_gram10_left := by decide +kernel

private def box27014_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram10_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27014_1_gram10_right : Option (Grid 12) := box27014_1_gram10_rightRows.map Grid.ofRows
private theorem box27014_1_gram10_right_eq : splitChild? row27014Orientation.signs box27014_1_gram10_run0 0 0 4 6 (-180796002362037) true = box27014_1_gram10_right := by decide +kernel

private def box27014_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram10_left.bind (run row27014Orientation.signs 5 0x90319340914093649064))).map Grid.toRows)
private def box27014_1_gram11_run0 : Option (Grid 12) := box27014_1_gram11_run0Rows.map Grid.ofRows
private theorem box27014_1_gram11_run0_eq : (box27014_1_gram10_left.bind (run row27014Orientation.signs 5 0x90319340914093649064)) = box27014_1_gram11_run0 := by decide +kernel

private theorem box27014_1_gram11_run : box27014_1_gram10_left.bind (run row27014Orientation.signs 5 0x90319340914093649064) = box27014_1_gram11_run0 :=
  box27014_1_gram11_run0_eq

def box27014_1_gram11 : Tree 12 := .close 5 0x90319340914093649064
private theorem box27014_1_gram11_checked : box27014_1_gram11.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram11_run (by decide +kernel)

private def box27014_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram10_right.bind (run row27014Orientation.signs 4 0x3094936490646340))).map Grid.toRows)
private def box27014_1_gram12_run0 : Option (Grid 12) := box27014_1_gram12_run0Rows.map Grid.ofRows
private theorem box27014_1_gram12_run0_eq : (box27014_1_gram10_right.bind (run row27014Orientation.signs 4 0x3094936490646340)) = box27014_1_gram12_run0 := by decide +kernel

private theorem box27014_1_gram12_run : box27014_1_gram10_right.bind (run row27014Orientation.signs 4 0x3094936490646340) = box27014_1_gram12_run0 :=
  box27014_1_gram12_run0_eq

def box27014_1_gram12 : Tree 12 := .close 4 0x3094936490646340
private theorem box27014_1_gram12_checked : box27014_1_gram12.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram12_run (by decide +kernel)

def box27014_1_gram10 : Tree 12 := .split 4 0x9043936490626340 4 6 (-180796002362037) box27014_1_gram11 box27014_1_gram12
private theorem box27014_1_gram10_checked : box27014_1_gram10.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram10_run box27014_1_gram10_left_eq box27014_1_gram10_right_eq box27014_1_gram11_checked box27014_1_gram12_checked

private def box27014_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram9_right.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_1_gram13_run0 : Option (Grid 12) := box27014_1_gram13_run0Rows.map Grid.ofRows
private theorem box27014_1_gram13_run0_eq : (box27014_1_gram9_right.bind (run row27014Orientation.signs 1 0x9062)) = box27014_1_gram13_run0 := by decide +kernel

private theorem box27014_1_gram13_run : box27014_1_gram9_right.bind (run row27014Orientation.signs 1 0x9062) = box27014_1_gram13_run0 :=
  box27014_1_gram13_run0_eq

private def box27014_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram13_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27014_1_gram13_left : Option (Grid 12) := box27014_1_gram13_leftRows.map Grid.ofRows
private theorem box27014_1_gram13_left_eq : splitChild? row27014Orientation.signs box27014_1_gram13_run0 0 0 4 6 (-180796002362037) false = box27014_1_gram13_left := by decide +kernel

private def box27014_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram13_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27014_1_gram13_right : Option (Grid 12) := box27014_1_gram13_rightRows.map Grid.ofRows
private theorem box27014_1_gram13_right_eq : splitChild? row27014Orientation.signs box27014_1_gram13_run0 0 0 4 6 (-180796002362037) true = box27014_1_gram13_right := by decide +kernel

private def box27014_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram13_left.bind (run row27014Orientation.signs 10 0x9860984084208496429680969086986490648460))).map Grid.toRows)
private def box27014_1_gram14_run0 : Option (Grid 12) := box27014_1_gram14_run0Rows.map Grid.ofRows
private theorem box27014_1_gram14_run0_eq : (box27014_1_gram13_left.bind (run row27014Orientation.signs 10 0x9860984084208496429680969086986490648460)) = box27014_1_gram14_run0 := by decide +kernel

private theorem box27014_1_gram14_run : box27014_1_gram13_left.bind (run row27014Orientation.signs 10 0x9860984084208496429680969086986490648460) = box27014_1_gram14_run0 :=
  box27014_1_gram14_run0_eq

def box27014_1_gram14 : Tree 12 := .close 10 0x9860984084208496429680969086986490648460
private theorem box27014_1_gram14_checked : box27014_1_gram14.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram14_run (by decide +kernel)

private def box27014_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram13_right.bind (run row27014Orientation.signs 4 0x3094936490646340))).map Grid.toRows)
private def box27014_1_gram15_run0 : Option (Grid 12) := box27014_1_gram15_run0Rows.map Grid.ofRows
private theorem box27014_1_gram15_run0_eq : (box27014_1_gram13_right.bind (run row27014Orientation.signs 4 0x3094936490646340)) = box27014_1_gram15_run0 := by decide +kernel

private theorem box27014_1_gram15_run : box27014_1_gram13_right.bind (run row27014Orientation.signs 4 0x3094936490646340) = box27014_1_gram15_run0 :=
  box27014_1_gram15_run0_eq

def box27014_1_gram15 : Tree 12 := .close 4 0x3094936490646340
private theorem box27014_1_gram15_checked : box27014_1_gram15.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram15_run (by decide +kernel)

def box27014_1_gram13 : Tree 12 := .split 1 0x9062 4 6 (-180796002362037) box27014_1_gram14 box27014_1_gram15
private theorem box27014_1_gram13_checked : box27014_1_gram13.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram13_run box27014_1_gram13_left_eq box27014_1_gram13_right_eq box27014_1_gram14_checked box27014_1_gram15_checked

def box27014_1_gram9 : Tree 12 := .split 1 0x6394 0 6 (85872992000666) box27014_1_gram10 box27014_1_gram13
private theorem box27014_1_gram9_checked : box27014_1_gram9.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram9_run box27014_1_gram9_left_eq box27014_1_gram9_right_eq box27014_1_gram10_checked box27014_1_gram13_checked

private def box27014_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram8_right.bind (run row27014Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27014_1_gram16_run0 : Option (Grid 12) := box27014_1_gram16_run0Rows.map Grid.ofRows
private theorem box27014_1_gram16_run0_eq : (box27014_1_gram8_right.bind (run row27014Orientation.signs 3 0x429661436340)) = box27014_1_gram16_run0 := by decide +kernel

private theorem box27014_1_gram16_run : box27014_1_gram8_right.bind (run row27014Orientation.signs 3 0x429661436340) = box27014_1_gram16_run0 :=
  box27014_1_gram16_run0_eq

private def box27014_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram16_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27014_1_gram16_left : Option (Grid 12) := box27014_1_gram16_leftRows.map Grid.ofRows
private theorem box27014_1_gram16_left_eq : splitChild? row27014Orientation.signs box27014_1_gram16_run0 0 0 0 6 (85872992000666) false = box27014_1_gram16_left := by decide +kernel

private def box27014_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram16_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27014_1_gram16_right : Option (Grid 12) := box27014_1_gram16_rightRows.map Grid.ofRows
private theorem box27014_1_gram16_right_eq : splitChild? row27014Orientation.signs box27014_1_gram16_run0 0 0 0 6 (85872992000666) true = box27014_1_gram16_right := by decide +kernel

private def box27014_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram16_left.bind (run row27014Orientation.signs 6 0x403232414231426021606140))).map Grid.toRows)
private def box27014_1_gram17_run0 : Option (Grid 12) := box27014_1_gram17_run0Rows.map Grid.ofRows
private theorem box27014_1_gram17_run0_eq : (box27014_1_gram16_left.bind (run row27014Orientation.signs 6 0x403232414231426021606140)) = box27014_1_gram17_run0 := by decide +kernel

private theorem box27014_1_gram17_run : box27014_1_gram16_left.bind (run row27014Orientation.signs 6 0x403232414231426021606140) = box27014_1_gram17_run0 :=
  box27014_1_gram17_run0_eq

def box27014_1_gram17 : Tree 12 := .close 6 0x403232414231426021606140
private theorem box27014_1_gram17_checked : box27014_1_gram17.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram17_run (by decide +kernel)

private def box27014_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram16_right.bind (run row27014Orientation.signs 4 0x4231426021606140))).map Grid.toRows)
private def box27014_1_gram18_run0 : Option (Grid 12) := box27014_1_gram18_run0Rows.map Grid.ofRows
private theorem box27014_1_gram18_run0_eq : (box27014_1_gram16_right.bind (run row27014Orientation.signs 4 0x4231426021606140)) = box27014_1_gram18_run0 := by decide +kernel

private theorem box27014_1_gram18_run : box27014_1_gram16_right.bind (run row27014Orientation.signs 4 0x4231426021606140) = box27014_1_gram18_run0 :=
  box27014_1_gram18_run0_eq

def box27014_1_gram18 : Tree 12 := .close 4 0x4231426021606140
private theorem box27014_1_gram18_checked : box27014_1_gram18.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram18_run (by decide +kernel)

def box27014_1_gram16 : Tree 12 := .split 3 0x429661436340 0 6 (85872992000666) box27014_1_gram17 box27014_1_gram18
private theorem box27014_1_gram16_checked : box27014_1_gram16.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram16_run box27014_1_gram16_left_eq box27014_1_gram16_right_eq box27014_1_gram17_checked box27014_1_gram18_checked

def box27014_1_gram8 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box27014_1_gram9 box27014_1_gram16
private theorem box27014_1_gram8_checked : box27014_1_gram8.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram8_run box27014_1_gram8_left_eq box27014_1_gram8_right_eq box27014_1_gram9_checked box27014_1_gram16_checked

def box27014_1_gram2 : Tree 12 := .split 0 0x0 0 6 (62142239410324) box27014_1_gram3 box27014_1_gram8
private theorem box27014_1_gram2_checked : box27014_1_gram2.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram2_run box27014_1_gram2_left_eq box27014_1_gram2_right_eq box27014_1_gram3_checked box27014_1_gram8_checked

private theorem box27014_1_gram19_run : box27014_1_gram1_right.bind (run row27014Orientation.signs 0 0x0) = box27014_1_gram1_right :=
  run_from_zero row27014Orientation.signs 0 box27014_1_gram1_right

private def box27014_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram1_right 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27014_1_gram19_left : Option (Grid 12) := box27014_1_gram19_leftRows.map Grid.ofRows
private theorem box27014_1_gram19_left_eq : splitChild? row27014Orientation.signs box27014_1_gram1_right 0 0 4 6 (-62142239410325) false = box27014_1_gram19_left := by decide +kernel

private def box27014_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram1_right 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27014_1_gram19_right : Option (Grid 12) := box27014_1_gram19_rightRows.map Grid.ofRows
private theorem box27014_1_gram19_right_eq : splitChild? row27014Orientation.signs box27014_1_gram1_right 0 0 4 6 (-62142239410325) true = box27014_1_gram19_right := by decide +kernel

private def box27014_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram19_left.bind (run row27014Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27014_1_gram20_run0 : Option (Grid 12) := box27014_1_gram20_run0Rows.map Grid.ofRows
private theorem box27014_1_gram20_run0_eq : (box27014_1_gram19_left.bind (run row27014Orientation.signs 3 0x429661436340)) = box27014_1_gram20_run0 := by decide +kernel

private theorem box27014_1_gram20_run : box27014_1_gram19_left.bind (run row27014Orientation.signs 3 0x429661436340) = box27014_1_gram20_run0 :=
  box27014_1_gram20_run0_eq

private def box27014_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram20_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27014_1_gram20_left : Option (Grid 12) := box27014_1_gram20_leftRows.map Grid.ofRows
private theorem box27014_1_gram20_left_eq : splitChild? row27014Orientation.signs box27014_1_gram20_run0 0 0 0 6 (62142239410324) false = box27014_1_gram20_left := by decide +kernel

private def box27014_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram20_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27014_1_gram20_right : Option (Grid 12) := box27014_1_gram20_rightRows.map Grid.ofRows
private theorem box27014_1_gram20_right_eq : splitChild? row27014Orientation.signs box27014_1_gram20_run0 0 0 0 6 (62142239410324) true = box27014_1_gram20_right := by decide +kernel

private def box27014_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram20_left.bind (run row27014Orientation.signs 11 0x54205410521050425041423154604260216061406520))).map Grid.toRows)
private def box27014_1_gram21_run0 : Option (Grid 12) := box27014_1_gram21_run0Rows.map Grid.ofRows
private theorem box27014_1_gram21_run0_eq : (box27014_1_gram20_left.bind (run row27014Orientation.signs 11 0x54205410521050425041423154604260216061406520)) = box27014_1_gram21_run0 := by decide +kernel

private theorem box27014_1_gram21_run : box27014_1_gram20_left.bind (run row27014Orientation.signs 11 0x54205410521050425041423154604260216061406520) = box27014_1_gram21_run0 :=
  box27014_1_gram21_run0_eq

def box27014_1_gram21 : Tree 12 := .close 11 0x54205410521050425041423154604260216061406520
private theorem box27014_1_gram21_checked : box27014_1_gram21.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram21_run (by decide +kernel)

private theorem box27014_1_gram22_run : box27014_1_gram20_right.bind (run row27014Orientation.signs 0 0x0) = box27014_1_gram20_right :=
  run_from_zero row27014Orientation.signs 0 box27014_1_gram20_right

private def box27014_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram20_right 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27014_1_gram22_left : Option (Grid 12) := box27014_1_gram22_leftRows.map Grid.ofRows
private theorem box27014_1_gram22_left_eq : splitChild? row27014Orientation.signs box27014_1_gram20_right 0 0 0 6 (85872992000666) false = box27014_1_gram22_left := by decide +kernel

private def box27014_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram20_right 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27014_1_gram22_right : Option (Grid 12) := box27014_1_gram22_rightRows.map Grid.ofRows
private theorem box27014_1_gram22_right_eq : splitChild? row27014Orientation.signs box27014_1_gram20_right 0 0 0 6 (85872992000666) true = box27014_1_gram22_right := by decide +kernel

private def box27014_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram22_left.bind (run row27014Orientation.signs 8 0x40214260214042302130321021606140))).map Grid.toRows)
private def box27014_1_gram23_run0 : Option (Grid 12) := box27014_1_gram23_run0Rows.map Grid.ofRows
private theorem box27014_1_gram23_run0_eq : (box27014_1_gram22_left.bind (run row27014Orientation.signs 8 0x40214260214042302130321021606140)) = box27014_1_gram23_run0 := by decide +kernel

private theorem box27014_1_gram23_run : box27014_1_gram22_left.bind (run row27014Orientation.signs 8 0x40214260214042302130321021606140) = box27014_1_gram23_run0 :=
  box27014_1_gram23_run0_eq

def box27014_1_gram23 : Tree 12 := .close 8 0x40214260214042302130321021606140
private theorem box27014_1_gram23_checked : box27014_1_gram23.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram23_run (by decide +kernel)

private def box27014_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram22_right.bind (run row27014Orientation.signs 5 0x20414231426021606140))).map Grid.toRows)
private def box27014_1_gram24_run0 : Option (Grid 12) := box27014_1_gram24_run0Rows.map Grid.ofRows
private theorem box27014_1_gram24_run0_eq : (box27014_1_gram22_right.bind (run row27014Orientation.signs 5 0x20414231426021606140)) = box27014_1_gram24_run0 := by decide +kernel

private theorem box27014_1_gram24_run : box27014_1_gram22_right.bind (run row27014Orientation.signs 5 0x20414231426021606140) = box27014_1_gram24_run0 :=
  box27014_1_gram24_run0_eq

def box27014_1_gram24 : Tree 12 := .close 5 0x20414231426021606140
private theorem box27014_1_gram24_checked : box27014_1_gram24.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram24_run (by decide +kernel)

def box27014_1_gram22 : Tree 12 := .split 0 0x0 0 6 (85872992000666) box27014_1_gram23 box27014_1_gram24
private theorem box27014_1_gram22_checked : box27014_1_gram22.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram22_run box27014_1_gram22_left_eq box27014_1_gram22_right_eq box27014_1_gram23_checked box27014_1_gram24_checked

def box27014_1_gram20 : Tree 12 := .split 3 0x429661436340 0 6 (62142239410324) box27014_1_gram21 box27014_1_gram22
private theorem box27014_1_gram20_checked : box27014_1_gram20.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram20_run box27014_1_gram20_left_eq box27014_1_gram20_right_eq box27014_1_gram21_checked box27014_1_gram22_checked

private def box27014_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram19_right.bind (run row27014Orientation.signs 27 0x914393419143934191439341914393419041936491439341634093649143605293416540634091439864936484636052546065406340))).map Grid.toRows)
private def box27014_1_gram25_run0 : Option (Grid 12) := box27014_1_gram25_run0Rows.map Grid.ofRows
private theorem box27014_1_gram25_run0_eq : (box27014_1_gram19_right.bind (run row27014Orientation.signs 27 0x914393419143934191439341914393419041936491439341634093649143605293416540634091439864936484636052546065406340)) = box27014_1_gram25_run0 := by decide +kernel

private theorem box27014_1_gram25_run : box27014_1_gram19_right.bind (run row27014Orientation.signs 27 0x914393419143934191439341914393419041936491439341634093649143605293416540634091439864936484636052546065406340) = box27014_1_gram25_run0 :=
  box27014_1_gram25_run0_eq

private def box27014_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram25_run0 0 0 0 6 (68048656458750) false).map Grid.toRows)
private def box27014_1_gram25_left : Option (Grid 12) := box27014_1_gram25_leftRows.map Grid.ofRows
private theorem box27014_1_gram25_left_eq : splitChild? row27014Orientation.signs box27014_1_gram25_run0 0 0 0 6 (68048656458750) false = box27014_1_gram25_left := by decide +kernel

private def box27014_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram25_run0 0 0 0 6 (68048656458750) true).map Grid.toRows)
private def box27014_1_gram25_right : Option (Grid 12) := box27014_1_gram25_rightRows.map Grid.ofRows
private theorem box27014_1_gram25_right_eq : splitChild? row27014Orientation.signs box27014_1_gram25_run0 0 0 0 6 (68048656458750) true = box27014_1_gram25_right := by decide +kernel

private def box27014_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram25_left.bind (run row27014Orientation.signs 17 0x90439062605293415260654091409364906260529281504190315460654063406520))).map Grid.toRows)
private def box27014_1_gram26_run0 : Option (Grid 12) := box27014_1_gram26_run0Rows.map Grid.ofRows
private theorem box27014_1_gram26_run0_eq : (box27014_1_gram25_left.bind (run row27014Orientation.signs 17 0x90439062605293415260654091409364906260529281504190315460654063406520)) = box27014_1_gram26_run0 := by decide +kernel

private theorem box27014_1_gram26_run : box27014_1_gram25_left.bind (run row27014Orientation.signs 17 0x90439062605293415260654091409364906260529281504190315460654063406520) = box27014_1_gram26_run0 :=
  box27014_1_gram26_run0_eq

def box27014_1_gram26 : Tree 12 := .close 17 0x90439062605293415260654091409364906260529281504190315460654063406520
private theorem box27014_1_gram26_checked : box27014_1_gram26.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram26_run (by decide +kernel)

private def box27014_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram25_right.bind (run row27014Orientation.signs 11 0x90439062928193419140931091439062928193419031))).map Grid.toRows)
private def box27014_1_gram27_run0 : Option (Grid 12) := box27014_1_gram27_run0Rows.map Grid.ofRows
private theorem box27014_1_gram27_run0_eq : (box27014_1_gram25_right.bind (run row27014Orientation.signs 11 0x90439062928193419140931091439062928193419031)) = box27014_1_gram27_run0 := by decide +kernel

private theorem box27014_1_gram27_run : box27014_1_gram25_right.bind (run row27014Orientation.signs 11 0x90439062928193419140931091439062928193419031) = box27014_1_gram27_run0 :=
  box27014_1_gram27_run0_eq

def box27014_1_gram27 : Tree 12 := .close 11 0x90439062928193419140931091439062928193419031
private theorem box27014_1_gram27_checked : box27014_1_gram27.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram27_run (by decide +kernel)

def box27014_1_gram25 : Tree 12 := .split 27 0x914393419143934191439341914393419041936491439341634093649143605293416540634091439864936484636052546065406340 0 6 (68048656458750) box27014_1_gram26 box27014_1_gram27
private theorem box27014_1_gram25_checked : box27014_1_gram25.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram25_run box27014_1_gram25_left_eq box27014_1_gram25_right_eq box27014_1_gram26_checked box27014_1_gram27_checked

def box27014_1_gram19 : Tree 12 := .split 0 0x0 4 6 (-62142239410325) box27014_1_gram20 box27014_1_gram25
private theorem box27014_1_gram19_checked : box27014_1_gram19.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram19_run box27014_1_gram19_left_eq box27014_1_gram19_right_eq box27014_1_gram20_checked box27014_1_gram25_checked

def box27014_1_gram1 : Tree 12 := .split 0 0x0 4 6 (-109603744591010) box27014_1_gram2 box27014_1_gram19
private theorem box27014_1_gram1_checked : box27014_1_gram1.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram1_run box27014_1_gram1_left_eq box27014_1_gram1_right_eq box27014_1_gram2_checked box27014_1_gram19_checked

private def box27014_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram0_right.bind (run row27014Orientation.signs 3 0x328080626120))).map Grid.toRows)
private def box27014_1_gram28_run0 : Option (Grid 12) := box27014_1_gram28_run0Rows.map Grid.ofRows
private theorem box27014_1_gram28_run0_eq : (box27014_1_gram0_right.bind (run row27014Orientation.signs 3 0x328080626120)) = box27014_1_gram28_run0 := by decide +kernel

private theorem box27014_1_gram28_run : box27014_1_gram0_right.bind (run row27014Orientation.signs 3 0x328080626120) = box27014_1_gram28_run0 :=
  box27014_1_gram28_run0_eq

private def box27014_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram28_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box27014_1_gram28_left : Option (Grid 12) := box27014_1_gram28_leftRows.map Grid.ofRows
private theorem box27014_1_gram28_left_eq : splitChild? row27014Orientation.signs box27014_1_gram28_run0 0 0 4 6 (-109603744591010) false = box27014_1_gram28_left := by decide +kernel

private def box27014_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram28_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box27014_1_gram28_right : Option (Grid 12) := box27014_1_gram28_rightRows.map Grid.ofRows
private theorem box27014_1_gram28_right_eq : splitChild? row27014Orientation.signs box27014_1_gram28_run0 0 0 4 6 (-109603744591010) true = box27014_1_gram28_right := by decide +kernel

private theorem box27014_1_gram29_run : box27014_1_gram28_left.bind (run row27014Orientation.signs 0 0x0) = box27014_1_gram28_left :=
  run_from_zero row27014Orientation.signs 0 box27014_1_gram28_left

private def box27014_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram28_left 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27014_1_gram29_left : Option (Grid 12) := box27014_1_gram29_leftRows.map Grid.ofRows
private theorem box27014_1_gram29_left_eq : splitChild? row27014Orientation.signs box27014_1_gram28_left 0 0 0 6 (157065249771694) false = box27014_1_gram29_left := by decide +kernel

private def box27014_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram28_left 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27014_1_gram29_right : Option (Grid 12) := box27014_1_gram29_rightRows.map Grid.ofRows
private theorem box27014_1_gram29_right_eq : splitChild? row27014Orientation.signs box27014_1_gram28_left 0 0 0 6 (157065249771694) true = box27014_1_gram29_right := by decide +kernel

private theorem box27014_1_gram30_run : box27014_1_gram29_left.bind (run row27014Orientation.signs 0 0x0) = box27014_1_gram29_left :=
  run_from_zero row27014Orientation.signs 0 box27014_1_gram29_left

private def box27014_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram29_left 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27014_1_gram30_left : Option (Grid 12) := box27014_1_gram30_leftRows.map Grid.ofRows
private theorem box27014_1_gram30_left_eq : splitChild? row27014Orientation.signs box27014_1_gram29_left 0 0 4 6 (-157065249771695) false = box27014_1_gram30_left := by decide +kernel

private def box27014_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram29_left 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27014_1_gram30_right : Option (Grid 12) := box27014_1_gram30_rightRows.map Grid.ofRows
private theorem box27014_1_gram30_right_eq : splitChild? row27014Orientation.signs box27014_1_gram29_left 0 0 4 6 (-157065249771695) true = box27014_1_gram30_right := by decide +kernel

private def box27014_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram30_left.bind (run row27014Orientation.signs 5 0x32804296639480438460))).map Grid.toRows)
private def box27014_1_gram31_run0 : Option (Grid 12) := box27014_1_gram31_run0Rows.map Grid.ofRows
private theorem box27014_1_gram31_run0_eq : (box27014_1_gram30_left.bind (run row27014Orientation.signs 5 0x32804296639480438460)) = box27014_1_gram31_run0 := by decide +kernel

private theorem box27014_1_gram31_run : box27014_1_gram30_left.bind (run row27014Orientation.signs 5 0x32804296639480438460) = box27014_1_gram31_run0 :=
  box27014_1_gram31_run0_eq

private def box27014_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram31_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27014_1_gram31_left : Option (Grid 12) := box27014_1_gram31_leftRows.map Grid.ofRows
private theorem box27014_1_gram31_left_eq : splitChild? row27014Orientation.signs box27014_1_gram31_run0 0 0 0 6 (133334497181351) false = box27014_1_gram31_left := by decide +kernel

private def box27014_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram31_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27014_1_gram31_right : Option (Grid 12) := box27014_1_gram31_rightRows.map Grid.ofRows
private theorem box27014_1_gram31_right_eq : splitChild? row27014Orientation.signs box27014_1_gram31_run0 0 0 0 6 (133334497181351) true = box27014_1_gram31_right := by decide +kernel

private def box27014_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram31_left.bind (run row27014Orientation.signs 28 0x8042423084203210429680439281324198602140842042969864914380439062423184212140321092b7b287936442318721216063406140))).map Grid.toRows)
private def box27014_1_gram32_run0 : Option (Grid 12) := box27014_1_gram32_run0Rows.map Grid.ofRows
private theorem box27014_1_gram32_run0_eq : (box27014_1_gram31_left.bind (run row27014Orientation.signs 28 0x8042423084203210429680439281324198602140842042969864914380439062423184212140321092b7b287936442318721216063406140)) = box27014_1_gram32_run0 := by decide +kernel

private theorem box27014_1_gram32_run : box27014_1_gram31_left.bind (run row27014Orientation.signs 28 0x8042423084203210429680439281324198602140842042969864914380439062423184212140321092b7b287936442318721216063406140) = box27014_1_gram32_run0 :=
  box27014_1_gram32_run0_eq

def box27014_1_gram32 : Tree 12 := .close 28 0x8042423084203210429680439281324198602140842042969864914380439062423184212140321092b7b287936442318721216063406140
private theorem box27014_1_gram32_checked : box27014_1_gram32.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram32_run (by decide +kernel)

private def box27014_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram31_right.bind (run row27014Orientation.signs 15 0x824042969253804342808420321093648043423184602160634061406120))).map Grid.toRows)
private def box27014_1_gram33_run0 : Option (Grid 12) := box27014_1_gram33_run0Rows.map Grid.ofRows
private theorem box27014_1_gram33_run0_eq : (box27014_1_gram31_right.bind (run row27014Orientation.signs 15 0x824042969253804342808420321093648043423184602160634061406120)) = box27014_1_gram33_run0 := by decide +kernel

private theorem box27014_1_gram33_run : box27014_1_gram31_right.bind (run row27014Orientation.signs 15 0x824042969253804342808420321093648043423184602160634061406120) = box27014_1_gram33_run0 :=
  box27014_1_gram33_run0_eq

def box27014_1_gram33 : Tree 12 := .close 15 0x824042969253804342808420321093648043423184602160634061406120
private theorem box27014_1_gram33_checked : box27014_1_gram33.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram33_run (by decide +kernel)

def box27014_1_gram31 : Tree 12 := .split 5 0x32804296639480438460 0 6 (133334497181351) box27014_1_gram32 box27014_1_gram33
private theorem box27014_1_gram31_checked : box27014_1_gram31.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram31_run box27014_1_gram31_left_eq box27014_1_gram31_right_eq box27014_1_gram32_checked box27014_1_gram33_checked

private def box27014_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram30_right.bind (run row27014Orientation.signs 5 0x42969253936461436340))).map Grid.toRows)
private def box27014_1_gram34_run0 : Option (Grid 12) := box27014_1_gram34_run0Rows.map Grid.ofRows
private theorem box27014_1_gram34_run0_eq : (box27014_1_gram30_right.bind (run row27014Orientation.signs 5 0x42969253936461436340)) = box27014_1_gram34_run0 := by decide +kernel

private theorem box27014_1_gram34_run : box27014_1_gram30_right.bind (run row27014Orientation.signs 5 0x42969253936461436340) = box27014_1_gram34_run0 :=
  box27014_1_gram34_run0_eq

private def box27014_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram34_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27014_1_gram34_left : Option (Grid 12) := box27014_1_gram34_leftRows.map Grid.ofRows
private theorem box27014_1_gram34_left_eq : splitChild? row27014Orientation.signs box27014_1_gram34_run0 0 0 0 6 (133334497181351) false = box27014_1_gram34_left := by decide +kernel

private def box27014_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram34_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27014_1_gram34_right : Option (Grid 12) := box27014_1_gram34_rightRows.map Grid.ofRows
private theorem box27014_1_gram34_right_eq : splitChild? row27014Orientation.signs box27014_1_gram34_run0 0 0 0 6 (133334497181351) true = box27014_1_gram34_right := by decide +kernel

private def box27014_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram34_left.bind (run row27014Orientation.signs 4 0x4231426021606140))).map Grid.toRows)
private def box27014_1_gram35_run0 : Option (Grid 12) := box27014_1_gram35_run0Rows.map Grid.ofRows
private theorem box27014_1_gram35_run0_eq : (box27014_1_gram34_left.bind (run row27014Orientation.signs 4 0x4231426021606140)) = box27014_1_gram35_run0 := by decide +kernel

private theorem box27014_1_gram35_run : box27014_1_gram34_left.bind (run row27014Orientation.signs 4 0x4231426021606140) = box27014_1_gram35_run0 :=
  box27014_1_gram35_run0_eq

def box27014_1_gram35 : Tree 12 := .close 4 0x4231426021606140
private theorem box27014_1_gram35_checked : box27014_1_gram35.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram35_run (by decide +kernel)

private def box27014_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram34_right.bind (run row27014Orientation.signs 6 0x204142314260216061406120))).map Grid.toRows)
private def box27014_1_gram36_run0 : Option (Grid 12) := box27014_1_gram36_run0Rows.map Grid.ofRows
private theorem box27014_1_gram36_run0_eq : (box27014_1_gram34_right.bind (run row27014Orientation.signs 6 0x204142314260216061406120)) = box27014_1_gram36_run0 := by decide +kernel

private theorem box27014_1_gram36_run : box27014_1_gram34_right.bind (run row27014Orientation.signs 6 0x204142314260216061406120) = box27014_1_gram36_run0 :=
  box27014_1_gram36_run0_eq

def box27014_1_gram36 : Tree 12 := .close 6 0x204142314260216061406120
private theorem box27014_1_gram36_checked : box27014_1_gram36.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram36_run (by decide +kernel)

def box27014_1_gram34 : Tree 12 := .split 5 0x42969253936461436340 0 6 (133334497181351) box27014_1_gram35 box27014_1_gram36
private theorem box27014_1_gram34_checked : box27014_1_gram34.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram34_run box27014_1_gram34_left_eq box27014_1_gram34_right_eq box27014_1_gram35_checked box27014_1_gram36_checked

def box27014_1_gram30 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box27014_1_gram31 box27014_1_gram34
private theorem box27014_1_gram30_checked : box27014_1_gram30.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram30_run box27014_1_gram30_left_eq box27014_1_gram30_right_eq box27014_1_gram31_checked box27014_1_gram34_checked

private def box27014_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram29_right.bind (run row27014Orientation.signs 23 0x423121403210423121404231321021402180804384204280842042964231421092b7b28787212180843080626120))).map Grid.toRows)
private def box27014_1_gram37_run0 : Option (Grid 12) := box27014_1_gram37_run0Rows.map Grid.ofRows
private theorem box27014_1_gram37_run0_eq : (box27014_1_gram29_right.bind (run row27014Orientation.signs 23 0x423121403210423121404231321021402180804384204280842042964231421092b7b28787212180843080626120)) = box27014_1_gram37_run0 := by decide +kernel

private theorem box27014_1_gram37_run : box27014_1_gram29_right.bind (run row27014Orientation.signs 23 0x423121403210423121404231321021402180804384204280842042964231421092b7b28787212180843080626120) = box27014_1_gram37_run0 :=
  box27014_1_gram37_run0_eq

private def box27014_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram37_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27014_1_gram37_left : Option (Grid 12) := box27014_1_gram37_leftRows.map Grid.ofRows
private theorem box27014_1_gram37_left_eq : splitChild? row27014Orientation.signs box27014_1_gram37_run0 0 0 4 6 (-157065249771695) false = box27014_1_gram37_left := by decide +kernel

private def box27014_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram37_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27014_1_gram37_right : Option (Grid 12) := box27014_1_gram37_rightRows.map Grid.ofRows
private theorem box27014_1_gram37_right_eq : splitChild? row27014Orientation.signs box27014_1_gram37_run0 0 0 4 6 (-157065249771695) true = box27014_1_gram37_right := by decide +kernel

private def box27014_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram37_left.bind (run row27014Orientation.signs 21 0x914393629162613292816321218082403240429691866394986493648043324142318460634061402140))).map Grid.toRows)
private def box27014_1_gram38_run0 : Option (Grid 12) := box27014_1_gram38_run0Rows.map Grid.ofRows
private theorem box27014_1_gram38_run0_eq : (box27014_1_gram37_left.bind (run row27014Orientation.signs 21 0x914393629162613292816321218082403240429691866394986493648043324142318460634061402140)) = box27014_1_gram38_run0 := by decide +kernel

private theorem box27014_1_gram38_run : box27014_1_gram37_left.bind (run row27014Orientation.signs 21 0x914393629162613292816321218082403240429691866394986493648043324142318460634061402140) = box27014_1_gram38_run0 :=
  box27014_1_gram38_run0_eq

def box27014_1_gram38 : Tree 12 := .close 21 0x914393629162613292816321218082403240429691866394986493648043324142318460634061402140
private theorem box27014_1_gram38_checked : box27014_1_gram38.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram38_run (by decide +kernel)

private def box27014_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram37_right.bind (run row27014Orientation.signs 3 0x324042963241))).map Grid.toRows)
private def box27014_1_gram39_run0 : Option (Grid 12) := box27014_1_gram39_run0Rows.map Grid.ofRows
private theorem box27014_1_gram39_run0_eq : (box27014_1_gram37_right.bind (run row27014Orientation.signs 3 0x324042963241)) = box27014_1_gram39_run0 := by decide +kernel

private theorem box27014_1_gram39_run : box27014_1_gram37_right.bind (run row27014Orientation.signs 3 0x324042963241) = box27014_1_gram39_run0 :=
  box27014_1_gram39_run0_eq

def box27014_1_gram39 : Tree 12 := .close 3 0x324042963241
private theorem box27014_1_gram39_checked : box27014_1_gram39.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram39_run (by decide +kernel)

def box27014_1_gram37 : Tree 12 := .split 23 0x423121403210423121404231321021402180804384204280842042964231421092b7b28787212180843080626120 4 6 (-157065249771695) box27014_1_gram38 box27014_1_gram39
private theorem box27014_1_gram37_checked : box27014_1_gram37.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram37_run box27014_1_gram37_left_eq box27014_1_gram37_right_eq box27014_1_gram38_checked box27014_1_gram39_checked

def box27014_1_gram29 : Tree 12 := .split 0 0x0 0 6 (157065249771694) box27014_1_gram30 box27014_1_gram37
private theorem box27014_1_gram29_checked : box27014_1_gram29.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram29_run box27014_1_gram29_left_eq box27014_1_gram29_right_eq box27014_1_gram30_checked box27014_1_gram37_checked

private theorem box27014_1_gram40_run : box27014_1_gram28_right.bind (run row27014Orientation.signs 0 0x0) = box27014_1_gram28_right :=
  run_from_zero row27014Orientation.signs 0 box27014_1_gram28_right

private def box27014_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram28_right 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27014_1_gram40_left : Option (Grid 12) := box27014_1_gram40_leftRows.map Grid.ofRows
private theorem box27014_1_gram40_left_eq : splitChild? row27014Orientation.signs box27014_1_gram28_right 0 0 4 6 (-62142239410325) false = box27014_1_gram40_left := by decide +kernel

private def box27014_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram28_right 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27014_1_gram40_right : Option (Grid 12) := box27014_1_gram40_rightRows.map Grid.ofRows
private theorem box27014_1_gram40_right_eq : splitChild? row27014Orientation.signs box27014_1_gram28_right 0 0 4 6 (-62142239410325) true = box27014_1_gram40_right := by decide +kernel

private def box27014_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram40_left.bind (run row27014Orientation.signs 3 0x614363404296))).map Grid.toRows)
private def box27014_1_gram41_run0 : Option (Grid 12) := box27014_1_gram41_run0Rows.map Grid.ofRows
private theorem box27014_1_gram41_run0_eq : (box27014_1_gram40_left.bind (run row27014Orientation.signs 3 0x614363404296)) = box27014_1_gram41_run0 := by decide +kernel

private theorem box27014_1_gram41_run : box27014_1_gram40_left.bind (run row27014Orientation.signs 3 0x614363404296) = box27014_1_gram41_run0 :=
  box27014_1_gram41_run0_eq

private def box27014_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram41_run0 0 0 0 6 (154762217612705) false).map Grid.toRows)
private def box27014_1_gram41_left : Option (Grid 12) := box27014_1_gram41_leftRows.map Grid.ofRows
private theorem box27014_1_gram41_left_eq : splitChild? row27014Orientation.signs box27014_1_gram41_run0 0 0 0 6 (154762217612705) false = box27014_1_gram41_left := by decide +kernel

private def box27014_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram41_run0 0 0 0 6 (154762217612705) true).map Grid.toRows)
private def box27014_1_gram41_right : Option (Grid 12) := box27014_1_gram41_rightRows.map Grid.ofRows
private theorem box27014_1_gram41_right_eq : splitChild? row27014Orientation.signs box27014_1_gram41_run0 0 0 0 6 (154762217612705) true = box27014_1_gram41_right := by decide +kernel

private def box27014_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram41_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_1_gram42_run0 : Option (Grid 12) := box27014_1_gram42_run0Rows.map Grid.ofRows
private theorem box27014_1_gram42_run0_eq : (box27014_1_gram41_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_1_gram42_run0 := by decide +kernel

private theorem box27014_1_gram42_run : box27014_1_gram41_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_1_gram42_run0 :=
  box27014_1_gram42_run0_eq

private def box27014_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram42_run0 0 0 4 6 (-85872992000668) false).map Grid.toRows)
private def box27014_1_gram42_left : Option (Grid 12) := box27014_1_gram42_leftRows.map Grid.ofRows
private theorem box27014_1_gram42_left_eq : splitChild? row27014Orientation.signs box27014_1_gram42_run0 0 0 4 6 (-85872992000668) false = box27014_1_gram42_left := by decide +kernel

private def box27014_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram42_run0 0 0 4 6 (-85872992000668) true).map Grid.toRows)
private def box27014_1_gram42_right : Option (Grid 12) := box27014_1_gram42_rightRows.map Grid.ofRows
private theorem box27014_1_gram42_right_eq : splitChild? row27014Orientation.signs box27014_1_gram42_run0 0 0 4 6 (-85872992000668) true = box27014_1_gram42_right := by decide +kernel

private def box27014_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram42_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140))).map Grid.toRows)
private def box27014_1_gram43_run0 : Option (Grid 12) := box27014_1_gram43_run0Rows.map Grid.ofRows
private theorem box27014_1_gram43_run0_eq : (box27014_1_gram42_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140)) = box27014_1_gram43_run0 := by decide +kernel

private theorem box27014_1_gram43_run : box27014_1_gram42_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140) = box27014_1_gram43_run0 :=
  box27014_1_gram43_run0_eq

def box27014_1_gram43 : Tree 12 := .close 7 0x3190934091409364916490646140
private theorem box27014_1_gram43_checked : box27014_1_gram43.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram43_run (by decide +kernel)

private def box27014_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram42_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140))).map Grid.toRows)
private def box27014_1_gram44_run0 : Option (Grid 12) := box27014_1_gram44_run0Rows.map Grid.ofRows
private theorem box27014_1_gram44_run0_eq : (box27014_1_gram42_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140)) = box27014_1_gram44_run0 := by decide +kernel

private theorem box27014_1_gram44_run : box27014_1_gram42_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140) = box27014_1_gram44_run0 :=
  box27014_1_gram44_run0_eq

def box27014_1_gram44 : Tree 12 := .close 6 0x913093109364916490646140
private theorem box27014_1_gram44_checked : box27014_1_gram44.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram42_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram44_run (by decide +kernel)

def box27014_1_gram42 : Tree 12 := .split 1 0x9062 4 6 (-85872992000668) box27014_1_gram43 box27014_1_gram44
private theorem box27014_1_gram42_checked : box27014_1_gram42.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram42_run box27014_1_gram42_left_eq box27014_1_gram42_right_eq box27014_1_gram43_checked box27014_1_gram44_checked

private def box27014_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram41_right.bind (run row27014Orientation.signs 13 0x4321324021304210321042969253324121804210936480626340))).map Grid.toRows)
private def box27014_1_gram45_run0 : Option (Grid 12) := box27014_1_gram45_run0Rows.map Grid.ofRows
private theorem box27014_1_gram45_run0_eq : (box27014_1_gram41_right.bind (run row27014Orientation.signs 13 0x4321324021304210321042969253324121804210936480626340)) = box27014_1_gram45_run0 := by decide +kernel

private theorem box27014_1_gram45_run : box27014_1_gram41_right.bind (run row27014Orientation.signs 13 0x4321324021304210321042969253324121804210936480626340) = box27014_1_gram45_run0 :=
  box27014_1_gram45_run0_eq

def box27014_1_gram45 : Tree 12 := .close 13 0x4321324021304210321042969253324121804210936480626340
private theorem box27014_1_gram45_checked : box27014_1_gram45.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram45_run (by decide +kernel)

def box27014_1_gram41 : Tree 12 := .split 3 0x614363404296 0 6 (154762217612705) box27014_1_gram42 box27014_1_gram45
private theorem box27014_1_gram41_checked : box27014_1_gram41.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box27014_1_gram41_run box27014_1_gram41_left_eq box27014_1_gram41_right_eq box27014_1_gram42_checked box27014_1_gram45_checked

private def box27014_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram40_right.bind (run row27014Orientation.signs 17 0x91439341914393419143934191439341914393419143a49693649064614360436340))).map Grid.toRows)
private def box27014_1_gram46_run0 : Option (Grid 12) := box27014_1_gram46_run0Rows.map Grid.ofRows
private theorem box27014_1_gram46_run0_eq : (box27014_1_gram40_right.bind (run row27014Orientation.signs 17 0x91439341914393419143934191439341914393419143a49693649064614360436340)) = box27014_1_gram46_run0 := by decide +kernel

private theorem box27014_1_gram46_run : box27014_1_gram40_right.bind (run row27014Orientation.signs 17 0x91439341914393419143934191439341914393419143a49693649064614360436340) = box27014_1_gram46_run0 :=
  box27014_1_gram46_run0_eq

private def box27014_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram46_run0 0 0 0 6 (141005834076625) false).map Grid.toRows)
private def box27014_1_gram46_left : Option (Grid 12) := box27014_1_gram46_leftRows.map Grid.ofRows
private theorem box27014_1_gram46_left_eq : splitChild? row27014Orientation.signs box27014_1_gram46_run0 0 0 0 6 (141005834076625) false = box27014_1_gram46_left := by decide +kernel

private def box27014_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_1_gram46_run0 0 0 0 6 (141005834076625) true).map Grid.toRows)
private def box27014_1_gram46_right : Option (Grid 12) := box27014_1_gram46_rightRows.map Grid.ofRows
private theorem box27014_1_gram46_right_eq : splitChild? row27014Orientation.signs box27014_1_gram46_run0 0 0 0 6 (141005834076625) true = box27014_1_gram46_right := by decide +kernel

private def box27014_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram46_left.bind (run row27014Orientation.signs 20 0x93419340914093109143906292819341903191402130931032109062928198619341903121606140))).map Grid.toRows)
private def box27014_1_gram47_run0 : Option (Grid 12) := box27014_1_gram47_run0Rows.map Grid.ofRows
private theorem box27014_1_gram47_run0_eq : (box27014_1_gram46_left.bind (run row27014Orientation.signs 20 0x93419340914093109143906292819341903191402130931032109062928198619341903121606140)) = box27014_1_gram47_run0 := by decide +kernel

private theorem box27014_1_gram47_run : box27014_1_gram46_left.bind (run row27014Orientation.signs 20 0x93419340914093109143906292819341903191402130931032109062928198619341903121606140) = box27014_1_gram47_run0 :=
  box27014_1_gram47_run0_eq

def box27014_1_gram47 : Tree 12 := .close 20 0x93419340914093109143906292819341903191402130931032109062928198619341903121606140
private theorem box27014_1_gram47_checked : box27014_1_gram47.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box27014_1_gram47_run (by decide +kernel)

private def box27014_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_1_gram46_right.bind (run row27014Orientation.signs 15 0xa094a06490629281a061a45190312180a460a160546380636143a0626340))).map Grid.toRows)
private def box27014_1_gram48_run0 : Option (Grid 12) := box27014_1_gram48_run0Rows.map Grid.ofRows
private theorem box27014_1_gram48_run0_eq : (box27014_1_gram46_right.bind (run row27014Orientation.signs 15 0xa094a06490629281a061a45190312180a460a160546380636143a0626340)) = box27014_1_gram48_run0 := by decide +kernel

private theorem box27014_1_gram48_run : box27014_1_gram46_right.bind (run row27014Orientation.signs 15 0xa094a06490629281a061a45190312180a460a160546380636143a0626340) = box27014_1_gram48_run0 :=
  box27014_1_gram48_run0_eq

def box27014_1_gram48 : Tree 12 := .close 15 0xa094a06490629281a061a45190312180a460a160546380636143a0626340
private theorem box27014_1_gram48_checked : box27014_1_gram48.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box27014_1_gram48_run (by decide +kernel)

def box27014_1_gram46 : Tree 12 := .split 17 0x91439341914393419143934191439341914393419143a49693649064614360436340 0 6 (141005834076625) box27014_1_gram47 box27014_1_gram48
private theorem box27014_1_gram46_checked : box27014_1_gram46.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram46_run box27014_1_gram46_left_eq box27014_1_gram46_right_eq box27014_1_gram47_checked box27014_1_gram48_checked

def box27014_1_gram40 : Tree 12 := .split 0 0x0 4 6 (-62142239410325) box27014_1_gram41 box27014_1_gram46
private theorem box27014_1_gram40_checked : box27014_1_gram40.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram40_run box27014_1_gram40_left_eq box27014_1_gram40_right_eq box27014_1_gram41_checked box27014_1_gram46_checked

def box27014_1_gram28 : Tree 12 := .split 3 0x328080626120 4 6 (-109603744591010) box27014_1_gram29 box27014_1_gram40
private theorem box27014_1_gram28_checked : box27014_1_gram28.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27014_1_gram28_run box27014_1_gram28_left_eq box27014_1_gram28_right_eq box27014_1_gram29_checked box27014_1_gram40_checked

def box27014_1_gram0 : Tree 12 := .split 7 0x92b7b28763526152502132802150 0 6 (109603744591009) box27014_1_gram1 box27014_1_gram28
private theorem box27014_1_gram0_checked : box27014_1_gram0.checkToFrom row27014Orientation.signs (fun _ => false) box27014_1_start = true :=
  Tree.checkToFrom_split_eq box27014_1_gram0_run box27014_1_gram0_left_eq box27014_1_gram0_right_eq box27014_1_gram1_checked box27014_1_gram28_checked

def box27014_1 : CoherenceTree 12 := .box box27014_1_gram0

theorem box27014_1_checked : box27014_1.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27014Pattern) (s := row27014Orientation.signs) (cuts := row27014Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27014_1_gram0)
    box27014_1_start_eq box27014_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
