module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12132_10_start : Option (Grid 12) := box12132_10_startRows.map Grid.ofRows
private theorem box12132_10_start_eq : (some (angleStart row12132Pattern row12132Cuts (207482242207841, 207851678114774))) = box12132_10_start := by decide +kernel

private def box12132_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_start.bind (run row12132Orientation.signs 7 0x21303210213032102130321051a4))).map Grid.toRows)
private def box12132_10_gram0_run0 : Option (Grid 12) := box12132_10_gram0_run0Rows.map Grid.ofRows
private theorem box12132_10_gram0_run0_eq : (box12132_10_start.bind (run row12132Orientation.signs 7 0x21303210213032102130321051a4)) = box12132_10_gram0_run0 := by decide +kernel

private theorem box12132_10_gram0_run : box12132_10_start.bind (run row12132Orientation.signs 7 0x21303210213032102130321051a4) = box12132_10_gram0_run0 :=
  box12132_10_gram0_run0_eq

private def box12132_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram0_run0 0 0 1 5 (20284948035556) false).map Grid.toRows)
private def box12132_10_gram0_left : Option (Grid 12) := box12132_10_gram0_leftRows.map Grid.ofRows
private theorem box12132_10_gram0_left_eq : splitChild? row12132Orientation.signs box12132_10_gram0_run0 0 0 1 5 (20284948035556) false = box12132_10_gram0_left := by decide +kernel

private def box12132_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram0_run0 0 0 1 5 (20284948035556) true).map Grid.toRows)
private def box12132_10_gram0_right : Option (Grid 12) := box12132_10_gram0_rightRows.map Grid.ofRows
private theorem box12132_10_gram0_right_eq : splitChild? row12132Orientation.signs box12132_10_gram0_run0 0 0 1 5 (20284948035556) true = box12132_10_gram0_right := by decide +kernel

private theorem box12132_10_gram1_run : box12132_10_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram0_left

private def box12132_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram0_left 0 0 1 5 (-73498417004053) false).map Grid.toRows)
private def box12132_10_gram1_left : Option (Grid 12) := box12132_10_gram1_leftRows.map Grid.ofRows
private theorem box12132_10_gram1_left_eq : splitChild? row12132Orientation.signs box12132_10_gram0_left 0 0 1 5 (-73498417004053) false = box12132_10_gram1_left := by decide +kernel

private def box12132_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram0_left 0 0 1 5 (-73498417004053) true).map Grid.toRows)
private def box12132_10_gram1_right : Option (Grid 12) := box12132_10_gram1_rightRows.map Grid.ofRows
private theorem box12132_10_gram1_right_eq : splitChild? row12132Orientation.signs box12132_10_gram0_left 0 0 1 5 (-73498417004053) true = box12132_10_gram1_right := by decide +kernel

private def box12132_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram1_left.bind (run row12132Orientation.signs 2 0x75a14051))).map Grid.toRows)
private def box12132_10_gram2_run0 : Option (Grid 12) := box12132_10_gram2_run0Rows.map Grid.ofRows
private theorem box12132_10_gram2_run0_eq : (box12132_10_gram1_left.bind (run row12132Orientation.signs 2 0x75a14051)) = box12132_10_gram2_run0 := by decide +kernel

private theorem box12132_10_gram2_run : box12132_10_gram1_left.bind (run row12132Orientation.signs 2 0x75a14051) = box12132_10_gram2_run0 :=
  box12132_10_gram2_run0_eq

private def box12132_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram2_run0 0 0 3 10 (-116128698489512) false).map Grid.toRows)
private def box12132_10_gram2_left : Option (Grid 12) := box12132_10_gram2_leftRows.map Grid.ofRows
private theorem box12132_10_gram2_left_eq : splitChild? row12132Orientation.signs box12132_10_gram2_run0 0 0 3 10 (-116128698489512) false = box12132_10_gram2_left := by decide +kernel

private def box12132_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram2_run0 0 0 3 10 (-116128698489512) true).map Grid.toRows)
private def box12132_10_gram2_right : Option (Grid 12) := box12132_10_gram2_rightRows.map Grid.ofRows
private theorem box12132_10_gram2_right_eq : splitChild? row12132Orientation.signs box12132_10_gram2_run0 0 0 3 10 (-116128698489512) true = box12132_10_gram2_right := by decide +kernel

private def box12132_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram2_left.bind (run row12132Orientation.signs 8 0xa1544031541043105041403143104031))).map Grid.toRows)
private def box12132_10_gram3_run0 : Option (Grid 12) := box12132_10_gram3_run0Rows.map Grid.ofRows
private theorem box12132_10_gram3_run0_eq : (box12132_10_gram2_left.bind (run row12132Orientation.signs 8 0xa1544031541043105041403143104031)) = box12132_10_gram3_run0 := by decide +kernel

private theorem box12132_10_gram3_run : box12132_10_gram2_left.bind (run row12132Orientation.signs 8 0xa1544031541043105041403143104031) = box12132_10_gram3_run0 :=
  box12132_10_gram3_run0_eq

private def box12132_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram3_run0 0 0 1 10 (72239521424248) false).map Grid.toRows)
private def box12132_10_gram3_left : Option (Grid 12) := box12132_10_gram3_leftRows.map Grid.ofRows
private theorem box12132_10_gram3_left_eq : splitChild? row12132Orientation.signs box12132_10_gram3_run0 0 0 1 10 (72239521424248) false = box12132_10_gram3_left := by decide +kernel

private def box12132_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram3_run0 0 0 1 10 (72239521424248) true).map Grid.toRows)
private def box12132_10_gram3_right : Option (Grid 12) := box12132_10_gram3_rightRows.map Grid.ofRows
private theorem box12132_10_gram3_right_eq : splitChild? row12132Orientation.signs box12132_10_gram3_run0 0 0 1 10 (72239521424248) true = box12132_10_gram3_right := by decide +kernel

private def box12132_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram3_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_10_gram4_run0 : Option (Grid 12) := box12132_10_gram4_run0Rows.map Grid.ofRows
private theorem box12132_10_gram4_run0_eq : (box12132_10_gram3_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_10_gram4_run0 := by decide +kernel

private theorem box12132_10_gram4_run : box12132_10_gram3_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_10_gram4_run0 :=
  box12132_10_gram4_run0_eq

private def box12132_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram4_run0 0 0 1 5 (-120390099523858) false).map Grid.toRows)
private def box12132_10_gram4_left : Option (Grid 12) := box12132_10_gram4_leftRows.map Grid.ofRows
private theorem box12132_10_gram4_left_eq : splitChild? row12132Orientation.signs box12132_10_gram4_run0 0 0 1 5 (-120390099523858) false = box12132_10_gram4_left := by decide +kernel

private def box12132_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram4_run0 0 0 1 5 (-120390099523858) true).map Grid.toRows)
private def box12132_10_gram4_right : Option (Grid 12) := box12132_10_gram4_rightRows.map Grid.ofRows
private theorem box12132_10_gram4_right_eq : splitChild? row12132Orientation.signs box12132_10_gram4_run0 0 0 1 5 (-120390099523858) true = box12132_10_gram4_right := by decide +kernel

private def box12132_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410))).map Grid.toRows)
private def box12132_10_gram5_run0 : Option (Grid 12) := box12132_10_gram5_run0Rows.map Grid.ofRows
private theorem box12132_10_gram5_run0_eq : (box12132_10_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410)) = box12132_10_gram5_run0 := by decide +kernel

private theorem box12132_10_gram5_run : box12132_10_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410) = box12132_10_gram5_run0 :=
  box12132_10_gram5_run0_eq

def box12132_10_gram5 : Tree 12 := .close 10 0x7430431070a57054a05140515041752121505410
private theorem box12132_10_gram5_checked : box12132_10_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram5_run (by decide +kernel)

private def box12132_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram4_right.bind (run row12132Orientation.signs 7 0x91a791a4a19497a171a991a79751))).map Grid.toRows)
private def box12132_10_gram6_run0 : Option (Grid 12) := box12132_10_gram6_run0Rows.map Grid.ofRows
private theorem box12132_10_gram6_run0_eq : (box12132_10_gram4_right.bind (run row12132Orientation.signs 7 0x91a791a4a19497a171a991a79751)) = box12132_10_gram6_run0 := by decide +kernel

private theorem box12132_10_gram6_run : box12132_10_gram4_right.bind (run row12132Orientation.signs 7 0x91a791a4a19497a171a991a79751) = box12132_10_gram6_run0 :=
  box12132_10_gram6_run0_eq

def box12132_10_gram6 : Tree 12 := .close 7 0x91a791a4a19497a171a991a79751
private theorem box12132_10_gram6_checked : box12132_10_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram6_run (by decide +kernel)

def box12132_10_gram4 : Tree 12 := .split 1 0x91a4 1 5 (-120390099523858) box12132_10_gram5 box12132_10_gram6
private theorem box12132_10_gram4_checked : box12132_10_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram4_run box12132_10_gram4_left_eq box12132_10_gram4_right_eq box12132_10_gram5_checked box12132_10_gram6_checked

private def box12132_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram3_right.bind (run row12132Orientation.signs 17 0x705275919571975170517541503154a091a451a4a154508354a153a140a1a051a031))).map Grid.toRows)
private def box12132_10_gram7_run0 : Option (Grid 12) := box12132_10_gram7_run0Rows.map Grid.ofRows
private theorem box12132_10_gram7_run0_eq : (box12132_10_gram3_right.bind (run row12132Orientation.signs 17 0x705275919571975170517541503154a091a451a4a154508354a153a140a1a051a031)) = box12132_10_gram7_run0 := by decide +kernel

private theorem box12132_10_gram7_run : box12132_10_gram3_right.bind (run row12132Orientation.signs 17 0x705275919571975170517541503154a091a451a4a154508354a153a140a1a051a031) = box12132_10_gram7_run0 :=
  box12132_10_gram7_run0_eq

def box12132_10_gram7 : Tree 12 := .close 17 0x705275919571975170517541503154a091a451a4a154508354a153a140a1a051a031
private theorem box12132_10_gram7_checked : box12132_10_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram7_run (by decide +kernel)

def box12132_10_gram3 : Tree 12 := .split 8 0xa1544031541043105041403143104031 1 10 (72239521424248) box12132_10_gram4 box12132_10_gram7
private theorem box12132_10_gram3_checked : box12132_10_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram3_run box12132_10_gram3_left_eq box12132_10_gram3_right_eq box12132_10_gram4_checked box12132_10_gram7_checked

private def box12132_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram2_right.bind (run row12132Orientation.signs 7 0xa154541050414031431040314310))).map Grid.toRows)
private def box12132_10_gram8_run0 : Option (Grid 12) := box12132_10_gram8_run0Rows.map Grid.ofRows
private theorem box12132_10_gram8_run0_eq : (box12132_10_gram2_right.bind (run row12132Orientation.signs 7 0xa154541050414031431040314310)) = box12132_10_gram8_run0 := by decide +kernel

private theorem box12132_10_gram8_run : box12132_10_gram2_right.bind (run row12132Orientation.signs 7 0xa154541050414031431040314310) = box12132_10_gram8_run0 :=
  box12132_10_gram8_run0_eq

private def box12132_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram8_run0 0 0 1 10 (72239521424248) false).map Grid.toRows)
private def box12132_10_gram8_left : Option (Grid 12) := box12132_10_gram8_leftRows.map Grid.ofRows
private theorem box12132_10_gram8_left_eq : splitChild? row12132Orientation.signs box12132_10_gram8_run0 0 0 1 10 (72239521424248) false = box12132_10_gram8_left := by decide +kernel

private def box12132_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram8_run0 0 0 1 10 (72239521424248) true).map Grid.toRows)
private def box12132_10_gram8_right : Option (Grid 12) := box12132_10_gram8_rightRows.map Grid.ofRows
private theorem box12132_10_gram8_right_eq : splitChild? row12132Orientation.signs box12132_10_gram8_run0 0 0 1 10 (72239521424248) true = box12132_10_gram8_right := by decide +kernel

private def box12132_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram8_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_10_gram9_run0 : Option (Grid 12) := box12132_10_gram9_run0Rows.map Grid.ofRows
private theorem box12132_10_gram9_run0_eq : (box12132_10_gram8_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_10_gram9_run0 := by decide +kernel

private theorem box12132_10_gram9_run : box12132_10_gram8_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_10_gram9_run0 :=
  box12132_10_gram9_run0_eq

private def box12132_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram9_run0 0 0 1 5 (-120390099523858) false).map Grid.toRows)
private def box12132_10_gram9_left : Option (Grid 12) := box12132_10_gram9_leftRows.map Grid.ofRows
private theorem box12132_10_gram9_left_eq : splitChild? row12132Orientation.signs box12132_10_gram9_run0 0 0 1 5 (-120390099523858) false = box12132_10_gram9_left := by decide +kernel

private def box12132_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram9_run0 0 0 1 5 (-120390099523858) true).map Grid.toRows)
private def box12132_10_gram9_right : Option (Grid 12) := box12132_10_gram9_rightRows.map Grid.ofRows
private theorem box12132_10_gram9_right_eq : splitChild? row12132Orientation.signs box12132_10_gram9_run0 0 0 1 5 (-120390099523858) true = box12132_10_gram9_right := by decide +kernel

private def box12132_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram9_left.bind (run row12132Orientation.signs 11 0x7430431070a575a47054a05140515041752121505410))).map Grid.toRows)
private def box12132_10_gram10_run0 : Option (Grid 12) := box12132_10_gram10_run0Rows.map Grid.ofRows
private theorem box12132_10_gram10_run0_eq : (box12132_10_gram9_left.bind (run row12132Orientation.signs 11 0x7430431070a575a47054a05140515041752121505410)) = box12132_10_gram10_run0 := by decide +kernel

private theorem box12132_10_gram10_run : box12132_10_gram9_left.bind (run row12132Orientation.signs 11 0x7430431070a575a47054a05140515041752121505410) = box12132_10_gram10_run0 :=
  box12132_10_gram10_run0_eq

def box12132_10_gram10 : Tree 12 := .close 11 0x7430431070a575a47054a05140515041752121505410
private theorem box12132_10_gram10_checked : box12132_10_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram10_run (by decide +kernel)

private def box12132_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram9_right.bind (run row12132Orientation.signs 7 0x91a791a4a19497a171a991a79751))).map Grid.toRows)
private def box12132_10_gram11_run0 : Option (Grid 12) := box12132_10_gram11_run0Rows.map Grid.ofRows
private theorem box12132_10_gram11_run0_eq : (box12132_10_gram9_right.bind (run row12132Orientation.signs 7 0x91a791a4a19497a171a991a79751)) = box12132_10_gram11_run0 := by decide +kernel

private theorem box12132_10_gram11_run : box12132_10_gram9_right.bind (run row12132Orientation.signs 7 0x91a791a4a19497a171a991a79751) = box12132_10_gram11_run0 :=
  box12132_10_gram11_run0_eq

def box12132_10_gram11 : Tree 12 := .close 7 0x91a791a4a19497a171a991a79751
private theorem box12132_10_gram11_checked : box12132_10_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram11_run (by decide +kernel)

def box12132_10_gram9 : Tree 12 := .split 1 0x91a4 1 5 (-120390099523858) box12132_10_gram10 box12132_10_gram11
private theorem box12132_10_gram9_checked : box12132_10_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram9_run box12132_10_gram9_left_eq box12132_10_gram9_right_eq box12132_10_gram10_checked box12132_10_gram11_checked

private def box12132_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram8_right.bind (run row12132Orientation.signs 10 0x715275919571975191a591a451a4a15475a154a1))).map Grid.toRows)
private def box12132_10_gram12_run0 : Option (Grid 12) := box12132_10_gram12_run0Rows.map Grid.ofRows
private theorem box12132_10_gram12_run0_eq : (box12132_10_gram8_right.bind (run row12132Orientation.signs 10 0x715275919571975191a591a451a4a15475a154a1)) = box12132_10_gram12_run0 := by decide +kernel

private theorem box12132_10_gram12_run : box12132_10_gram8_right.bind (run row12132Orientation.signs 10 0x715275919571975191a591a451a4a15475a154a1) = box12132_10_gram12_run0 :=
  box12132_10_gram12_run0_eq

def box12132_10_gram12 : Tree 12 := .close 10 0x715275919571975191a591a451a4a15475a154a1
private theorem box12132_10_gram12_checked : box12132_10_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram12_run (by decide +kernel)

def box12132_10_gram8 : Tree 12 := .split 7 0xa154541050414031431040314310 1 10 (72239521424248) box12132_10_gram9 box12132_10_gram12
private theorem box12132_10_gram8_checked : box12132_10_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram8_run box12132_10_gram8_left_eq box12132_10_gram8_right_eq box12132_10_gram9_checked box12132_10_gram12_checked

def box12132_10_gram2 : Tree 12 := .split 2 0x75a14051 3 10 (-116128698489512) box12132_10_gram3 box12132_10_gram8
private theorem box12132_10_gram2_checked : box12132_10_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram2_run box12132_10_gram2_left_eq box12132_10_gram2_right_eq box12132_10_gram3_checked box12132_10_gram8_checked

private theorem box12132_10_gram13_run : box12132_10_gram1_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram1_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram1_right

private def box12132_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram1_right 0 0 3 10 (-116128698489512) false).map Grid.toRows)
private def box12132_10_gram13_left : Option (Grid 12) := box12132_10_gram13_leftRows.map Grid.ofRows
private theorem box12132_10_gram13_left_eq : splitChild? row12132Orientation.signs box12132_10_gram1_right 0 0 3 10 (-116128698489512) false = box12132_10_gram13_left := by decide +kernel

private def box12132_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram1_right 0 0 3 10 (-116128698489512) true).map Grid.toRows)
private def box12132_10_gram13_right : Option (Grid 12) := box12132_10_gram13_rightRows.map Grid.ofRows
private theorem box12132_10_gram13_right_eq : splitChild? row12132Orientation.signs box12132_10_gram1_right 0 0 3 10 (-116128698489512) true = box12132_10_gram13_right := by decide +kernel

private def box12132_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram13_left.bind (run row12132Orientation.signs 3 0x975191a4a173))).map Grid.toRows)
private def box12132_10_gram14_run0 : Option (Grid 12) := box12132_10_gram14_run0Rows.map Grid.ofRows
private theorem box12132_10_gram14_run0_eq : (box12132_10_gram13_left.bind (run row12132Orientation.signs 3 0x975191a4a173)) = box12132_10_gram14_run0 := by decide +kernel

private theorem box12132_10_gram14_run : box12132_10_gram13_left.bind (run row12132Orientation.signs 3 0x975191a4a173) = box12132_10_gram14_run0 :=
  box12132_10_gram14_run0_eq

private def box12132_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram14_run0 0 0 1 10 (81055390458147) false).map Grid.toRows)
private def box12132_10_gram14_left : Option (Grid 12) := box12132_10_gram14_leftRows.map Grid.ofRows
private theorem box12132_10_gram14_left_eq : splitChild? row12132Orientation.signs box12132_10_gram14_run0 0 0 1 10 (81055390458147) false = box12132_10_gram14_left := by decide +kernel

private def box12132_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram14_run0 0 0 1 10 (81055390458147) true).map Grid.toRows)
private def box12132_10_gram14_right : Option (Grid 12) := box12132_10_gram14_rightRows.map Grid.ofRows
private theorem box12132_10_gram14_right_eq : splitChild? row12132Orientation.signs box12132_10_gram14_run0 0 0 1 10 (81055390458147) true = box12132_10_gram14_right := by decide +kernel

private def box12132_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram14_left.bind (run row12132Orientation.signs 7 0x71a991a791a4a19491a7975191a4))).map Grid.toRows)
private def box12132_10_gram15_run0 : Option (Grid 12) := box12132_10_gram15_run0Rows.map Grid.ofRows
private theorem box12132_10_gram15_run0_eq : (box12132_10_gram14_left.bind (run row12132Orientation.signs 7 0x71a991a791a4a19491a7975191a4)) = box12132_10_gram15_run0 := by decide +kernel

private theorem box12132_10_gram15_run : box12132_10_gram14_left.bind (run row12132Orientation.signs 7 0x71a991a791a4a19491a7975191a4) = box12132_10_gram15_run0 :=
  box12132_10_gram15_run0_eq

def box12132_10_gram15 : Tree 12 := .close 7 0x71a991a791a4a19491a7975191a4
private theorem box12132_10_gram15_checked : box12132_10_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram15_run (by decide +kernel)

private def box12132_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram14_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371))).map Grid.toRows)
private def box12132_10_gram16_run0 : Option (Grid 12) := box12132_10_gram16_run0Rows.map Grid.ofRows
private theorem box12132_10_gram16_run0_eq : (box12132_10_gram14_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371)) = box12132_10_gram16_run0 := by decide +kernel

private theorem box12132_10_gram16_run : box12132_10_gram14_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371) = box12132_10_gram16_run0 :=
  box12132_10_gram16_run0_eq

def box12132_10_gram16 : Tree 12 := .close 7 0x93a793a1a391975193a791a4a371
private theorem box12132_10_gram16_checked : box12132_10_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram16_run (by decide +kernel)

def box12132_10_gram14 : Tree 12 := .split 3 0x975191a4a173 1 10 (81055390458147) box12132_10_gram15 box12132_10_gram16
private theorem box12132_10_gram14_checked : box12132_10_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram14_run box12132_10_gram14_left_eq box12132_10_gram14_right_eq box12132_10_gram15_checked box12132_10_gram16_checked

private theorem box12132_10_gram17_run : box12132_10_gram13_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram13_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram13_right

private def box12132_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram13_right 0 0 1 10 (88868499333787) false).map Grid.toRows)
private def box12132_10_gram17_left : Option (Grid 12) := box12132_10_gram17_leftRows.map Grid.ofRows
private theorem box12132_10_gram17_left_eq : splitChild? row12132Orientation.signs box12132_10_gram13_right 0 0 1 10 (88868499333787) false = box12132_10_gram17_left := by decide +kernel

private def box12132_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram13_right 0 0 1 10 (88868499333787) true).map Grid.toRows)
private def box12132_10_gram17_right : Option (Grid 12) := box12132_10_gram17_rightRows.map Grid.ofRows
private theorem box12132_10_gram17_right_eq : splitChild? row12132Orientation.signs box12132_10_gram13_right 0 0 1 10 (88868499333787) true = box12132_10_gram17_right := by decide +kernel

private def box12132_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram17_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_10_gram18_run0 : Option (Grid 12) := box12132_10_gram18_run0Rows.map Grid.ofRows
private theorem box12132_10_gram18_run0_eq : (box12132_10_gram17_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_10_gram18_run0 := by decide +kernel

private theorem box12132_10_gram18_run : box12132_10_gram17_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_10_gram18_run0 :=
  box12132_10_gram18_run0_eq

private def box12132_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram18_run0 0 0 1 5 (-26606734484249) false).map Grid.toRows)
private def box12132_10_gram18_left : Option (Grid 12) := box12132_10_gram18_leftRows.map Grid.ofRows
private theorem box12132_10_gram18_left_eq : splitChild? row12132Orientation.signs box12132_10_gram18_run0 0 0 1 5 (-26606734484249) false = box12132_10_gram18_left := by decide +kernel

private def box12132_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram18_run0 0 0 1 5 (-26606734484249) true).map Grid.toRows)
private def box12132_10_gram18_right : Option (Grid 12) := box12132_10_gram18_rightRows.map Grid.ofRows
private theorem box12132_10_gram18_right_eq : splitChild? row12132Orientation.signs box12132_10_gram18_run0 0 0 1 5 (-26606734484249) true = box12132_10_gram18_right := by decide +kernel

private def box12132_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram18_left.bind (run row12132Orientation.signs 3 0x9751a0514051))).map Grid.toRows)
private def box12132_10_gram19_run0 : Option (Grid 12) := box12132_10_gram19_run0Rows.map Grid.ofRows
private theorem box12132_10_gram19_run0_eq : (box12132_10_gram18_left.bind (run row12132Orientation.signs 3 0x9751a0514051)) = box12132_10_gram19_run0 := by decide +kernel

private theorem box12132_10_gram19_run : box12132_10_gram18_left.bind (run row12132Orientation.signs 3 0x9751a0514051) = box12132_10_gram19_run0 :=
  box12132_10_gram19_run0_eq

private def box12132_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram19_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12132_10_gram19_left : Option (Grid 12) := box12132_10_gram19_leftRows.map Grid.ofRows
private theorem box12132_10_gram19_left_eq : splitChild? row12132Orientation.signs box12132_10_gram19_run0 0 0 3 10 (-70267208676881) false = box12132_10_gram19_left := by decide +kernel

private def box12132_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram19_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12132_10_gram19_right : Option (Grid 12) := box12132_10_gram19_rightRows.map Grid.ofRows
private theorem box12132_10_gram19_right_eq : splitChild? row12132Orientation.signs box12132_10_gram19_run0 0 0 3 10 (-70267208676881) true = box12132_10_gram19_right := by decide +kernel

private theorem box12132_10_gram20_run : box12132_10_gram19_left.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram19_left :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram19_left

private def box12132_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram19_left 0 0 1 10 (56637109099018) false).map Grid.toRows)
private def box12132_10_gram20_left : Option (Grid 12) := box12132_10_gram20_leftRows.map Grid.ofRows
private theorem box12132_10_gram20_left_eq : splitChild? row12132Orientation.signs box12132_10_gram19_left 0 0 1 10 (56637109099018) false = box12132_10_gram20_left := by decide +kernel

private def box12132_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram19_left 0 0 1 10 (56637109099018) true).map Grid.toRows)
private def box12132_10_gram20_right : Option (Grid 12) := box12132_10_gram20_rightRows.map Grid.ofRows
private theorem box12132_10_gram20_right_eq : splitChild? row12132Orientation.signs box12132_10_gram19_left 0 0 1 10 (56637109099018) true = box12132_10_gram20_right := by decide +kernel

private def box12132_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram20_left.bind (run row12132Orientation.signs 8 0x7041703171a991a791a470a140a1a031))).map Grid.toRows)
private def box12132_10_gram21_run0 : Option (Grid 12) := box12132_10_gram21_run0Rows.map Grid.ofRows
private theorem box12132_10_gram21_run0_eq : (box12132_10_gram20_left.bind (run row12132Orientation.signs 8 0x7041703171a991a791a470a140a1a031)) = box12132_10_gram21_run0 := by decide +kernel

private theorem box12132_10_gram21_run : box12132_10_gram20_left.bind (run row12132Orientation.signs 8 0x7041703171a991a791a470a140a1a031) = box12132_10_gram21_run0 :=
  box12132_10_gram21_run0_eq

def box12132_10_gram21 : Tree 12 := .close 8 0x7041703171a991a791a470a140a1a031
private theorem box12132_10_gram21_checked : box12132_10_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram21_run (by decide +kernel)

private def box12132_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram20_right.bind (run row12132Orientation.signs 11 0x97519541754171a991a7519775a491a4975475a154a1))).map Grid.toRows)
private def box12132_10_gram22_run0 : Option (Grid 12) := box12132_10_gram22_run0Rows.map Grid.ofRows
private theorem box12132_10_gram22_run0_eq : (box12132_10_gram20_right.bind (run row12132Orientation.signs 11 0x97519541754171a991a7519775a491a4975475a154a1)) = box12132_10_gram22_run0 := by decide +kernel

private theorem box12132_10_gram22_run : box12132_10_gram20_right.bind (run row12132Orientation.signs 11 0x97519541754171a991a7519775a491a4975475a154a1) = box12132_10_gram22_run0 :=
  box12132_10_gram22_run0_eq

def box12132_10_gram22 : Tree 12 := .close 11 0x97519541754171a991a7519775a491a4975475a154a1
private theorem box12132_10_gram22_checked : box12132_10_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram22_run (by decide +kernel)

def box12132_10_gram20 : Tree 12 := .split 0 0x0 1 10 (56637109099018) box12132_10_gram21 box12132_10_gram22
private theorem box12132_10_gram20_checked : box12132_10_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram20_run box12132_10_gram20_left_eq box12132_10_gram20_right_eq box12132_10_gram21_checked box12132_10_gram22_checked

private def box12132_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram19_right.bind (run row12132Orientation.signs 5 0x40314310403143104031))).map Grid.toRows)
private def box12132_10_gram23_run0 : Option (Grid 12) := box12132_10_gram23_run0Rows.map Grid.ofRows
private theorem box12132_10_gram23_run0_eq : (box12132_10_gram19_right.bind (run row12132Orientation.signs 5 0x40314310403143104031)) = box12132_10_gram23_run0 := by decide +kernel

private theorem box12132_10_gram23_run : box12132_10_gram19_right.bind (run row12132Orientation.signs 5 0x40314310403143104031) = box12132_10_gram23_run0 :=
  box12132_10_gram23_run0_eq

private def box12132_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram23_run0 0 0 1 10 (56637109099018) false).map Grid.toRows)
private def box12132_10_gram23_left : Option (Grid 12) := box12132_10_gram23_leftRows.map Grid.ofRows
private theorem box12132_10_gram23_left_eq : splitChild? row12132Orientation.signs box12132_10_gram23_run0 0 0 1 10 (56637109099018) false = box12132_10_gram23_left := by decide +kernel

private def box12132_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram23_run0 0 0 1 10 (56637109099018) true).map Grid.toRows)
private def box12132_10_gram23_right : Option (Grid 12) := box12132_10_gram23_rightRows.map Grid.ofRows
private theorem box12132_10_gram23_right_eq : splitChild? row12132Orientation.signs box12132_10_gram23_run0 0 0 1 10 (56637109099018) true = box12132_10_gram23_right := by decide +kernel

private def box12132_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram23_left.bind (run row12132Orientation.signs 6 0x10a991a790a440a1a041a031))).map Grid.toRows)
private def box12132_10_gram24_run0 : Option (Grid 12) := box12132_10_gram24_run0Rows.map Grid.ofRows
private theorem box12132_10_gram24_run0_eq : (box12132_10_gram23_left.bind (run row12132Orientation.signs 6 0x10a991a790a440a1a041a031)) = box12132_10_gram24_run0 := by decide +kernel

private theorem box12132_10_gram24_run : box12132_10_gram23_left.bind (run row12132Orientation.signs 6 0x10a991a790a440a1a041a031) = box12132_10_gram24_run0 :=
  box12132_10_gram24_run0_eq

def box12132_10_gram24 : Tree 12 := .close 6 0x10a991a790a440a1a041a031
private theorem box12132_10_gram24_checked : box12132_10_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram24_run (by decide +kernel)

private def box12132_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram23_right.bind (run row12132Orientation.signs 11 0x97519541754171a991a7519775a491a4975475a154a1))).map Grid.toRows)
private def box12132_10_gram25_run0 : Option (Grid 12) := box12132_10_gram25_run0Rows.map Grid.ofRows
private theorem box12132_10_gram25_run0_eq : (box12132_10_gram23_right.bind (run row12132Orientation.signs 11 0x97519541754171a991a7519775a491a4975475a154a1)) = box12132_10_gram25_run0 := by decide +kernel

private theorem box12132_10_gram25_run : box12132_10_gram23_right.bind (run row12132Orientation.signs 11 0x97519541754171a991a7519775a491a4975475a154a1) = box12132_10_gram25_run0 :=
  box12132_10_gram25_run0_eq

def box12132_10_gram25 : Tree 12 := .close 11 0x97519541754171a991a7519775a491a4975475a154a1
private theorem box12132_10_gram25_checked : box12132_10_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram25_run (by decide +kernel)

def box12132_10_gram23 : Tree 12 := .split 5 0x40314310403143104031 1 10 (56637109099018) box12132_10_gram24 box12132_10_gram25
private theorem box12132_10_gram23_checked : box12132_10_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram23_run box12132_10_gram23_left_eq box12132_10_gram23_right_eq box12132_10_gram24_checked box12132_10_gram25_checked

def box12132_10_gram19 : Tree 12 := .split 3 0x9751a0514051 3 10 (-70267208676881) box12132_10_gram20 box12132_10_gram23
private theorem box12132_10_gram19_checked : box12132_10_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram19_run box12132_10_gram19_left_eq box12132_10_gram19_right_eq box12132_10_gram20_checked box12132_10_gram23_checked

private def box12132_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram18_right.bind (run row12132Orientation.signs 10 0xa971975171a991a791a4a19491a7917575a19751))).map Grid.toRows)
private def box12132_10_gram26_run0 : Option (Grid 12) := box12132_10_gram26_run0Rows.map Grid.ofRows
private theorem box12132_10_gram26_run0_eq : (box12132_10_gram18_right.bind (run row12132Orientation.signs 10 0xa971975171a991a791a4a19491a7917575a19751)) = box12132_10_gram26_run0 := by decide +kernel

private theorem box12132_10_gram26_run : box12132_10_gram18_right.bind (run row12132Orientation.signs 10 0xa971975171a991a791a4a19491a7917575a19751) = box12132_10_gram26_run0 :=
  box12132_10_gram26_run0_eq

def box12132_10_gram26 : Tree 12 := .close 10 0xa971975171a991a791a4a19491a7917575a19751
private theorem box12132_10_gram26_checked : box12132_10_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram26_run (by decide +kernel)

def box12132_10_gram18 : Tree 12 := .split 1 0x91a4 1 5 (-26606734484249) box12132_10_gram19 box12132_10_gram26
private theorem box12132_10_gram18_checked : box12132_10_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram18_run box12132_10_gram18_left_eq box12132_10_gram18_right_eq box12132_10_gram19_checked box12132_10_gram26_checked

private def box12132_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram17_right.bind (run row12132Orientation.signs 9 0x97a1975171a991a4a194975191a451a4a154))).map Grid.toRows)
private def box12132_10_gram27_run0 : Option (Grid 12) := box12132_10_gram27_run0Rows.map Grid.ofRows
private theorem box12132_10_gram27_run0_eq : (box12132_10_gram17_right.bind (run row12132Orientation.signs 9 0x97a1975171a991a4a194975191a451a4a154)) = box12132_10_gram27_run0 := by decide +kernel

private theorem box12132_10_gram27_run : box12132_10_gram17_right.bind (run row12132Orientation.signs 9 0x97a1975171a991a4a194975191a451a4a154) = box12132_10_gram27_run0 :=
  box12132_10_gram27_run0_eq

def box12132_10_gram27 : Tree 12 := .close 9 0x97a1975171a991a4a194975191a451a4a154
private theorem box12132_10_gram27_checked : box12132_10_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram27_run (by decide +kernel)

def box12132_10_gram17 : Tree 12 := .split 0 0x0 1 10 (88868499333787) box12132_10_gram18 box12132_10_gram27
private theorem box12132_10_gram17_checked : box12132_10_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram17_run box12132_10_gram17_left_eq box12132_10_gram17_right_eq box12132_10_gram18_checked box12132_10_gram27_checked

def box12132_10_gram13 : Tree 12 := .split 0 0x0 3 10 (-116128698489512) box12132_10_gram14 box12132_10_gram17
private theorem box12132_10_gram13_checked : box12132_10_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram13_run box12132_10_gram13_left_eq box12132_10_gram13_right_eq box12132_10_gram14_checked box12132_10_gram17_checked

def box12132_10_gram1 : Tree 12 := .split 0 0x0 1 5 (-73498417004053) box12132_10_gram2 box12132_10_gram13
private theorem box12132_10_gram1_checked : box12132_10_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram1_run box12132_10_gram1_left_eq box12132_10_gram1_right_eq box12132_10_gram2_checked box12132_10_gram13_checked

private theorem box12132_10_gram28_run : box12132_10_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram0_right

private def box12132_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram0_right 0 0 1 5 (114068313075165) false).map Grid.toRows)
private def box12132_10_gram28_left : Option (Grid 12) := box12132_10_gram28_leftRows.map Grid.ofRows
private theorem box12132_10_gram28_left_eq : splitChild? row12132Orientation.signs box12132_10_gram0_right 0 0 1 5 (114068313075165) false = box12132_10_gram28_left := by decide +kernel

private def box12132_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram0_right 0 0 1 5 (114068313075165) true).map Grid.toRows)
private def box12132_10_gram28_right : Option (Grid 12) := box12132_10_gram28_rightRows.map Grid.ofRows
private theorem box12132_10_gram28_right_eq : splitChild? row12132Orientation.signs box12132_10_gram0_right 0 0 1 5 (114068313075165) true = box12132_10_gram28_right := by decide +kernel

private theorem box12132_10_gram29_run : box12132_10_gram28_left.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram28_left :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram28_left

private def box12132_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram28_left 0 0 3 10 (-116128698489512) false).map Grid.toRows)
private def box12132_10_gram29_left : Option (Grid 12) := box12132_10_gram29_leftRows.map Grid.ofRows
private theorem box12132_10_gram29_left_eq : splitChild? row12132Orientation.signs box12132_10_gram28_left 0 0 3 10 (-116128698489512) false = box12132_10_gram29_left := by decide +kernel

private def box12132_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram28_left 0 0 3 10 (-116128698489512) true).map Grid.toRows)
private def box12132_10_gram29_right : Option (Grid 12) := box12132_10_gram29_rightRows.map Grid.ofRows
private theorem box12132_10_gram29_right_eq : splitChild? row12132Orientation.signs box12132_10_gram28_left 0 0 3 10 (-116128698489512) true = box12132_10_gram29_right := by decide +kernel

private def box12132_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram29_left.bind (run row12132Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12132_10_gram30_run0 : Option (Grid 12) := box12132_10_gram30_run0Rows.map Grid.ofRows
private theorem box12132_10_gram30_run0_eq : (box12132_10_gram29_left.bind (run row12132Orientation.signs 1 0xa173)) = box12132_10_gram30_run0 := by decide +kernel

private theorem box12132_10_gram30_run : box12132_10_gram29_left.bind (run row12132Orientation.signs 1 0xa173) = box12132_10_gram30_run0 :=
  box12132_10_gram30_run0_eq

private def box12132_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram30_run0 0 0 1 10 (81055390458147) false).map Grid.toRows)
private def box12132_10_gram30_left : Option (Grid 12) := box12132_10_gram30_leftRows.map Grid.ofRows
private theorem box12132_10_gram30_left_eq : splitChild? row12132Orientation.signs box12132_10_gram30_run0 0 0 1 10 (81055390458147) false = box12132_10_gram30_left := by decide +kernel

private def box12132_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram30_run0 0 0 1 10 (81055390458147) true).map Grid.toRows)
private def box12132_10_gram30_right : Option (Grid 12) := box12132_10_gram30_rightRows.map Grid.ofRows
private theorem box12132_10_gram30_right_eq : splitChild? row12132Orientation.signs box12132_10_gram30_run0 0 0 1 10 (81055390458147) true = box12132_10_gram30_right := by decide +kernel

private def box12132_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram30_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_10_gram31_run0 : Option (Grid 12) := box12132_10_gram31_run0Rows.map Grid.ofRows
private theorem box12132_10_gram31_run0_eq : (box12132_10_gram30_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_10_gram31_run0 := by decide +kernel

private theorem box12132_10_gram31_run : box12132_10_gram30_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_10_gram31_run0 :=
  box12132_10_gram31_run0_eq

private def box12132_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram31_run0 0 0 1 5 (67176630555360) false).map Grid.toRows)
private def box12132_10_gram31_left : Option (Grid 12) := box12132_10_gram31_leftRows.map Grid.ofRows
private theorem box12132_10_gram31_left_eq : splitChild? row12132Orientation.signs box12132_10_gram31_run0 0 0 1 5 (67176630555360) false = box12132_10_gram31_left := by decide +kernel

private def box12132_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram31_run0 0 0 1 5 (67176630555360) true).map Grid.toRows)
private def box12132_10_gram31_right : Option (Grid 12) := box12132_10_gram31_rightRows.map Grid.ofRows
private theorem box12132_10_gram31_right_eq : splitChild? row12132Orientation.signs box12132_10_gram31_run0 0 0 1 5 (67176630555360) true = box12132_10_gram31_right := by decide +kernel

private def box12132_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram31_left.bind (run row12132Orientation.signs 1 0x9751))).map Grid.toRows)
private def box12132_10_gram32_run0 : Option (Grid 12) := box12132_10_gram32_run0Rows.map Grid.ofRows
private theorem box12132_10_gram32_run0_eq : (box12132_10_gram31_left.bind (run row12132Orientation.signs 1 0x9751)) = box12132_10_gram32_run0 := by decide +kernel

private theorem box12132_10_gram32_run : box12132_10_gram31_left.bind (run row12132Orientation.signs 1 0x9751) = box12132_10_gram32_run0 :=
  box12132_10_gram32_run0_eq

private def box12132_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram32_run0 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box12132_10_gram32_left : Option (Grid 12) := box12132_10_gram32_leftRows.map Grid.ofRows
private theorem box12132_10_gram32_left_eq : splitChild? row12132Orientation.signs box12132_10_gram32_run0 0 0 3 10 (-161990188302143) false = box12132_10_gram32_left := by decide +kernel

private def box12132_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram32_run0 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box12132_10_gram32_right : Option (Grid 12) := box12132_10_gram32_rightRows.map Grid.ofRows
private theorem box12132_10_gram32_right_eq : splitChild? row12132Orientation.signs box12132_10_gram32_run0 0 0 3 10 (-161990188302143) true = box12132_10_gram32_right := by decide +kernel

private def box12132_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram32_left.bind (run row12132Orientation.signs 8 0x91a7719591a4a19475a1974191a7a173))).map Grid.toRows)
private def box12132_10_gram33_run0 : Option (Grid 12) := box12132_10_gram33_run0Rows.map Grid.ofRows
private theorem box12132_10_gram33_run0_eq : (box12132_10_gram32_left.bind (run row12132Orientation.signs 8 0x91a7719591a4a19475a1974191a7a173)) = box12132_10_gram33_run0 := by decide +kernel

private theorem box12132_10_gram33_run : box12132_10_gram32_left.bind (run row12132Orientation.signs 8 0x91a7719591a4a19475a1974191a7a173) = box12132_10_gram33_run0 :=
  box12132_10_gram33_run0_eq

def box12132_10_gram33 : Tree 12 := .close 8 0x91a7719591a4a19475a1974191a7a173
private theorem box12132_10_gram33_checked : box12132_10_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram33_run (by decide +kernel)

private theorem box12132_10_gram34_run : box12132_10_gram32_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram32_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram32_right

private def box12132_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram32_right 0 0 1 10 (52730554661198) false).map Grid.toRows)
private def box12132_10_gram34_left : Option (Grid 12) := box12132_10_gram34_leftRows.map Grid.ofRows
private theorem box12132_10_gram34_left_eq : splitChild? row12132Orientation.signs box12132_10_gram32_right 0 0 1 10 (52730554661198) false = box12132_10_gram34_left := by decide +kernel

private def box12132_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram32_right 0 0 1 10 (52730554661198) true).map Grid.toRows)
private def box12132_10_gram34_right : Option (Grid 12) := box12132_10_gram34_rightRows.map Grid.ofRows
private theorem box12132_10_gram34_right_eq : splitChild? row12132Orientation.signs box12132_10_gram32_right 0 0 1 10 (52730554661198) true = box12132_10_gram34_right := by decide +kernel

private def box12132_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram34_left.bind (run row12132Orientation.signs 8 0xa1977195917591a4517497a175a154a1))).map Grid.toRows)
private def box12132_10_gram35_run0 : Option (Grid 12) := box12132_10_gram35_run0Rows.map Grid.ofRows
private theorem box12132_10_gram35_run0_eq : (box12132_10_gram34_left.bind (run row12132Orientation.signs 8 0xa1977195917591a4517497a175a154a1)) = box12132_10_gram35_run0 := by decide +kernel

private theorem box12132_10_gram35_run : box12132_10_gram34_left.bind (run row12132Orientation.signs 8 0xa1977195917591a4517497a175a154a1) = box12132_10_gram35_run0 :=
  box12132_10_gram35_run0_eq

def box12132_10_gram35 : Tree 12 := .close 8 0xa1977195917591a4517497a175a154a1
private theorem box12132_10_gram35_checked : box12132_10_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram35_run (by decide +kernel)

private def box12132_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram34_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_10_gram36_run0 : Option (Grid 12) := box12132_10_gram36_run0Rows.map Grid.ofRows
private theorem box12132_10_gram36_run0_eq : (box12132_10_gram34_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_10_gram36_run0 := by decide +kernel

private theorem box12132_10_gram36_run : box12132_10_gram34_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_10_gram36_run0 :=
  box12132_10_gram36_run0_eq

def box12132_10_gram36 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_10_gram36_checked : box12132_10_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram36_run (by decide +kernel)

def box12132_10_gram34 : Tree 12 := .split 0 0x0 1 10 (52730554661198) box12132_10_gram35 box12132_10_gram36
private theorem box12132_10_gram34_checked : box12132_10_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram34_run box12132_10_gram34_left_eq box12132_10_gram34_right_eq box12132_10_gram35_checked box12132_10_gram36_checked

def box12132_10_gram32 : Tree 12 := .split 1 0x9751 3 10 (-161990188302143) box12132_10_gram33 box12132_10_gram34
private theorem box12132_10_gram32_checked : box12132_10_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram32_run box12132_10_gram32_left_eq box12132_10_gram32_right_eq box12132_10_gram33_checked box12132_10_gram34_checked

private theorem box12132_10_gram37_run : box12132_10_gram31_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram31_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram31_right

private def box12132_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram31_right 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box12132_10_gram37_left : Option (Grid 12) := box12132_10_gram37_leftRows.map Grid.ofRows
private theorem box12132_10_gram37_left_eq : splitChild? row12132Orientation.signs box12132_10_gram31_right 0 0 3 10 (-161990188302143) false = box12132_10_gram37_left := by decide +kernel

private def box12132_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram31_right 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box12132_10_gram37_right : Option (Grid 12) := box12132_10_gram37_rightRows.map Grid.ofRows
private theorem box12132_10_gram37_right_eq : splitChild? row12132Orientation.signs box12132_10_gram31_right 0 0 3 10 (-161990188302143) true = box12132_10_gram37_right := by decide +kernel

private def box12132_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram37_left.bind (run row12132Orientation.signs 9 0x75a3531053a750a254a1a251a03191a4a173))).map Grid.toRows)
private def box12132_10_gram38_run0 : Option (Grid 12) := box12132_10_gram38_run0Rows.map Grid.ofRows
private theorem box12132_10_gram38_run0_eq : (box12132_10_gram37_left.bind (run row12132Orientation.signs 9 0x75a3531053a750a254a1a251a03191a4a173)) = box12132_10_gram38_run0 := by decide +kernel

private theorem box12132_10_gram38_run : box12132_10_gram37_left.bind (run row12132Orientation.signs 9 0x75a3531053a750a254a1a251a03191a4a173) = box12132_10_gram38_run0 :=
  box12132_10_gram38_run0_eq

private def box12132_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram38_run0 0 0 1 5 (90622471815262) false).map Grid.toRows)
private def box12132_10_gram38_left : Option (Grid 12) := box12132_10_gram38_leftRows.map Grid.ofRows
private theorem box12132_10_gram38_left_eq : splitChild? row12132Orientation.signs box12132_10_gram38_run0 0 0 1 5 (90622471815262) false = box12132_10_gram38_left := by decide +kernel

private def box12132_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram38_run0 0 0 1 5 (90622471815262) true).map Grid.toRows)
private def box12132_10_gram38_right : Option (Grid 12) := box12132_10_gram38_rightRows.map Grid.ofRows
private theorem box12132_10_gram38_right_eq : splitChild? row12132Orientation.signs box12132_10_gram38_run0 0 0 1 5 (90622471815262) true = box12132_10_gram38_right := by decide +kernel

private def box12132_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram38_left.bind (run row12132Orientation.signs 10 0xa954957154717451754171a991a797a5517475a1))).map Grid.toRows)
private def box12132_10_gram39_run0 : Option (Grid 12) := box12132_10_gram39_run0Rows.map Grid.ofRows
private theorem box12132_10_gram39_run0_eq : (box12132_10_gram38_left.bind (run row12132Orientation.signs 10 0xa954957154717451754171a991a797a5517475a1)) = box12132_10_gram39_run0 := by decide +kernel

private theorem box12132_10_gram39_run : box12132_10_gram38_left.bind (run row12132Orientation.signs 10 0xa954957154717451754171a991a797a5517475a1) = box12132_10_gram39_run0 :=
  box12132_10_gram39_run0_eq

def box12132_10_gram39 : Tree 12 := .close 10 0xa954957154717451754171a991a797a5517475a1
private theorem box12132_10_gram39_checked : box12132_10_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram39_run (by decide +kernel)

private def box12132_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram38_right.bind (run row12132Orientation.signs 4 0x53a775a375415310))).map Grid.toRows)
private def box12132_10_gram40_run0 : Option (Grid 12) := box12132_10_gram40_run0Rows.map Grid.ofRows
private theorem box12132_10_gram40_run0_eq : (box12132_10_gram38_right.bind (run row12132Orientation.signs 4 0x53a775a375415310)) = box12132_10_gram40_run0 := by decide +kernel

private theorem box12132_10_gram40_run : box12132_10_gram38_right.bind (run row12132Orientation.signs 4 0x53a775a375415310) = box12132_10_gram40_run0 :=
  box12132_10_gram40_run0_eq

def box12132_10_gram40 : Tree 12 := .close 4 0x53a775a375415310
private theorem box12132_10_gram40_checked : box12132_10_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram40_run (by decide +kernel)

def box12132_10_gram38 : Tree 12 := .split 9 0x75a3531053a750a254a1a251a03191a4a173 1 5 (90622471815262) box12132_10_gram39 box12132_10_gram40
private theorem box12132_10_gram38_checked : box12132_10_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram38_run box12132_10_gram38_left_eq box12132_10_gram38_right_eq box12132_10_gram39_checked box12132_10_gram40_checked

private theorem box12132_10_gram41_run : box12132_10_gram37_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram37_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram37_right

private def box12132_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram37_right 0 0 1 10 (52730554661198) false).map Grid.toRows)
private def box12132_10_gram41_left : Option (Grid 12) := box12132_10_gram41_leftRows.map Grid.ofRows
private theorem box12132_10_gram41_left_eq : splitChild? row12132Orientation.signs box12132_10_gram37_right 0 0 1 10 (52730554661198) false = box12132_10_gram41_left := by decide +kernel

private def box12132_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram37_right 0 0 1 10 (52730554661198) true).map Grid.toRows)
private def box12132_10_gram41_right : Option (Grid 12) := box12132_10_gram41_rightRows.map Grid.ofRows
private theorem box12132_10_gram41_right_eq : splitChild? row12132Orientation.signs box12132_10_gram37_right 0 0 1 10 (52730554661198) true = box12132_10_gram41_right := by decide +kernel

private def box12132_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram41_left.bind (run row12132Orientation.signs 11 0x71a991a797a575a175a353212130321021a591a4a251))).map Grid.toRows)
private def box12132_10_gram42_run0 : Option (Grid 12) := box12132_10_gram42_run0Rows.map Grid.ofRows
private theorem box12132_10_gram42_run0_eq : (box12132_10_gram41_left.bind (run row12132Orientation.signs 11 0x71a991a797a575a175a353212130321021a591a4a251)) = box12132_10_gram42_run0 := by decide +kernel

private theorem box12132_10_gram42_run : box12132_10_gram41_left.bind (run row12132Orientation.signs 11 0x71a991a797a575a175a353212130321021a591a4a251) = box12132_10_gram42_run0 :=
  box12132_10_gram42_run0_eq

def box12132_10_gram42 : Tree 12 := .close 11 0x71a991a797a575a175a353212130321021a591a4a251
private theorem box12132_10_gram42_checked : box12132_10_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram42_run (by decide +kernel)

private def box12132_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram41_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_10_gram43_run0 : Option (Grid 12) := box12132_10_gram43_run0Rows.map Grid.ofRows
private theorem box12132_10_gram43_run0_eq : (box12132_10_gram41_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_10_gram43_run0 := by decide +kernel

private theorem box12132_10_gram43_run : box12132_10_gram41_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_10_gram43_run0 :=
  box12132_10_gram43_run0_eq

def box12132_10_gram43 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_10_gram43_checked : box12132_10_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram43_run (by decide +kernel)

def box12132_10_gram41 : Tree 12 := .split 0 0x0 1 10 (52730554661198) box12132_10_gram42 box12132_10_gram43
private theorem box12132_10_gram41_checked : box12132_10_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram41_run box12132_10_gram41_left_eq box12132_10_gram41_right_eq box12132_10_gram42_checked box12132_10_gram43_checked

def box12132_10_gram37 : Tree 12 := .split 0 0x0 3 10 (-161990188302143) box12132_10_gram38 box12132_10_gram41
private theorem box12132_10_gram37_checked : box12132_10_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram37_run box12132_10_gram37_left_eq box12132_10_gram37_right_eq box12132_10_gram38_checked box12132_10_gram41_checked

def box12132_10_gram31 : Tree 12 := .split 1 0x91a4 1 5 (67176630555360) box12132_10_gram32 box12132_10_gram37
private theorem box12132_10_gram31_checked : box12132_10_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram31_run box12132_10_gram31_left_eq box12132_10_gram31_right_eq box12132_10_gram32_checked box12132_10_gram37_checked

private def box12132_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram30_right.bind (run row12132Orientation.signs 11 0xa1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3))).map Grid.toRows)
private def box12132_10_gram44_run0 : Option (Grid 12) := box12132_10_gram44_run0Rows.map Grid.ofRows
private theorem box12132_10_gram44_run0_eq : (box12132_10_gram30_right.bind (run row12132Orientation.signs 11 0xa1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3)) = box12132_10_gram44_run0 := by decide +kernel

private theorem box12132_10_gram44_run : box12132_10_gram30_right.bind (run row12132Orientation.signs 11 0xa1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3) = box12132_10_gram44_run0 :=
  box12132_10_gram44_run0_eq

def box12132_10_gram44 : Tree 12 := .close 11 0xa1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3
private theorem box12132_10_gram44_checked : box12132_10_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram44_run (by decide +kernel)

def box12132_10_gram30 : Tree 12 := .split 1 0xa173 1 10 (81055390458147) box12132_10_gram31 box12132_10_gram44
private theorem box12132_10_gram30_checked : box12132_10_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram30_run box12132_10_gram30_left_eq box12132_10_gram30_right_eq box12132_10_gram31_checked box12132_10_gram44_checked

private theorem box12132_10_gram45_run : box12132_10_gram29_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram29_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram29_right

private def box12132_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram29_right 0 0 1 10 (89150401939056) false).map Grid.toRows)
private def box12132_10_gram45_left : Option (Grid 12) := box12132_10_gram45_leftRows.map Grid.ofRows
private theorem box12132_10_gram45_left_eq : splitChild? row12132Orientation.signs box12132_10_gram29_right 0 0 1 10 (89150401939056) false = box12132_10_gram45_left := by decide +kernel

private def box12132_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram29_right 0 0 1 10 (89150401939056) true).map Grid.toRows)
private def box12132_10_gram45_right : Option (Grid 12) := box12132_10_gram45_rightRows.map Grid.ofRows
private theorem box12132_10_gram45_right_eq : splitChild? row12132Orientation.signs box12132_10_gram29_right 0 0 1 10 (89150401939056) true = box12132_10_gram45_right := by decide +kernel

private theorem box12132_10_gram46_run : box12132_10_gram45_left.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram45_left :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram45_left

private def box12132_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram45_left 0 0 1 5 (67176630555360) false).map Grid.toRows)
private def box12132_10_gram46_left : Option (Grid 12) := box12132_10_gram46_leftRows.map Grid.ofRows
private theorem box12132_10_gram46_left_eq : splitChild? row12132Orientation.signs box12132_10_gram45_left 0 0 1 5 (67176630555360) false = box12132_10_gram46_left := by decide +kernel

private def box12132_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram45_left 0 0 1 5 (67176630555360) true).map Grid.toRows)
private def box12132_10_gram46_right : Option (Grid 12) := box12132_10_gram46_rightRows.map Grid.ofRows
private theorem box12132_10_gram46_right_eq : splitChild? row12132Orientation.signs box12132_10_gram45_left 0 0 1 5 (67176630555360) true = box12132_10_gram46_right := by decide +kernel

private theorem box12132_10_gram47_run : box12132_10_gram46_left.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram46_left :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram46_left

private def box12132_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram46_left 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12132_10_gram47_left : Option (Grid 12) := box12132_10_gram47_leftRows.map Grid.ofRows
private theorem box12132_10_gram47_left_eq : splitChild? row12132Orientation.signs box12132_10_gram46_left 0 0 3 10 (-70267208676881) false = box12132_10_gram47_left := by decide +kernel

private def box12132_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram46_left 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12132_10_gram47_right : Option (Grid 12) := box12132_10_gram47_rightRows.map Grid.ofRows
private theorem box12132_10_gram47_right_eq : splitChild? row12132Orientation.signs box12132_10_gram46_left 0 0 3 10 (-70267208676881) true = box12132_10_gram47_right := by decide +kernel

private theorem box12132_10_gram48_run : box12132_10_gram47_left.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram47_left :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram47_left

private def box12132_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram47_left 0 0 1 10 (56778060401653) false).map Grid.toRows)
private def box12132_10_gram48_left : Option (Grid 12) := box12132_10_gram48_leftRows.map Grid.ofRows
private theorem box12132_10_gram48_left_eq : splitChild? row12132Orientation.signs box12132_10_gram47_left 0 0 1 10 (56778060401653) false = box12132_10_gram48_left := by decide +kernel

private def box12132_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram47_left 0 0 1 10 (56778060401653) true).map Grid.toRows)
private def box12132_10_gram48_right : Option (Grid 12) := box12132_10_gram48_rightRows.map Grid.ofRows
private theorem box12132_10_gram48_right_eq : splitChild? row12132Orientation.signs box12132_10_gram47_left 0 0 1 10 (56778060401653) true = box12132_10_gram48_right := by decide +kernel

private def box12132_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram48_left.bind (run row12132Orientation.signs 6 0x71a991a797a5719591a475a1))).map Grid.toRows)
private def box12132_10_gram49_run0 : Option (Grid 12) := box12132_10_gram49_run0Rows.map Grid.ofRows
private theorem box12132_10_gram49_run0_eq : (box12132_10_gram48_left.bind (run row12132Orientation.signs 6 0x71a991a797a5719591a475a1)) = box12132_10_gram49_run0 := by decide +kernel

private theorem box12132_10_gram49_run : box12132_10_gram48_left.bind (run row12132Orientation.signs 6 0x71a991a797a5719591a475a1) = box12132_10_gram49_run0 :=
  box12132_10_gram49_run0_eq

def box12132_10_gram49 : Tree 12 := .close 6 0x71a991a797a5719591a475a1
private theorem box12132_10_gram49_checked : box12132_10_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram49_run (by decide +kernel)

private def box12132_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram48_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_10_gram50_run0 : Option (Grid 12) := box12132_10_gram50_run0Rows.map Grid.ofRows
private theorem box12132_10_gram50_run0_eq : (box12132_10_gram48_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_10_gram50_run0 := by decide +kernel

private theorem box12132_10_gram50_run : box12132_10_gram48_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_10_gram50_run0 :=
  box12132_10_gram50_run0_eq

def box12132_10_gram50 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_10_gram50_checked : box12132_10_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram50_run (by decide +kernel)

def box12132_10_gram48 : Tree 12 := .split 0 0x0 1 10 (56778060401653) box12132_10_gram49 box12132_10_gram50
private theorem box12132_10_gram48_checked : box12132_10_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram48_run box12132_10_gram48_left_eq box12132_10_gram48_right_eq box12132_10_gram49_checked box12132_10_gram50_checked

private theorem box12132_10_gram51_run : box12132_10_gram47_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram47_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram47_right

private def box12132_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram47_right 0 0 1 10 (56778060401653) false).map Grid.toRows)
private def box12132_10_gram51_left : Option (Grid 12) := box12132_10_gram51_leftRows.map Grid.ofRows
private theorem box12132_10_gram51_left_eq : splitChild? row12132Orientation.signs box12132_10_gram47_right 0 0 1 10 (56778060401653) false = box12132_10_gram51_left := by decide +kernel

private def box12132_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram47_right 0 0 1 10 (56778060401653) true).map Grid.toRows)
private def box12132_10_gram51_right : Option (Grid 12) := box12132_10_gram51_rightRows.map Grid.ofRows
private theorem box12132_10_gram51_right_eq : splitChild? row12132Orientation.signs box12132_10_gram47_right 0 0 1 10 (56778060401653) true = box12132_10_gram51_right := by decide +kernel

private def box12132_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram51_left.bind (run row12132Orientation.signs 6 0x75a353a275a153a132a1a251))).map Grid.toRows)
private def box12132_10_gram52_run0 : Option (Grid 12) := box12132_10_gram52_run0Rows.map Grid.ofRows
private theorem box12132_10_gram52_run0_eq : (box12132_10_gram51_left.bind (run row12132Orientation.signs 6 0x75a353a275a153a132a1a251)) = box12132_10_gram52_run0 := by decide +kernel

private theorem box12132_10_gram52_run : box12132_10_gram51_left.bind (run row12132Orientation.signs 6 0x75a353a275a153a132a1a251) = box12132_10_gram52_run0 :=
  box12132_10_gram52_run0_eq

def box12132_10_gram52 : Tree 12 := .close 6 0x75a353a275a153a132a1a251
private theorem box12132_10_gram52_checked : box12132_10_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram52_run (by decide +kernel)

private def box12132_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram51_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_10_gram53_run0 : Option (Grid 12) := box12132_10_gram53_run0Rows.map Grid.ofRows
private theorem box12132_10_gram53_run0_eq : (box12132_10_gram51_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_10_gram53_run0 := by decide +kernel

private theorem box12132_10_gram53_run : box12132_10_gram51_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_10_gram53_run0 :=
  box12132_10_gram53_run0_eq

def box12132_10_gram53 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_10_gram53_checked : box12132_10_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram53_run (by decide +kernel)

def box12132_10_gram51 : Tree 12 := .split 0 0x0 1 10 (56778060401653) box12132_10_gram52 box12132_10_gram53
private theorem box12132_10_gram51_checked : box12132_10_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram47_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram51_run box12132_10_gram51_left_eq box12132_10_gram51_right_eq box12132_10_gram52_checked box12132_10_gram53_checked

def box12132_10_gram47 : Tree 12 := .split 0 0x0 3 10 (-70267208676881) box12132_10_gram48 box12132_10_gram51
private theorem box12132_10_gram47_checked : box12132_10_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram47_run box12132_10_gram47_left_eq box12132_10_gram47_right_eq box12132_10_gram48_checked box12132_10_gram51_checked

private theorem box12132_10_gram54_run : box12132_10_gram46_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram46_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram46_right

private def box12132_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram46_right 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12132_10_gram54_left : Option (Grid 12) := box12132_10_gram54_leftRows.map Grid.ofRows
private theorem box12132_10_gram54_left_eq : splitChild? row12132Orientation.signs box12132_10_gram46_right 0 0 3 10 (-70267208676881) false = box12132_10_gram54_left := by decide +kernel

private def box12132_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram46_right 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12132_10_gram54_right : Option (Grid 12) := box12132_10_gram54_rightRows.map Grid.ofRows
private theorem box12132_10_gram54_right_eq : splitChild? row12132Orientation.signs box12132_10_gram46_right 0 0 3 10 (-70267208676881) true = box12132_10_gram54_right := by decide +kernel

private theorem box12132_10_gram55_run : box12132_10_gram54_left.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram54_left :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram54_left

private def box12132_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram54_left 0 0 1 10 (56778060401653) false).map Grid.toRows)
private def box12132_10_gram55_left : Option (Grid 12) := box12132_10_gram55_leftRows.map Grid.ofRows
private theorem box12132_10_gram55_left_eq : splitChild? row12132Orientation.signs box12132_10_gram54_left 0 0 1 10 (56778060401653) false = box12132_10_gram55_left := by decide +kernel

private def box12132_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram54_left 0 0 1 10 (56778060401653) true).map Grid.toRows)
private def box12132_10_gram55_right : Option (Grid 12) := box12132_10_gram55_rightRows.map Grid.ofRows
private theorem box12132_10_gram55_right_eq : splitChild? row12132Orientation.signs box12132_10_gram54_left 0 0 1 10 (56778060401653) true = box12132_10_gram55_right := by decide +kernel

private def box12132_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram55_left.bind (run row12132Orientation.signs 9 0x21a521a332a1a251a2312130321021a5a251))).map Grid.toRows)
private def box12132_10_gram56_run0 : Option (Grid 12) := box12132_10_gram56_run0Rows.map Grid.ofRows
private theorem box12132_10_gram56_run0_eq : (box12132_10_gram55_left.bind (run row12132Orientation.signs 9 0x21a521a332a1a251a2312130321021a5a251)) = box12132_10_gram56_run0 := by decide +kernel

private theorem box12132_10_gram56_run : box12132_10_gram55_left.bind (run row12132Orientation.signs 9 0x21a521a332a1a251a2312130321021a5a251) = box12132_10_gram56_run0 :=
  box12132_10_gram56_run0_eq

def box12132_10_gram56 : Tree 12 := .close 9 0x21a521a332a1a251a2312130321021a5a251
private theorem box12132_10_gram56_checked : box12132_10_gram56.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram56_run (by decide +kernel)

private def box12132_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram55_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_10_gram57_run0 : Option (Grid 12) := box12132_10_gram57_run0Rows.map Grid.ofRows
private theorem box12132_10_gram57_run0_eq : (box12132_10_gram55_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_10_gram57_run0 := by decide +kernel

private theorem box12132_10_gram57_run : box12132_10_gram55_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_10_gram57_run0 :=
  box12132_10_gram57_run0_eq

def box12132_10_gram57 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_10_gram57_checked : box12132_10_gram57.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram57_run (by decide +kernel)

def box12132_10_gram55 : Tree 12 := .split 0 0x0 1 10 (56778060401653) box12132_10_gram56 box12132_10_gram57
private theorem box12132_10_gram55_checked : box12132_10_gram55.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram55_run box12132_10_gram55_left_eq box12132_10_gram55_right_eq box12132_10_gram56_checked box12132_10_gram57_checked

private theorem box12132_10_gram58_run : box12132_10_gram54_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram54_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram54_right

private def box12132_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram54_right 0 0 1 10 (56778060401653) false).map Grid.toRows)
private def box12132_10_gram58_left : Option (Grid 12) := box12132_10_gram58_leftRows.map Grid.ofRows
private theorem box12132_10_gram58_left_eq : splitChild? row12132Orientation.signs box12132_10_gram54_right 0 0 1 10 (56778060401653) false = box12132_10_gram58_left := by decide +kernel

private def box12132_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram54_right 0 0 1 10 (56778060401653) true).map Grid.toRows)
private def box12132_10_gram58_right : Option (Grid 12) := box12132_10_gram58_rightRows.map Grid.ofRows
private theorem box12132_10_gram58_right_eq : splitChild? row12132Orientation.signs box12132_10_gram54_right 0 0 1 10 (56778060401653) true = box12132_10_gram58_right := by decide +kernel

private def box12132_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram58_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251))).map Grid.toRows)
private def box12132_10_gram59_run0 : Option (Grid 12) := box12132_10_gram59_run0Rows.map Grid.ofRows
private theorem box12132_10_gram59_run0_eq : (box12132_10_gram58_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251)) = box12132_10_gram59_run0 := by decide +kernel

private theorem box12132_10_gram59_run : box12132_10_gram58_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251) = box12132_10_gram59_run0 :=
  box12132_10_gram59_run0_eq

def box12132_10_gram59 : Tree 12 := .close 5 0x321021a521a332a1a251
private theorem box12132_10_gram59_checked : box12132_10_gram59.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram59_run (by decide +kernel)

private def box12132_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram58_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_10_gram60_run0 : Option (Grid 12) := box12132_10_gram60_run0Rows.map Grid.ofRows
private theorem box12132_10_gram60_run0_eq : (box12132_10_gram58_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_10_gram60_run0 := by decide +kernel

private theorem box12132_10_gram60_run : box12132_10_gram58_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_10_gram60_run0 :=
  box12132_10_gram60_run0_eq

def box12132_10_gram60 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_10_gram60_checked : box12132_10_gram60.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram60_run (by decide +kernel)

def box12132_10_gram58 : Tree 12 := .split 0 0x0 1 10 (56778060401653) box12132_10_gram59 box12132_10_gram60
private theorem box12132_10_gram58_checked : box12132_10_gram58.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram58_run box12132_10_gram58_left_eq box12132_10_gram58_right_eq box12132_10_gram59_checked box12132_10_gram60_checked

def box12132_10_gram54 : Tree 12 := .split 0 0x0 3 10 (-70267208676881) box12132_10_gram55 box12132_10_gram58
private theorem box12132_10_gram54_checked : box12132_10_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram54_run box12132_10_gram54_left_eq box12132_10_gram54_right_eq box12132_10_gram55_checked box12132_10_gram58_checked

def box12132_10_gram46 : Tree 12 := .split 0 0x0 1 5 (67176630555360) box12132_10_gram47 box12132_10_gram54
private theorem box12132_10_gram46_checked : box12132_10_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram46_run box12132_10_gram46_left_eq box12132_10_gram46_right_eq box12132_10_gram47_checked box12132_10_gram54_checked

private def box12132_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram45_right.bind (run row12132Orientation.signs 7 0x7052759197a1a19491a4a19491a4))).map Grid.toRows)
private def box12132_10_gram61_run0 : Option (Grid 12) := box12132_10_gram61_run0Rows.map Grid.ofRows
private theorem box12132_10_gram61_run0_eq : (box12132_10_gram45_right.bind (run row12132Orientation.signs 7 0x7052759197a1a19491a4a19491a4)) = box12132_10_gram61_run0 := by decide +kernel

private theorem box12132_10_gram61_run : box12132_10_gram45_right.bind (run row12132Orientation.signs 7 0x7052759197a1a19491a4a19491a4) = box12132_10_gram61_run0 :=
  box12132_10_gram61_run0_eq

def box12132_10_gram61 : Tree 12 := .close 7 0x7052759197a1a19491a4a19491a4
private theorem box12132_10_gram61_checked : box12132_10_gram61.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram61_run (by decide +kernel)

def box12132_10_gram45 : Tree 12 := .split 0 0x0 1 10 (89150401939056) box12132_10_gram46 box12132_10_gram61
private theorem box12132_10_gram45_checked : box12132_10_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram45_run box12132_10_gram45_left_eq box12132_10_gram45_right_eq box12132_10_gram46_checked box12132_10_gram61_checked

def box12132_10_gram29 : Tree 12 := .split 0 0x0 3 10 (-116128698489512) box12132_10_gram30 box12132_10_gram45
private theorem box12132_10_gram29_checked : box12132_10_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram29_run box12132_10_gram29_left_eq box12132_10_gram29_right_eq box12132_10_gram30_checked box12132_10_gram45_checked

private def box12132_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram28_right.bind (run row12132Orientation.signs 3 0x213032102153))).map Grid.toRows)
private def box12132_10_gram62_run0 : Option (Grid 12) := box12132_10_gram62_run0Rows.map Grid.ofRows
private theorem box12132_10_gram62_run0_eq : (box12132_10_gram28_right.bind (run row12132Orientation.signs 3 0x213032102153)) = box12132_10_gram62_run0 := by decide +kernel

private theorem box12132_10_gram62_run : box12132_10_gram28_right.bind (run row12132Orientation.signs 3 0x213032102153) = box12132_10_gram62_run0 :=
  box12132_10_gram62_run0_eq

private def box12132_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram62_run0 0 0 3 10 (-116128698489512) false).map Grid.toRows)
private def box12132_10_gram62_left : Option (Grid 12) := box12132_10_gram62_leftRows.map Grid.ofRows
private theorem box12132_10_gram62_left_eq : splitChild? row12132Orientation.signs box12132_10_gram62_run0 0 0 3 10 (-116128698489512) false = box12132_10_gram62_left := by decide +kernel

private def box12132_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram62_run0 0 0 3 10 (-116128698489512) true).map Grid.toRows)
private def box12132_10_gram62_right : Option (Grid 12) := box12132_10_gram62_rightRows.map Grid.ofRows
private theorem box12132_10_gram62_right_eq : splitChild? row12132Orientation.signs box12132_10_gram62_run0 0 0 3 10 (-116128698489512) true = box12132_10_gram62_right := by decide +kernel

private def box12132_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram62_left.bind (run row12132Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12132_10_gram63_run0 : Option (Grid 12) := box12132_10_gram63_run0Rows.map Grid.ofRows
private theorem box12132_10_gram63_run0_eq : (box12132_10_gram62_left.bind (run row12132Orientation.signs 1 0xa173)) = box12132_10_gram63_run0 := by decide +kernel

private theorem box12132_10_gram63_run : box12132_10_gram62_left.bind (run row12132Orientation.signs 1 0xa173) = box12132_10_gram63_run0 :=
  box12132_10_gram63_run0_eq

private def box12132_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram63_run0 0 0 1 10 (81055390458147) false).map Grid.toRows)
private def box12132_10_gram63_left : Option (Grid 12) := box12132_10_gram63_leftRows.map Grid.ofRows
private theorem box12132_10_gram63_left_eq : splitChild? row12132Orientation.signs box12132_10_gram63_run0 0 0 1 10 (81055390458147) false = box12132_10_gram63_left := by decide +kernel

private def box12132_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram63_run0 0 0 1 10 (81055390458147) true).map Grid.toRows)
private def box12132_10_gram63_right : Option (Grid 12) := box12132_10_gram63_rightRows.map Grid.ofRows
private theorem box12132_10_gram63_right_eq : splitChild? row12132Orientation.signs box12132_10_gram63_run0 0 0 1 10 (81055390458147) true = box12132_10_gram63_right := by decide +kernel

private theorem box12132_10_gram64_run : box12132_10_gram63_left.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram63_left :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram63_left

private def box12132_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram63_left 0 0 1 5 (160959995594969) false).map Grid.toRows)
private def box12132_10_gram64_left : Option (Grid 12) := box12132_10_gram64_leftRows.map Grid.ofRows
private theorem box12132_10_gram64_left_eq : splitChild? row12132Orientation.signs box12132_10_gram63_left 0 0 1 5 (160959995594969) false = box12132_10_gram64_left := by decide +kernel

private def box12132_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram63_left 0 0 1 5 (160959995594969) true).map Grid.toRows)
private def box12132_10_gram64_right : Option (Grid 12) := box12132_10_gram64_rightRows.map Grid.ofRows
private theorem box12132_10_gram64_right_eq : splitChild? row12132Orientation.signs box12132_10_gram63_left 0 0 1 5 (160959995594969) true = box12132_10_gram64_right := by decide +kernel

private def box12132_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram64_left.bind (run row12132Orientation.signs 18 0x97a1972191a4a15292a1a25172312130321092a521a591a4a152a2512130321021a5a251))).map Grid.toRows)
private def box12132_10_gram65_run0 : Option (Grid 12) := box12132_10_gram65_run0Rows.map Grid.ofRows
private theorem box12132_10_gram65_run0_eq : (box12132_10_gram64_left.bind (run row12132Orientation.signs 18 0x97a1972191a4a15292a1a25172312130321092a521a591a4a152a2512130321021a5a251)) = box12132_10_gram65_run0 := by decide +kernel

private theorem box12132_10_gram65_run : box12132_10_gram64_left.bind (run row12132Orientation.signs 18 0x97a1972191a4a15292a1a25172312130321092a521a591a4a152a2512130321021a5a251) = box12132_10_gram65_run0 :=
  box12132_10_gram65_run0_eq

def box12132_10_gram65 : Tree 12 := .close 18 0x97a1972191a4a15292a1a25172312130321092a521a591a4a152a2512130321021a5a251
private theorem box12132_10_gram65_checked : box12132_10_gram65.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram65_run (by decide +kernel)

private def box12132_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram64_right.bind (run row12132Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12132_10_gram66_run0 : Option (Grid 12) := box12132_10_gram66_run0Rows.map Grid.ofRows
private theorem box12132_10_gram66_run0_eq : (box12132_10_gram64_right.bind (run row12132Orientation.signs 2 0x31202153)) = box12132_10_gram66_run0 := by decide +kernel

private theorem box12132_10_gram66_run : box12132_10_gram64_right.bind (run row12132Orientation.signs 2 0x31202153) = box12132_10_gram66_run0 :=
  box12132_10_gram66_run0_eq

def box12132_10_gram66 : Tree 12 := .close 2 0x31202153
private theorem box12132_10_gram66_checked : box12132_10_gram66.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram66_run (by decide +kernel)

def box12132_10_gram64 : Tree 12 := .split 0 0x0 1 5 (160959995594969) box12132_10_gram65 box12132_10_gram66
private theorem box12132_10_gram64_checked : box12132_10_gram64.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram64_run box12132_10_gram64_left_eq box12132_10_gram64_right_eq box12132_10_gram65_checked box12132_10_gram66_checked

private def box12132_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram63_right.bind (run row12132Orientation.signs 11 0xa1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3))).map Grid.toRows)
private def box12132_10_gram67_run0 : Option (Grid 12) := box12132_10_gram67_run0Rows.map Grid.ofRows
private theorem box12132_10_gram67_run0_eq : (box12132_10_gram63_right.bind (run row12132Orientation.signs 11 0xa1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3)) = box12132_10_gram67_run0 := by decide +kernel

private theorem box12132_10_gram67_run : box12132_10_gram63_right.bind (run row12132Orientation.signs 11 0xa1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3) = box12132_10_gram67_run0 :=
  box12132_10_gram67_run0_eq

def box12132_10_gram67 : Tree 12 := .close 11 0xa1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3
private theorem box12132_10_gram67_checked : box12132_10_gram67.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram67_run (by decide +kernel)

def box12132_10_gram63 : Tree 12 := .split 1 0xa173 1 10 (81055390458147) box12132_10_gram64 box12132_10_gram67
private theorem box12132_10_gram63_checked : box12132_10_gram63.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram63_run box12132_10_gram63_left_eq box12132_10_gram63_right_eq box12132_10_gram64_checked box12132_10_gram67_checked

private theorem box12132_10_gram68_run : box12132_10_gram62_right.bind (run row12132Orientation.signs 0 0x0) = box12132_10_gram62_right :=
  run_from_zero row12132Orientation.signs 0 box12132_10_gram62_right

private def box12132_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram62_right 0 0 1 10 (89150401939056) false).map Grid.toRows)
private def box12132_10_gram68_left : Option (Grid 12) := box12132_10_gram68_leftRows.map Grid.ofRows
private theorem box12132_10_gram68_left_eq : splitChild? row12132Orientation.signs box12132_10_gram62_right 0 0 1 10 (89150401939056) false = box12132_10_gram68_left := by decide +kernel

private def box12132_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram62_right 0 0 1 10 (89150401939056) true).map Grid.toRows)
private def box12132_10_gram68_right : Option (Grid 12) := box12132_10_gram68_rightRows.map Grid.ofRows
private theorem box12132_10_gram68_right_eq : splitChild? row12132Orientation.signs box12132_10_gram62_right 0 0 1 10 (89150401939056) true = box12132_10_gram68_right := by decide +kernel

private def box12132_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram68_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5))).map Grid.toRows)
private def box12132_10_gram69_run0 : Option (Grid 12) := box12132_10_gram69_run0Rows.map Grid.ofRows
private theorem box12132_10_gram69_run0_eq : (box12132_10_gram68_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5)) = box12132_10_gram69_run0 := by decide +kernel

private theorem box12132_10_gram69_run : box12132_10_gram68_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5) = box12132_10_gram69_run0 :=
  box12132_10_gram69_run0_eq

private def box12132_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram69_run0 0 0 1 5 (160959995594969) false).map Grid.toRows)
private def box12132_10_gram69_left : Option (Grid 12) := box12132_10_gram69_leftRows.map Grid.ofRows
private theorem box12132_10_gram69_left_eq : splitChild? row12132Orientation.signs box12132_10_gram69_run0 0 0 1 5 (160959995594969) false = box12132_10_gram69_left := by decide +kernel

private def box12132_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_10_gram69_run0 0 0 1 5 (160959995594969) true).map Grid.toRows)
private def box12132_10_gram69_right : Option (Grid 12) := box12132_10_gram69_rightRows.map Grid.ofRows
private theorem box12132_10_gram69_right_eq : splitChild? row12132Orientation.signs box12132_10_gram69_run0 0 0 1 5 (160959995594969) true = box12132_10_gram69_right := by decide +kernel

private def box12132_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram69_left.bind (run row12132Orientation.signs 32 0x706363926092936296526052653250a1659165719231903193216321612093a791a492a370a3a073a13261327032603293a172a1759197517231a321a0212130321093a791a475a3a25397a2a152a2519251a32153212130321092a521a591a4a253a152a251a051a321532150212130321021a5a251))).map Grid.toRows)
private def box12132_10_gram70_run0 : Option (Grid 12) := box12132_10_gram70_run0Rows.map Grid.ofRows
private theorem box12132_10_gram70_run0_eq : (box12132_10_gram69_left.bind (run row12132Orientation.signs 32 0x706363926092936296526052653250a1659165719231903193216321612093a791a492a370a3a073a13261327032603293a172a1759197517231a321a0212130321093a791a475a3a25397a2a152a2519251a32153212130321092a521a591a4a253a152a251a051a321532150212130321021a5a251)) = box12132_10_gram70_run0 := by decide +kernel

private def box12132_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram70_run0.bind (run row12132Orientation.signs 27 0x706363926092936296526052653250a1659165719231903193216321612093a791a492a370a3a073a13261327032603293a172a17591))).map Grid.toRows)
private def box12132_10_gram70_run32 : Option (Grid 12) := box12132_10_gram70_run32Rows.map Grid.ofRows
private theorem box12132_10_gram70_run32_eq : (box12132_10_gram70_run0.bind (run row12132Orientation.signs 27 0x706363926092936296526052653250a1659165719231903193216321612093a791a492a370a3a073a13261327032603293a172a17591)) = box12132_10_gram70_run32 := by decide +kernel

private theorem box12132_10_gram70_run : box12132_10_gram69_left.bind (run row12132Orientation.signs 59 0x706363926092936296526052653250a1659165719231903193216321612093a791a492a370a3a073a13261327032603293a172a1759197517231a321a0212130321093a791a475a3a25397a2a152a2519251a32153212130321092a521a591a4a253a152a251a051a321532150212130321021a5a251) = box12132_10_gram70_run32 :=
  run_from_eq row12132Orientation.signs 32 27 0x706363926092936296526052653250a1659165719231903193216321612093a791a492a370a3a073a13261327032603293a172a1759197517231a321a0212130321093a791a475a3a25397a2a152a2519251a32153212130321092a521a591a4a253a152a251a051a321532150212130321021a5a251 box12132_10_gram70_run0_eq (box12132_10_gram70_run32_eq)

def box12132_10_gram70 : Tree 12 := .close 59 0x706363926092936296526052653250a1659165719231903193216321612093a791a492a370a3a073a13261327032603293a172a1759197517231a321a0212130321093a791a475a3a25397a2a152a2519251a32153212130321092a521a591a4a253a152a251a051a321532150212130321021a5a251
private theorem box12132_10_gram70_checked : box12132_10_gram70.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box12132_10_gram70_run (by decide +kernel)

private def box12132_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram69_right.bind (run row12132Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12132_10_gram71_run0 : Option (Grid 12) := box12132_10_gram71_run0Rows.map Grid.ofRows
private theorem box12132_10_gram71_run0_eq : (box12132_10_gram69_right.bind (run row12132Orientation.signs 2 0x31202153)) = box12132_10_gram71_run0 := by decide +kernel

private theorem box12132_10_gram71_run : box12132_10_gram69_right.bind (run row12132Orientation.signs 2 0x31202153) = box12132_10_gram71_run0 :=
  box12132_10_gram71_run0_eq

def box12132_10_gram71 : Tree 12 := .close 2 0x31202153
private theorem box12132_10_gram71_checked : box12132_10_gram71.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram71_run (by decide +kernel)

def box12132_10_gram69 : Tree 12 := .split 5 0x213032102130321021a5 1 5 (160959995594969) box12132_10_gram70 box12132_10_gram71
private theorem box12132_10_gram69_checked : box12132_10_gram69.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box12132_10_gram69_run box12132_10_gram69_left_eq box12132_10_gram69_right_eq box12132_10_gram70_checked box12132_10_gram71_checked

private def box12132_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_10_gram68_right.bind (run row12132Orientation.signs 31 0x753275917291923121309210321093a721a591a4a194513297a192a19081903153212130321081a521a591a4a194513293a12130321021a591a4a19491a4))).map Grid.toRows)
private def box12132_10_gram72_run0 : Option (Grid 12) := box12132_10_gram72_run0Rows.map Grid.ofRows
private theorem box12132_10_gram72_run0_eq : (box12132_10_gram68_right.bind (run row12132Orientation.signs 31 0x753275917291923121309210321093a721a591a4a194513297a192a19081903153212130321081a521a591a4a194513293a12130321021a591a4a19491a4)) = box12132_10_gram72_run0 := by decide +kernel

private theorem box12132_10_gram72_run : box12132_10_gram68_right.bind (run row12132Orientation.signs 31 0x753275917291923121309210321093a721a591a4a194513297a192a19081903153212130321081a521a591a4a194513293a12130321021a591a4a19491a4) = box12132_10_gram72_run0 :=
  box12132_10_gram72_run0_eq

def box12132_10_gram72 : Tree 12 := .close 31 0x753275917291923121309210321093a721a591a4a194513297a192a19081903153212130321081a521a591a4a194513293a12130321021a591a4a19491a4
private theorem box12132_10_gram72_checked : box12132_10_gram72.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box12132_10_gram72_run (by decide +kernel)

def box12132_10_gram68 : Tree 12 := .split 0 0x0 1 10 (89150401939056) box12132_10_gram69 box12132_10_gram72
private theorem box12132_10_gram68_checked : box12132_10_gram68.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram68_run box12132_10_gram68_left_eq box12132_10_gram68_right_eq box12132_10_gram69_checked box12132_10_gram72_checked

def box12132_10_gram62 : Tree 12 := .split 3 0x213032102153 3 10 (-116128698489512) box12132_10_gram63 box12132_10_gram68
private theorem box12132_10_gram62_checked : box12132_10_gram62.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram62_run box12132_10_gram62_left_eq box12132_10_gram62_right_eq box12132_10_gram63_checked box12132_10_gram68_checked

def box12132_10_gram28 : Tree 12 := .split 0 0x0 1 5 (114068313075165) box12132_10_gram29 box12132_10_gram62
private theorem box12132_10_gram28_checked : box12132_10_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_10_gram28_run box12132_10_gram28_left_eq box12132_10_gram28_right_eq box12132_10_gram29_checked box12132_10_gram62_checked

def box12132_10_gram0 : Tree 12 := .split 7 0x21303210213032102130321051a4 1 5 (20284948035556) box12132_10_gram1 box12132_10_gram28
private theorem box12132_10_gram0_checked : box12132_10_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_10_start = true :=
  Tree.checkToFrom_split_eq box12132_10_gram0_run box12132_10_gram0_left_eq box12132_10_gram0_right_eq box12132_10_gram1_checked box12132_10_gram28_checked

def box12132_10 : CoherenceTree 12 := .box box12132_10_gram0

theorem box12132_10_checked : box12132_10.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12132_10_gram0)
    box12132_10_start_eq box12132_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
