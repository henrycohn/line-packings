module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12095 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12095_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12095Pattern row12095Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12095_14_start : Option (Grid 12) := box12095_14_startRows.map Grid.ofRows
private theorem box12095_14_start_eq : (some (angleStart row12095Pattern row12095Cuts (208959985835573, 209329421742506))) = box12095_14_start := by decide +kernel

private def box12095_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_start.bind (run row12095Orientation.signs 5 0xb387708387b3b693b083))).map Grid.toRows)
private def box12095_14_gram0_run0 : Option (Grid 12) := box12095_14_gram0_run0Rows.map Grid.ofRows
private theorem box12095_14_gram0_run0_eq : (box12095_14_start.bind (run row12095Orientation.signs 5 0xb387708387b3b693b083)) = box12095_14_gram0_run0 := by decide +kernel

private theorem box12095_14_gram0_run : box12095_14_start.bind (run row12095Orientation.signs 5 0xb387708387b3b693b083) = box12095_14_gram0_run0 :=
  box12095_14_gram0_run0_eq

private def box12095_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram0_run0 0 0 3 4 (119053892000608) false).map Grid.toRows)
private def box12095_14_gram0_left : Option (Grid 12) := box12095_14_gram0_leftRows.map Grid.ofRows
private theorem box12095_14_gram0_left_eq : splitChild? row12095Orientation.signs box12095_14_gram0_run0 0 0 3 4 (119053892000608) false = box12095_14_gram0_left := by decide +kernel

private def box12095_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram0_run0 0 0 3 4 (119053892000608) true).map Grid.toRows)
private def box12095_14_gram0_right : Option (Grid 12) := box12095_14_gram0_rightRows.map Grid.ofRows
private theorem box12095_14_gram0_right_eq : splitChild? row12095Orientation.signs box12095_14_gram0_run0 0 0 3 4 (119053892000608) true = box12095_14_gram0_right := by decide +kernel

private def box12095_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram0_left.bind (run row12095Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12095_14_gram1_run0 : Option (Grid 12) := box12095_14_gram1_run0Rows.map Grid.ofRows
private theorem box12095_14_gram1_run0_eq : (box12095_14_gram0_left.bind (run row12095Orientation.signs 1 0x4031)) = box12095_14_gram1_run0 := by decide +kernel

private theorem box12095_14_gram1_run : box12095_14_gram0_left.bind (run row12095Orientation.signs 1 0x4031) = box12095_14_gram1_run0 :=
  box12095_14_gram1_run0_eq

private def box12095_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram1_run0 0 0 4 11 (-128805043111744) false).map Grid.toRows)
private def box12095_14_gram1_left : Option (Grid 12) := box12095_14_gram1_leftRows.map Grid.ofRows
private theorem box12095_14_gram1_left_eq : splitChild? row12095Orientation.signs box12095_14_gram1_run0 0 0 4 11 (-128805043111744) false = box12095_14_gram1_left := by decide +kernel

private def box12095_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram1_run0 0 0 4 11 (-128805043111744) true).map Grid.toRows)
private def box12095_14_gram1_right : Option (Grid 12) := box12095_14_gram1_rightRows.map Grid.ofRows
private theorem box12095_14_gram1_right_eq : splitChild? row12095Orientation.signs box12095_14_gram1_run0 0 0 4 11 (-128805043111744) true = box12095_14_gram1_right := by decide +kernel

private theorem box12095_14_gram2_run : box12095_14_gram1_left.bind (run row12095Orientation.signs 0 0x0) = box12095_14_gram1_left :=
  run_from_zero row12095Orientation.signs 0 box12095_14_gram1_left

private def box12095_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram1_left 0 0 3 11 (81934432674119) false).map Grid.toRows)
private def box12095_14_gram2_left : Option (Grid 12) := box12095_14_gram2_leftRows.map Grid.ofRows
private theorem box12095_14_gram2_left_eq : splitChild? row12095Orientation.signs box12095_14_gram1_left 0 0 3 11 (81934432674119) false = box12095_14_gram2_left := by decide +kernel

private def box12095_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram1_left 0 0 3 11 (81934432674119) true).map Grid.toRows)
private def box12095_14_gram2_right : Option (Grid 12) := box12095_14_gram2_rightRows.map Grid.ofRows
private theorem box12095_14_gram2_right_eq : splitChild? row12095Orientation.signs box12095_14_gram1_left 0 0 3 11 (81934432674119) true = box12095_14_gram2_right := by decide +kernel

private def box12095_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram2_left.bind (run row12095Orientation.signs 3 0x708387b3b073))).map Grid.toRows)
private def box12095_14_gram3_run0 : Option (Grid 12) := box12095_14_gram3_run0Rows.map Grid.ofRows
private theorem box12095_14_gram3_run0_eq : (box12095_14_gram2_left.bind (run row12095Orientation.signs 3 0x708387b3b073)) = box12095_14_gram3_run0 := by decide +kernel

private theorem box12095_14_gram3_run : box12095_14_gram2_left.bind (run row12095Orientation.signs 3 0x708387b3b073) = box12095_14_gram3_run0 :=
  box12095_14_gram3_run0_eq

private def box12095_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram3_run0 0 0 3 4 (73916127129659) false).map Grid.toRows)
private def box12095_14_gram3_left : Option (Grid 12) := box12095_14_gram3_leftRows.map Grid.ofRows
private theorem box12095_14_gram3_left_eq : splitChild? row12095Orientation.signs box12095_14_gram3_run0 0 0 3 4 (73916127129659) false = box12095_14_gram3_left := by decide +kernel

private def box12095_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram3_run0 0 0 3 4 (73916127129659) true).map Grid.toRows)
private def box12095_14_gram3_right : Option (Grid 12) := box12095_14_gram3_rightRows.map Grid.ofRows
private theorem box12095_14_gram3_right_eq : splitChild? row12095Orientation.signs box12095_14_gram3_run0 0 0 3 4 (73916127129659) true = box12095_14_gram3_right := by decide +kernel

private def box12095_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram3_left.bind (run row12095Orientation.signs 1 0x6394))).map Grid.toRows)
private def box12095_14_gram4_run0 : Option (Grid 12) := box12095_14_gram4_run0Rows.map Grid.ofRows
private theorem box12095_14_gram4_run0_eq : (box12095_14_gram3_left.bind (run row12095Orientation.signs 1 0x6394)) = box12095_14_gram4_run0 := by decide +kernel

private theorem box12095_14_gram4_run : box12095_14_gram3_left.bind (run row12095Orientation.signs 1 0x6394) = box12095_14_gram4_run0 :=
  box12095_14_gram4_run0_eq

private def box12095_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram4_run0 0 0 4 11 (-169067232427125) false).map Grid.toRows)
private def box12095_14_gram4_left : Option (Grid 12) := box12095_14_gram4_leftRows.map Grid.ofRows
private theorem box12095_14_gram4_left_eq : splitChild? row12095Orientation.signs box12095_14_gram4_run0 0 0 4 11 (-169067232427125) false = box12095_14_gram4_left := by decide +kernel

private def box12095_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram4_run0 0 0 4 11 (-169067232427125) true).map Grid.toRows)
private def box12095_14_gram4_right : Option (Grid 12) := box12095_14_gram4_rightRows.map Grid.ofRows
private theorem box12095_14_gram4_right_eq : splitChild? row12095Orientation.signs box12095_14_gram4_run0 0 0 4 11 (-169067232427125) true = box12095_14_gram4_right := by decide +kernel

private theorem box12095_14_gram5_run : box12095_14_gram4_left.bind (run row12095Orientation.signs 0 0x0) = box12095_14_gram4_left :=
  run_from_zero row12095Orientation.signs 0 box12095_14_gram4_left

private def box12095_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram4_left 0 0 3 11 (55356397466414) false).map Grid.toRows)
private def box12095_14_gram5_left : Option (Grid 12) := box12095_14_gram5_leftRows.map Grid.ofRows
private theorem box12095_14_gram5_left_eq : splitChild? row12095Orientation.signs box12095_14_gram4_left 0 0 3 11 (55356397466414) false = box12095_14_gram5_left := by decide +kernel

private def box12095_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram4_left 0 0 3 11 (55356397466414) true).map Grid.toRows)
private def box12095_14_gram5_right : Option (Grid 12) := box12095_14_gram5_rightRows.map Grid.ofRows
private theorem box12095_14_gram5_right_eq : splitChild? row12095Orientation.signs box12095_14_gram4_left 0 0 3 11 (55356397466414) true = box12095_14_gram5_right := by decide +kernel

private def box12095_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram5_left.bind (run row12095Orientation.signs 2 0x639493b4))).map Grid.toRows)
private def box12095_14_gram6_run0 : Option (Grid 12) := box12095_14_gram6_run0Rows.map Grid.ofRows
private theorem box12095_14_gram6_run0_eq : (box12095_14_gram5_left.bind (run row12095Orientation.signs 2 0x639493b4)) = box12095_14_gram6_run0 := by decide +kernel

private theorem box12095_14_gram6_run : box12095_14_gram5_left.bind (run row12095Orientation.signs 2 0x639493b4) = box12095_14_gram6_run0 :=
  box12095_14_gram6_run0_eq

private def box12095_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram6_run0 0 0 3 4 (51347244694184) false).map Grid.toRows)
private def box12095_14_gram6_left : Option (Grid 12) := box12095_14_gram6_leftRows.map Grid.ofRows
private theorem box12095_14_gram6_left_eq : splitChild? row12095Orientation.signs box12095_14_gram6_run0 0 0 3 4 (51347244694184) false = box12095_14_gram6_left := by decide +kernel

private def box12095_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram6_run0 0 0 3 4 (51347244694184) true).map Grid.toRows)
private def box12095_14_gram6_right : Option (Grid 12) := box12095_14_gram6_rightRows.map Grid.ofRows
private theorem box12095_14_gram6_right_eq : splitChild? row12095Orientation.signs box12095_14_gram6_run0 0 0 3 4 (51347244694184) true = box12095_14_gram6_right := by decide +kernel

private def box12095_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram6_left.bind (run row12095Orientation.signs 13 0x8076869484b364b38431639481b393b4b194b183b64391438143))).map Grid.toRows)
private def box12095_14_gram7_run0 : Option (Grid 12) := box12095_14_gram7_run0Rows.map Grid.ofRows
private theorem box12095_14_gram7_run0_eq : (box12095_14_gram6_left.bind (run row12095Orientation.signs 13 0x8076869484b364b38431639481b393b4b194b183b64391438143)) = box12095_14_gram7_run0 := by decide +kernel

private theorem box12095_14_gram7_run : box12095_14_gram6_left.bind (run row12095Orientation.signs 13 0x8076869484b364b38431639481b393b4b194b183b64391438143) = box12095_14_gram7_run0 :=
  box12095_14_gram7_run0_eq

def box12095_14_gram7 : Tree 12 := .close 13 0x8076869484b364b38431639481b393b4b194b183b64391438143
private theorem box12095_14_gram7_checked : box12095_14_gram7.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box12095_14_gram7_run (by decide +kernel)

private def box12095_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram6_right.bind (run row12095Orientation.signs 14 0x621061b7b176b194b6736173914360436340614093b4936460434031))).map Grid.toRows)
private def box12095_14_gram8_run0 : Option (Grid 12) := box12095_14_gram8_run0Rows.map Grid.ofRows
private theorem box12095_14_gram8_run0_eq : (box12095_14_gram6_right.bind (run row12095Orientation.signs 14 0x621061b7b176b194b6736173914360436340614093b4936460434031)) = box12095_14_gram8_run0 := by decide +kernel

private theorem box12095_14_gram8_run : box12095_14_gram6_right.bind (run row12095Orientation.signs 14 0x621061b7b176b194b6736173914360436340614093b4936460434031) = box12095_14_gram8_run0 :=
  box12095_14_gram8_run0_eq

def box12095_14_gram8 : Tree 12 := .close 14 0x621061b7b176b194b6736173914360436340614093b4936460434031
private theorem box12095_14_gram8_checked : box12095_14_gram8.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram8_run (by decide +kernel)

def box12095_14_gram6 : Tree 12 := .split 2 0x639493b4 3 4 (51347244694184) box12095_14_gram7 box12095_14_gram8
private theorem box12095_14_gram6_checked : box12095_14_gram6.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram6_run box12095_14_gram6_left_eq box12095_14_gram6_right_eq box12095_14_gram7_checked box12095_14_gram8_checked

private def box12095_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram5_right.bind (run row12095Orientation.signs 4 0xb073708387b3b083))).map Grid.toRows)
private def box12095_14_gram9_run0 : Option (Grid 12) := box12095_14_gram9_run0Rows.map Grid.ofRows
private theorem box12095_14_gram9_run0_eq : (box12095_14_gram5_right.bind (run row12095Orientation.signs 4 0xb073708387b3b083)) = box12095_14_gram9_run0 := by decide +kernel

private theorem box12095_14_gram9_run : box12095_14_gram5_right.bind (run row12095Orientation.signs 4 0xb073708387b3b083) = box12095_14_gram9_run0 :=
  box12095_14_gram9_run0_eq

private def box12095_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram9_run0 0 0 3 4 (51347244694184) false).map Grid.toRows)
private def box12095_14_gram9_left : Option (Grid 12) := box12095_14_gram9_leftRows.map Grid.ofRows
private theorem box12095_14_gram9_left_eq : splitChild? row12095Orientation.signs box12095_14_gram9_run0 0 0 3 4 (51347244694184) false = box12095_14_gram9_left := by decide +kernel

private def box12095_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram9_run0 0 0 3 4 (51347244694184) true).map Grid.toRows)
private def box12095_14_gram9_right : Option (Grid 12) := box12095_14_gram9_rightRows.map Grid.ofRows
private theorem box12095_14_gram9_right_eq : splitChild? row12095Orientation.signs box12095_14_gram9_run0 0 0 3 4 (51347244694184) true = box12095_14_gram9_right := by decide +kernel

private def box12095_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram9_left.bind (run row12095Orientation.signs 10 0x30b1b031b130b194b084914393b4936484314031))).map Grid.toRows)
private def box12095_14_gram10_run0 : Option (Grid 12) := box12095_14_gram10_run0Rows.map Grid.ofRows
private theorem box12095_14_gram10_run0_eq : (box12095_14_gram9_left.bind (run row12095Orientation.signs 10 0x30b1b031b130b194b084914393b4936484314031)) = box12095_14_gram10_run0 := by decide +kernel

private theorem box12095_14_gram10_run : box12095_14_gram9_left.bind (run row12095Orientation.signs 10 0x30b1b031b130b194b084914393b4936484314031) = box12095_14_gram10_run0 :=
  box12095_14_gram10_run0_eq

def box12095_14_gram10 : Tree 12 := .close 10 0x30b1b031b130b194b084914393b4936484314031
private theorem box12095_14_gram10_checked : box12095_14_gram10.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box12095_14_gram10_run (by decide +kernel)

private def box12095_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram9_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031))).map Grid.toRows)
private def box12095_14_gram11_run0 : Option (Grid 12) := box12095_14_gram11_run0Rows.map Grid.ofRows
private theorem box12095_14_gram11_run0_eq : (box12095_14_gram9_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031)) = box12095_14_gram11_run0 := by decide +kernel

private theorem box12095_14_gram11_run : box12095_14_gram9_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031) = box12095_14_gram11_run0 :=
  box12095_14_gram11_run0_eq

def box12095_14_gram11 : Tree 12 := .close 5 0xb09490b3b04390414031
private theorem box12095_14_gram11_checked : box12095_14_gram11.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram11_run (by decide +kernel)

def box12095_14_gram9 : Tree 12 := .split 4 0xb073708387b3b083 3 4 (51347244694184) box12095_14_gram10 box12095_14_gram11
private theorem box12095_14_gram9_checked : box12095_14_gram9.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12095_14_gram9_run box12095_14_gram9_left_eq box12095_14_gram9_right_eq box12095_14_gram10_checked box12095_14_gram11_checked

def box12095_14_gram5 : Tree 12 := .split 0 0x0 3 11 (55356397466414) box12095_14_gram6 box12095_14_gram9
private theorem box12095_14_gram5_checked : box12095_14_gram5.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram5_run box12095_14_gram5_left_eq box12095_14_gram5_right_eq box12095_14_gram6_checked box12095_14_gram9_checked

private def box12095_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram4_right.bind (run row12095Orientation.signs 10 0x439663b4b39463949364b64364b993b463b4b643))).map Grid.toRows)
private def box12095_14_gram12_run0 : Option (Grid 12) := box12095_14_gram12_run0Rows.map Grid.ofRows
private theorem box12095_14_gram12_run0_eq : (box12095_14_gram4_right.bind (run row12095Orientation.signs 10 0x439663b4b39463949364b64364b993b463b4b643)) = box12095_14_gram12_run0 := by decide +kernel

private theorem box12095_14_gram12_run : box12095_14_gram4_right.bind (run row12095Orientation.signs 10 0x439663b4b39463949364b64364b993b463b4b643) = box12095_14_gram12_run0 :=
  box12095_14_gram12_run0_eq

def box12095_14_gram12 : Tree 12 := .close 10 0x439663b4b39463949364b64364b993b463b4b643
private theorem box12095_14_gram12_checked : box12095_14_gram12.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram12_run (by decide +kernel)

def box12095_14_gram4 : Tree 12 := .split 1 0x6394 4 11 (-169067232427125) box12095_14_gram5 box12095_14_gram12
private theorem box12095_14_gram4_checked : box12095_14_gram4.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram4_run box12095_14_gram4_left_eq box12095_14_gram4_right_eq box12095_14_gram5_checked box12095_14_gram12_checked

private def box12095_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram3_right.bind (run row12095Orientation.signs 3 0x534050434031))).map Grid.toRows)
private def box12095_14_gram13_run0 : Option (Grid 12) := box12095_14_gram13_run0Rows.map Grid.ofRows
private theorem box12095_14_gram13_run0_eq : (box12095_14_gram3_right.bind (run row12095Orientation.signs 3 0x534050434031)) = box12095_14_gram13_run0 := by decide +kernel

private theorem box12095_14_gram13_run : box12095_14_gram3_right.bind (run row12095Orientation.signs 3 0x534050434031) = box12095_14_gram13_run0 :=
  box12095_14_gram13_run0_eq

private def box12095_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram13_run0 0 0 4 11 (-169067232427125) false).map Grid.toRows)
private def box12095_14_gram13_left : Option (Grid 12) := box12095_14_gram13_leftRows.map Grid.ofRows
private theorem box12095_14_gram13_left_eq : splitChild? row12095Orientation.signs box12095_14_gram13_run0 0 0 4 11 (-169067232427125) false = box12095_14_gram13_left := by decide +kernel

private def box12095_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram13_run0 0 0 4 11 (-169067232427125) true).map Grid.toRows)
private def box12095_14_gram13_right : Option (Grid 12) := box12095_14_gram13_rightRows.map Grid.ofRows
private theorem box12095_14_gram13_right_eq : splitChild? row12095Orientation.signs box12095_14_gram13_run0 0 0 4 11 (-169067232427125) true = box12095_14_gram13_right := by decide +kernel

private theorem box12095_14_gram14_run : box12095_14_gram13_left.bind (run row12095Orientation.signs 0 0x0) = box12095_14_gram13_left :=
  run_from_zero row12095Orientation.signs 0 box12095_14_gram13_left

private def box12095_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram13_left 0 0 3 11 (55356397466414) false).map Grid.toRows)
private def box12095_14_gram14_left : Option (Grid 12) := box12095_14_gram14_leftRows.map Grid.ofRows
private theorem box12095_14_gram14_left_eq : splitChild? row12095Orientation.signs box12095_14_gram13_left 0 0 3 11 (55356397466414) false = box12095_14_gram14_left := by decide +kernel

private def box12095_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram13_left 0 0 3 11 (55356397466414) true).map Grid.toRows)
private def box12095_14_gram14_right : Option (Grid 12) := box12095_14_gram14_rightRows.map Grid.ofRows
private theorem box12095_14_gram14_right_eq : splitChild? row12095Orientation.signs box12095_14_gram13_left 0 0 3 11 (55356397466414) true = box12095_14_gram14_right := by decide +kernel

private def box12095_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram14_left.bind (run row12095Orientation.signs 1 0xb073))).map Grid.toRows)
private def box12095_14_gram15_run0 : Option (Grid 12) := box12095_14_gram15_run0Rows.map Grid.ofRows
private theorem box12095_14_gram15_run0_eq : (box12095_14_gram14_left.bind (run row12095Orientation.signs 1 0xb073)) = box12095_14_gram15_run0 := by decide +kernel

private theorem box12095_14_gram15_run : box12095_14_gram14_left.bind (run row12095Orientation.signs 1 0xb073) = box12095_14_gram15_run0 :=
  box12095_14_gram15_run0_eq

private def box12095_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram15_run0 0 0 3 4 (96485009565133) false).map Grid.toRows)
private def box12095_14_gram15_left : Option (Grid 12) := box12095_14_gram15_leftRows.map Grid.ofRows
private theorem box12095_14_gram15_left_eq : splitChild? row12095Orientation.signs box12095_14_gram15_run0 0 0 3 4 (96485009565133) false = box12095_14_gram15_left := by decide +kernel

private def box12095_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram15_run0 0 0 3 4 (96485009565133) true).map Grid.toRows)
private def box12095_14_gram15_right : Option (Grid 12) := box12095_14_gram15_rightRows.map Grid.ofRows
private theorem box12095_14_gram15_right_eq : splitChild? row12095Orientation.signs box12095_14_gram15_run0 0 0 3 4 (96485009565133) true = box12095_14_gram15_right := by decide +kernel

private def box12095_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram15_left.bind (run row12095Orientation.signs 8 0x40636032326063406043639493b44031))).map Grid.toRows)
private def box12095_14_gram16_run0 : Option (Grid 12) := box12095_14_gram16_run0Rows.map Grid.ofRows
private theorem box12095_14_gram16_run0_eq : (box12095_14_gram15_left.bind (run row12095Orientation.signs 8 0x40636032326063406043639493b44031)) = box12095_14_gram16_run0 := by decide +kernel

private theorem box12095_14_gram16_run : box12095_14_gram15_left.bind (run row12095Orientation.signs 8 0x40636032326063406043639493b44031) = box12095_14_gram16_run0 :=
  box12095_14_gram16_run0_eq

def box12095_14_gram16 : Tree 12 := .close 8 0x40636032326063406043639493b44031
private theorem box12095_14_gram16_checked : box12095_14_gram16.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box12095_14_gram16_run (by decide +kernel)

private def box12095_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram15_right.bind (run row12095Orientation.signs 7 0x9041403143104031431093b44031))).map Grid.toRows)
private def box12095_14_gram17_run0 : Option (Grid 12) := box12095_14_gram17_run0Rows.map Grid.ofRows
private theorem box12095_14_gram17_run0_eq : (box12095_14_gram15_right.bind (run row12095Orientation.signs 7 0x9041403143104031431093b44031)) = box12095_14_gram17_run0 := by decide +kernel

private theorem box12095_14_gram17_run : box12095_14_gram15_right.bind (run row12095Orientation.signs 7 0x9041403143104031431093b44031) = box12095_14_gram17_run0 :=
  box12095_14_gram17_run0_eq

private def box12095_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram17_run0 0 0 4 11 (-189198327084816) false).map Grid.toRows)
private def box12095_14_gram17_left : Option (Grid 12) := box12095_14_gram17_leftRows.map Grid.ofRows
private theorem box12095_14_gram17_left_eq : splitChild? row12095Orientation.signs box12095_14_gram17_run0 0 0 4 11 (-189198327084816) false = box12095_14_gram17_left := by decide +kernel

private def box12095_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram17_run0 0 0 4 11 (-189198327084816) true).map Grid.toRows)
private def box12095_14_gram17_right : Option (Grid 12) := box12095_14_gram17_rightRows.map Grid.ofRows
private theorem box12095_14_gram17_right_eq : splitChild? row12095Orientation.signs box12095_14_gram17_run0 0 0 4 11 (-189198327084816) true = box12095_14_gram17_right := by decide +kernel

private def box12095_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram17_left.bind (run row12095Orientation.signs 5 0xb09490b3b04340314310))).map Grid.toRows)
private def box12095_14_gram18_run0 : Option (Grid 12) := box12095_14_gram18_run0Rows.map Grid.ofRows
private theorem box12095_14_gram18_run0_eq : (box12095_14_gram17_left.bind (run row12095Orientation.signs 5 0xb09490b3b04340314310)) = box12095_14_gram18_run0 := by decide +kernel

private theorem box12095_14_gram18_run : box12095_14_gram17_left.bind (run row12095Orientation.signs 5 0xb09490b3b04340314310) = box12095_14_gram18_run0 :=
  box12095_14_gram18_run0_eq

def box12095_14_gram18 : Tree 12 := .close 5 0xb09490b3b04340314310
private theorem box12095_14_gram18_checked : box12095_14_gram18.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12095_14_gram18_run (by decide +kernel)

private def box12095_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram17_right.bind (run row12095Orientation.signs 3 0x805484b384b0))).map Grid.toRows)
private def box12095_14_gram19_run0 : Option (Grid 12) := box12095_14_gram19_run0Rows.map Grid.ofRows
private theorem box12095_14_gram19_run0_eq : (box12095_14_gram17_right.bind (run row12095Orientation.signs 3 0x805484b384b0)) = box12095_14_gram19_run0 := by decide +kernel

private theorem box12095_14_gram19_run : box12095_14_gram17_right.bind (run row12095Orientation.signs 3 0x805484b384b0) = box12095_14_gram19_run0 :=
  box12095_14_gram19_run0_eq

def box12095_14_gram19 : Tree 12 := .close 3 0x805484b384b0
private theorem box12095_14_gram19_checked : box12095_14_gram19.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram19_run (by decide +kernel)

def box12095_14_gram17 : Tree 12 := .split 7 0x9041403143104031431093b44031 4 11 (-189198327084816) box12095_14_gram18 box12095_14_gram19
private theorem box12095_14_gram17_checked : box12095_14_gram17.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box12095_14_gram17_run box12095_14_gram17_left_eq box12095_14_gram17_right_eq box12095_14_gram18_checked box12095_14_gram19_checked

def box12095_14_gram15 : Tree 12 := .split 1 0xb073 3 4 (96485009565133) box12095_14_gram16 box12095_14_gram17
private theorem box12095_14_gram15_checked : box12095_14_gram15.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram15_run box12095_14_gram15_left_eq box12095_14_gram15_right_eq box12095_14_gram16_checked box12095_14_gram17_checked

private def box12095_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram14_right.bind (run row12095Orientation.signs 32 0xb8a5b54054bab0545062b540654054bab5a860545043654054ba53b8a840b54054ba504384b0b54053b8a054b583b0735480b540534054837083a043504384b0a3b853b887b3b083b073))).map Grid.toRows)
private def box12095_14_gram20_run0 : Option (Grid 12) := box12095_14_gram20_run0Rows.map Grid.ofRows
private theorem box12095_14_gram20_run0_eq : (box12095_14_gram14_right.bind (run row12095Orientation.signs 32 0xb8a5b54054bab0545062b540654054bab5a860545043654054ba53b8a840b54054ba504384b0b54053b8a054b583b0735480b540534054837083a043504384b0a3b853b887b3b083b073)) = box12095_14_gram20_run0 := by decide +kernel

private def box12095_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram20_run0.bind (run row12095Orientation.signs 5 0xb8a5b54054bab0545062))).map Grid.toRows)
private def box12095_14_gram20_run32 : Option (Grid 12) := box12095_14_gram20_run32Rows.map Grid.ofRows
private theorem box12095_14_gram20_run32_eq : (box12095_14_gram20_run0.bind (run row12095Orientation.signs 5 0xb8a5b54054bab0545062)) = box12095_14_gram20_run32 := by decide +kernel

private theorem box12095_14_gram20_run : box12095_14_gram14_right.bind (run row12095Orientation.signs 37 0xb8a5b54054bab0545062b540654054bab5a860545043654054ba53b8a840b54054ba504384b0b54053b8a054b583b0735480b540534054837083a043504384b0a3b853b887b3b083b073) = box12095_14_gram20_run32 :=
  run_from_eq row12095Orientation.signs 32 5 0xb8a5b54054bab0545062b540654054bab5a860545043654054ba53b8a840b54054ba504384b0b54053b8a054b583b0735480b540534054837083a043504384b0a3b853b887b3b083b073 box12095_14_gram20_run0_eq (box12095_14_gram20_run32_eq)

def box12095_14_gram20 : Tree 12 := .close 37 0xb8a5b54054bab0545062b540654054bab5a860545043654054ba53b8a840b54054ba504384b0b54053b8a054b583b0735480b540534054837083a043504384b0a3b853b887b3b083b073
private theorem box12095_14_gram20_checked : box12095_14_gram20.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram20_run (by decide +kernel)

def box12095_14_gram14 : Tree 12 := .split 0 0x0 3 11 (55356397466414) box12095_14_gram15 box12095_14_gram20
private theorem box12095_14_gram14_checked : box12095_14_gram14.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram14_run box12095_14_gram14_left_eq box12095_14_gram14_right_eq box12095_14_gram15_checked box12095_14_gram20_checked

private def box12095_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram13_right.bind (run row12095Orientation.signs 4 0x80b4b08484ba84b0))).map Grid.toRows)
private def box12095_14_gram21_run0 : Option (Grid 12) := box12095_14_gram21_run0Rows.map Grid.ofRows
private theorem box12095_14_gram21_run0_eq : (box12095_14_gram13_right.bind (run row12095Orientation.signs 4 0x80b4b08484ba84b0)) = box12095_14_gram21_run0 := by decide +kernel

private theorem box12095_14_gram21_run : box12095_14_gram13_right.bind (run row12095Orientation.signs 4 0x80b4b08484ba84b0) = box12095_14_gram21_run0 :=
  box12095_14_gram21_run0_eq

def box12095_14_gram21 : Tree 12 := .close 4 0x80b4b08484ba84b0
private theorem box12095_14_gram21_checked : box12095_14_gram21.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram21_run (by decide +kernel)

def box12095_14_gram13 : Tree 12 := .split 3 0x534050434031 4 11 (-169067232427125) box12095_14_gram14 box12095_14_gram21
private theorem box12095_14_gram13_checked : box12095_14_gram13.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12095_14_gram13_run box12095_14_gram13_left_eq box12095_14_gram13_right_eq box12095_14_gram14_checked box12095_14_gram21_checked

def box12095_14_gram3 : Tree 12 := .split 3 0x708387b3b073 3 4 (73916127129659) box12095_14_gram4 box12095_14_gram13
private theorem box12095_14_gram3_checked : box12095_14_gram3.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram3_run box12095_14_gram3_left_eq box12095_14_gram3_right_eq box12095_14_gram4_checked box12095_14_gram13_checked

private def box12095_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram2_right.bind (run row12095Orientation.signs 10 0x708387b3b38787b363b7b38787b3b693b083b873))).map Grid.toRows)
private def box12095_14_gram22_run0 : Option (Grid 12) := box12095_14_gram22_run0Rows.map Grid.ofRows
private theorem box12095_14_gram22_run0_eq : (box12095_14_gram2_right.bind (run row12095Orientation.signs 10 0x708387b3b38787b363b7b38787b3b693b083b873)) = box12095_14_gram22_run0 := by decide +kernel

private theorem box12095_14_gram22_run : box12095_14_gram2_right.bind (run row12095Orientation.signs 10 0x708387b3b38787b363b7b38787b3b693b083b873) = box12095_14_gram22_run0 :=
  box12095_14_gram22_run0_eq

private def box12095_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram22_run0 0 0 3 4 (73916127129659) false).map Grid.toRows)
private def box12095_14_gram22_left : Option (Grid 12) := box12095_14_gram22_leftRows.map Grid.ofRows
private theorem box12095_14_gram22_left_eq : splitChild? row12095Orientation.signs box12095_14_gram22_run0 0 0 3 4 (73916127129659) false = box12095_14_gram22_left := by decide +kernel

private def box12095_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram22_run0 0 0 3 4 (73916127129659) true).map Grid.toRows)
private def box12095_14_gram22_right : Option (Grid 12) := box12095_14_gram22_rightRows.map Grid.ofRows
private theorem box12095_14_gram22_right_eq : splitChild? row12095Orientation.signs box12095_14_gram22_run0 0 0 3 4 (73916127129659) true = box12095_14_gram22_right := by decide +kernel

private def box12095_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram22_left.bind (run row12095Orientation.signs 2 0xb0734031))).map Grid.toRows)
private def box12095_14_gram23_run0 : Option (Grid 12) := box12095_14_gram23_run0Rows.map Grid.ofRows
private theorem box12095_14_gram23_run0_eq : (box12095_14_gram22_left.bind (run row12095Orientation.signs 2 0xb0734031)) = box12095_14_gram23_run0 := by decide +kernel

private theorem box12095_14_gram23_run : box12095_14_gram22_left.bind (run row12095Orientation.signs 2 0xb0734031) = box12095_14_gram23_run0 :=
  box12095_14_gram23_run0_eq

private def box12095_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram23_run0 0 0 4 11 (-169067232427125) false).map Grid.toRows)
private def box12095_14_gram23_left : Option (Grid 12) := box12095_14_gram23_leftRows.map Grid.ofRows
private theorem box12095_14_gram23_left_eq : splitChild? row12095Orientation.signs box12095_14_gram23_run0 0 0 4 11 (-169067232427125) false = box12095_14_gram23_left := by decide +kernel

private def box12095_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram23_run0 0 0 4 11 (-169067232427125) true).map Grid.toRows)
private def box12095_14_gram23_right : Option (Grid 12) := box12095_14_gram23_rightRows.map Grid.ofRows
private theorem box12095_14_gram23_right_eq : splitChild? row12095Orientation.signs box12095_14_gram23_run0 0 0 4 11 (-169067232427125) true = box12095_14_gram23_right := by decide +kernel

private theorem box12095_14_gram24_run : box12095_14_gram23_left.bind (run row12095Orientation.signs 0 0x0) = box12095_14_gram23_left :=
  run_from_zero row12095Orientation.signs 0 box12095_14_gram23_left

private def box12095_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram23_left 0 0 3 11 (106122509168528) false).map Grid.toRows)
private def box12095_14_gram24_left : Option (Grid 12) := box12095_14_gram24_leftRows.map Grid.ofRows
private theorem box12095_14_gram24_left_eq : splitChild? row12095Orientation.signs box12095_14_gram23_left 0 0 3 11 (106122509168528) false = box12095_14_gram24_left := by decide +kernel

private def box12095_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram23_left 0 0 3 11 (106122509168528) true).map Grid.toRows)
private def box12095_14_gram24_right : Option (Grid 12) := box12095_14_gram24_rightRows.map Grid.ofRows
private theorem box12095_14_gram24_right_eq : splitChild? row12095Orientation.signs box12095_14_gram23_left 0 0 3 11 (106122509168528) true = box12095_14_gram24_right := by decide +kernel

private def box12095_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram24_left.bind (run row12095Orientation.signs 1 0xb073))).map Grid.toRows)
private def box12095_14_gram25_run0 : Option (Grid 12) := box12095_14_gram25_run0Rows.map Grid.ofRows
private theorem box12095_14_gram25_run0_eq : (box12095_14_gram24_left.bind (run row12095Orientation.signs 1 0xb073)) = box12095_14_gram25_run0 := by decide +kernel

private theorem box12095_14_gram25_run : box12095_14_gram24_left.bind (run row12095Orientation.signs 1 0xb073) = box12095_14_gram25_run0 :=
  box12095_14_gram25_run0_eq

private def box12095_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram25_run0 0 0 3 4 (51347244694184) false).map Grid.toRows)
private def box12095_14_gram25_left : Option (Grid 12) := box12095_14_gram25_leftRows.map Grid.ofRows
private theorem box12095_14_gram25_left_eq : splitChild? row12095Orientation.signs box12095_14_gram25_run0 0 0 3 4 (51347244694184) false = box12095_14_gram25_left := by decide +kernel

private def box12095_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram25_run0 0 0 3 4 (51347244694184) true).map Grid.toRows)
private def box12095_14_gram25_right : Option (Grid 12) := box12095_14_gram25_rightRows.map Grid.ofRows
private theorem box12095_14_gram25_right_eq : splitChild? row12095Orientation.signs box12095_14_gram25_run0 0 0 3 4 (51347244694184) true = box12095_14_gram25_right := by decide +kernel

private def box12095_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram25_left.bind (run row12095Orientation.signs 5 0xb08440b3b04384314031))).map Grid.toRows)
private def box12095_14_gram26_run0 : Option (Grid 12) := box12095_14_gram26_run0Rows.map Grid.ofRows
private theorem box12095_14_gram26_run0_eq : (box12095_14_gram25_left.bind (run row12095Orientation.signs 5 0xb08440b3b04384314031)) = box12095_14_gram26_run0 := by decide +kernel

private theorem box12095_14_gram26_run : box12095_14_gram25_left.bind (run row12095Orientation.signs 5 0xb08440b3b04384314031) = box12095_14_gram26_run0 :=
  box12095_14_gram26_run0_eq

def box12095_14_gram26 : Tree 12 := .close 5 0xb08440b3b04384314031
private theorem box12095_14_gram26_checked : box12095_14_gram26.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box12095_14_gram26_run (by decide +kernel)

private def box12095_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram25_right.bind (run row12095Orientation.signs 5 0xb094906490b360434031))).map Grid.toRows)
private def box12095_14_gram27_run0 : Option (Grid 12) := box12095_14_gram27_run0Rows.map Grid.ofRows
private theorem box12095_14_gram27_run0_eq : (box12095_14_gram25_right.bind (run row12095Orientation.signs 5 0xb094906490b360434031)) = box12095_14_gram27_run0 := by decide +kernel

private theorem box12095_14_gram27_run : box12095_14_gram25_right.bind (run row12095Orientation.signs 5 0xb094906490b360434031) = box12095_14_gram27_run0 :=
  box12095_14_gram27_run0_eq

def box12095_14_gram27 : Tree 12 := .close 5 0xb094906490b360434031
private theorem box12095_14_gram27_checked : box12095_14_gram27.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram27_run (by decide +kernel)

def box12095_14_gram25 : Tree 12 := .split 1 0xb073 3 4 (51347244694184) box12095_14_gram26 box12095_14_gram27
private theorem box12095_14_gram25_checked : box12095_14_gram25.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram25_run box12095_14_gram25_left_eq box12095_14_gram25_right_eq box12095_14_gram26_checked box12095_14_gram27_checked

private def box12095_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram24_right.bind (run row12095Orientation.signs 1 0xb873))).map Grid.toRows)
private def box12095_14_gram28_run0 : Option (Grid 12) := box12095_14_gram28_run0Rows.map Grid.ofRows
private theorem box12095_14_gram28_run0_eq : (box12095_14_gram24_right.bind (run row12095Orientation.signs 1 0xb873)) = box12095_14_gram28_run0 := by decide +kernel

private theorem box12095_14_gram28_run : box12095_14_gram24_right.bind (run row12095Orientation.signs 1 0xb873) = box12095_14_gram28_run0 :=
  box12095_14_gram28_run0_eq

def box12095_14_gram28 : Tree 12 := .close 1 0xb873
private theorem box12095_14_gram28_checked : box12095_14_gram28.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram28_run (by decide +kernel)

def box12095_14_gram24 : Tree 12 := .split 0 0x0 3 11 (106122509168528) box12095_14_gram25 box12095_14_gram28
private theorem box12095_14_gram24_checked : box12095_14_gram24.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram24_run box12095_14_gram24_left_eq box12095_14_gram24_right_eq box12095_14_gram25_checked box12095_14_gram28_checked

private def box12095_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram23_right.bind (run row12095Orientation.signs 15 0xb0844083b07370638043604384b0b480b84084ba40b863b7a894b64384b0))).map Grid.toRows)
private def box12095_14_gram29_run0 : Option (Grid 12) := box12095_14_gram29_run0Rows.map Grid.ofRows
private theorem box12095_14_gram29_run0_eq : (box12095_14_gram23_right.bind (run row12095Orientation.signs 15 0xb0844083b07370638043604384b0b480b84084ba40b863b7a894b64384b0)) = box12095_14_gram29_run0 := by decide +kernel

private theorem box12095_14_gram29_run : box12095_14_gram23_right.bind (run row12095Orientation.signs 15 0xb0844083b07370638043604384b0b480b84084ba40b863b7a894b64384b0) = box12095_14_gram29_run0 :=
  box12095_14_gram29_run0_eq

def box12095_14_gram29 : Tree 12 := .close 15 0xb0844083b07370638043604384b0b480b84084ba40b863b7a894b64384b0
private theorem box12095_14_gram29_checked : box12095_14_gram29.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram29_run (by decide +kernel)

def box12095_14_gram23 : Tree 12 := .split 2 0xb0734031 4 11 (-169067232427125) box12095_14_gram24 box12095_14_gram29
private theorem box12095_14_gram23_checked : box12095_14_gram23.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram23_run box12095_14_gram23_left_eq box12095_14_gram23_right_eq box12095_14_gram24_checked box12095_14_gram29_checked

private def box12095_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram22_right.bind (run row12095Orientation.signs 6 0x643161406173634060434031))).map Grid.toRows)
private def box12095_14_gram30_run0 : Option (Grid 12) := box12095_14_gram30_run0Rows.map Grid.ofRows
private theorem box12095_14_gram30_run0_eq : (box12095_14_gram22_right.bind (run row12095Orientation.signs 6 0x643161406173634060434031)) = box12095_14_gram30_run0 := by decide +kernel

private theorem box12095_14_gram30_run : box12095_14_gram22_right.bind (run row12095Orientation.signs 6 0x643161406173634060434031) = box12095_14_gram30_run0 :=
  box12095_14_gram30_run0_eq

def box12095_14_gram30 : Tree 12 := .close 6 0x643161406173634060434031
private theorem box12095_14_gram30_checked : box12095_14_gram30.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram30_run (by decide +kernel)

def box12095_14_gram22 : Tree 12 := .split 10 0x708387b3b38787b363b7b38787b3b693b083b873 3 4 (73916127129659) box12095_14_gram23 box12095_14_gram30
private theorem box12095_14_gram22_checked : box12095_14_gram22.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12095_14_gram22_run box12095_14_gram22_left_eq box12095_14_gram22_right_eq box12095_14_gram23_checked box12095_14_gram30_checked

def box12095_14_gram2 : Tree 12 := .split 0 0x0 3 11 (81934432674119) box12095_14_gram3 box12095_14_gram22
private theorem box12095_14_gram2_checked : box12095_14_gram2.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram2_run box12095_14_gram2_left_eq box12095_14_gram2_right_eq box12095_14_gram3_checked box12095_14_gram22_checked

private def box12095_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram1_right.bind (run row12095Orientation.signs 2 0x84ba84b9))).map Grid.toRows)
private def box12095_14_gram31_run0 : Option (Grid 12) := box12095_14_gram31_run0Rows.map Grid.ofRows
private theorem box12095_14_gram31_run0_eq : (box12095_14_gram1_right.bind (run row12095Orientation.signs 2 0x84ba84b9)) = box12095_14_gram31_run0 := by decide +kernel

private theorem box12095_14_gram31_run : box12095_14_gram1_right.bind (run row12095Orientation.signs 2 0x84ba84b9) = box12095_14_gram31_run0 :=
  box12095_14_gram31_run0_eq

private def box12095_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram31_run0 0 0 3 11 (81934432674119) false).map Grid.toRows)
private def box12095_14_gram31_left : Option (Grid 12) := box12095_14_gram31_leftRows.map Grid.ofRows
private theorem box12095_14_gram31_left_eq : splitChild? row12095Orientation.signs box12095_14_gram31_run0 0 0 3 11 (81934432674119) false = box12095_14_gram31_left := by decide +kernel

private def box12095_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_14_gram31_run0 0 0 3 11 (81934432674119) true).map Grid.toRows)
private def box12095_14_gram31_right : Option (Grid 12) := box12095_14_gram31_rightRows.map Grid.ofRows
private theorem box12095_14_gram31_right_eq : splitChild? row12095Orientation.signs box12095_14_gram31_run0 0 0 3 11 (81934432674119) true = box12095_14_gram31_right := by decide +kernel

private def box12095_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram31_left.bind (run row12095Orientation.signs 4 0x431043b840b8b073))).map Grid.toRows)
private def box12095_14_gram32_run0 : Option (Grid 12) := box12095_14_gram32_run0Rows.map Grid.ofRows
private theorem box12095_14_gram32_run0_eq : (box12095_14_gram31_left.bind (run row12095Orientation.signs 4 0x431043b840b8b073)) = box12095_14_gram32_run0 := by decide +kernel

private theorem box12095_14_gram32_run : box12095_14_gram31_left.bind (run row12095Orientation.signs 4 0x431043b840b8b073) = box12095_14_gram32_run0 :=
  box12095_14_gram32_run0_eq

def box12095_14_gram32 : Tree 12 := .close 4 0x431043b840b8b073
private theorem box12095_14_gram32_checked : box12095_14_gram32.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box12095_14_gram32_run (by decide +kernel)

private def box12095_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram31_right.bind (run row12095Orientation.signs 3 0x80b4b873b073))).map Grid.toRows)
private def box12095_14_gram33_run0 : Option (Grid 12) := box12095_14_gram33_run0Rows.map Grid.ofRows
private theorem box12095_14_gram33_run0_eq : (box12095_14_gram31_right.bind (run row12095Orientation.signs 3 0x80b4b873b073)) = box12095_14_gram33_run0 := by decide +kernel

private theorem box12095_14_gram33_run : box12095_14_gram31_right.bind (run row12095Orientation.signs 3 0x80b4b873b073) = box12095_14_gram33_run0 :=
  box12095_14_gram33_run0_eq

def box12095_14_gram33 : Tree 12 := .close 3 0x80b4b873b073
private theorem box12095_14_gram33_checked : box12095_14_gram33.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram33_run (by decide +kernel)

def box12095_14_gram31 : Tree 12 := .split 2 0x84ba84b9 3 11 (81934432674119) box12095_14_gram32 box12095_14_gram33
private theorem box12095_14_gram31_checked : box12095_14_gram31.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12095_14_gram31_run box12095_14_gram31_left_eq box12095_14_gram31_right_eq box12095_14_gram32_checked box12095_14_gram33_checked

def box12095_14_gram1 : Tree 12 := .split 1 0x4031 4 11 (-128805043111744) box12095_14_gram2 box12095_14_gram31
private theorem box12095_14_gram1_checked : box12095_14_gram1.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12095_14_gram1_run box12095_14_gram1_left_eq box12095_14_gram1_right_eq box12095_14_gram2_checked box12095_14_gram31_checked

private def box12095_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_14_gram0_right.bind (run row12095Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12095_14_gram34_run0 : Option (Grid 12) := box12095_14_gram34_run0Rows.map Grid.ofRows
private theorem box12095_14_gram34_run0_eq : (box12095_14_gram0_right.bind (run row12095Orientation.signs 1 0x3041)) = box12095_14_gram34_run0 := by decide +kernel

private theorem box12095_14_gram34_run : box12095_14_gram0_right.bind (run row12095Orientation.signs 1 0x3041) = box12095_14_gram34_run0 :=
  box12095_14_gram34_run0_eq

def box12095_14_gram34 : Tree 12 := .close 1 0x3041
private theorem box12095_14_gram34_checked : box12095_14_gram34.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box12095_14_gram34_run (by decide +kernel)

def box12095_14_gram0 : Tree 12 := .split 5 0xb387708387b3b693b083 3 4 (119053892000608) box12095_14_gram1 box12095_14_gram34
private theorem box12095_14_gram0_checked : box12095_14_gram0.checkToFrom row12095Orientation.signs (fun _ => false) box12095_14_start = true :=
  Tree.checkToFrom_split_eq box12095_14_gram0_run box12095_14_gram0_left_eq box12095_14_gram0_right_eq box12095_14_gram1_checked box12095_14_gram34_checked

def box12095_14 : CoherenceTree 12 := .box box12095_14_gram0

theorem box12095_14_checked : box12095_14.withAngles row12095Pattern row12095Orientation.signs row12095Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12095Pattern) (s := row12095Orientation.signs) (cuts := row12095Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12095_14_gram0)
    box12095_14_start_eq box12095_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
