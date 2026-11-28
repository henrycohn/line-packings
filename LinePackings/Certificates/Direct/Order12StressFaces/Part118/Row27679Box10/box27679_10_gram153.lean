module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram143_right.bind (run row27679Orientation.signs 4 0xb384b19391437341))).map Grid.toRows)
private def box27679_10_gram153_run0 : Option (Grid 12) := box27679_10_gram153_run0Rows.map Grid.ofRows
private theorem box27679_10_gram153_run0_eq : (box27679_10_gram143_right.bind (run row27679Orientation.signs 4 0xb384b19391437341)) = box27679_10_gram153_run0 := by decide +kernel

private theorem box27679_10_gram153_run : box27679_10_gram143_right.bind (run row27679Orientation.signs 4 0xb384b19391437341) = box27679_10_gram153_run0 :=
  box27679_10_gram153_run0_eq

private def box27679_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram153_run0 0 0 1 7 (-70799353198145) false).map Grid.toRows)
private def box27679_10_gram153_left : Option (Grid 12) := box27679_10_gram153_leftRows.map Grid.ofRows
private theorem box27679_10_gram153_left_eq : splitChild? row27679Orientation.signs box27679_10_gram153_run0 0 0 1 7 (-70799353198145) false = box27679_10_gram153_left := by decide +kernel

private def box27679_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram153_run0 0 0 1 7 (-70799353198145) true).map Grid.toRows)
private def box27679_10_gram153_right : Option (Grid 12) := box27679_10_gram153_rightRows.map Grid.ofRows
private theorem box27679_10_gram153_right_eq : splitChild? row27679Orientation.signs box27679_10_gram153_run0 0 0 1 7 (-70799353198145) true = box27679_10_gram153_right := by decide +kernel

private def box27679_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram153_left.bind (run row27679Orientation.signs 11 0x8631a897a3976197a387756376539871974173417031))).map Grid.toRows)
private def box27679_10_gram154_run0 : Option (Grid 12) := box27679_10_gram154_run0Rows.map Grid.ofRows
private theorem box27679_10_gram154_run0_eq : (box27679_10_gram153_left.bind (run row27679Orientation.signs 11 0x8631a897a3976197a387756376539871974173417031)) = box27679_10_gram154_run0 := by decide +kernel

private theorem box27679_10_gram154_run : box27679_10_gram153_left.bind (run row27679Orientation.signs 11 0x8631a897a3976197a387756376539871974173417031) = box27679_10_gram154_run0 :=
  box27679_10_gram154_run0_eq

private def box27679_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram154_run0 0 0 3 4 (141653460223802) false).map Grid.toRows)
private def box27679_10_gram154_left : Option (Grid 12) := box27679_10_gram154_leftRows.map Grid.ofRows
private theorem box27679_10_gram154_left_eq : splitChild? row27679Orientation.signs box27679_10_gram154_run0 0 0 3 4 (141653460223802) false = box27679_10_gram154_left := by decide +kernel

private def box27679_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram154_run0 0 0 3 4 (141653460223802) true).map Grid.toRows)
private def box27679_10_gram154_right : Option (Grid 12) := box27679_10_gram154_rightRows.map Grid.ofRows
private theorem box27679_10_gram154_right_eq : splitChild? row27679Orientation.signs box27679_10_gram154_run0 0 0 3 4 (141653460223802) true = box27679_10_gram154_right := by decide +kernel

private def box27679_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram154_left.bind (run row27679Orientation.signs 32 0xa39575a3957154715341a39575a3a973a387a187a895a9738573b67186719571857185baa897a397619775a3987376329871b571547197413270a397a38775a3b193817398439143734170414031))).map Grid.toRows)
private def box27679_10_gram155_run0 : Option (Grid 12) := box27679_10_gram155_run0Rows.map Grid.ofRows
private theorem box27679_10_gram155_run0_eq : (box27679_10_gram154_left.bind (run row27679Orientation.signs 32 0xa39575a3957154715341a39575a3a973a387a187a895a9738573b67186719571857185baa897a397619775a3987376329871b571547197413270a397a38775a3b193817398439143734170414031)) = box27679_10_gram155_run0 := by decide +kernel

private def box27679_10_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram155_run0.bind (run row27679Orientation.signs 7 0xa39575a3957154715341a39575a3))).map Grid.toRows)
private def box27679_10_gram155_run32 : Option (Grid 12) := box27679_10_gram155_run32Rows.map Grid.ofRows
private theorem box27679_10_gram155_run32_eq : (box27679_10_gram155_run0.bind (run row27679Orientation.signs 7 0xa39575a3957154715341a39575a3)) = box27679_10_gram155_run32 := by decide +kernel

private theorem box27679_10_gram155_run : box27679_10_gram154_left.bind (run row27679Orientation.signs 39 0xa39575a3957154715341a39575a3a973a387a187a895a9738573b67186719571857185baa897a397619775a3987376329871b571547197413270a397a38775a3b193817398439143734170414031) = box27679_10_gram155_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0xa39575a3957154715341a39575a3a973a387a187a895a9738573b67186719571857185baa897a397619775a3987376329871b571547197413270a397a38775a3b193817398439143734170414031 box27679_10_gram155_run0_eq (box27679_10_gram155_run32_eq)

private def box27679_10_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram155_run32 0 0 1 7 (-75438716631535) false).map Grid.toRows)
private def box27679_10_gram155_left : Option (Grid 12) := box27679_10_gram155_leftRows.map Grid.ofRows
private theorem box27679_10_gram155_left_eq : splitChild? row27679Orientation.signs box27679_10_gram155_run32 0 0 1 7 (-75438716631535) false = box27679_10_gram155_left := by decide +kernel

private def box27679_10_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram155_run32 0 0 1 7 (-75438716631535) true).map Grid.toRows)
private def box27679_10_gram155_right : Option (Grid 12) := box27679_10_gram155_rightRows.map Grid.ofRows
private theorem box27679_10_gram155_right_eq : splitChild? row27679Orientation.signs box27679_10_gram155_run32 0 0 1 7 (-75438716631535) true = box27679_10_gram155_right := by decide +kernel

private def box27679_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram155_left.bind (run row27679Orientation.signs 32 0x106363726072768160515031327063b953a76197b387b796759661a5a17575a3b683a67386737632b7817681957150417031327086b963b9b398a387a1877596a395617575a38193b683a973987386737632a87195719741734153417041))).map Grid.toRows)
private def box27679_10_gram156_run0 : Option (Grid 12) := box27679_10_gram156_run0Rows.map Grid.ofRows
private theorem box27679_10_gram156_run0_eq : (box27679_10_gram155_left.bind (run row27679Orientation.signs 32 0x106363726072768160515031327063b953a76197b387b796759661a5a17575a3b683a67386737632b7817681957150417031327086b963b9b398a387a1877596a395617575a38193b683a973987386737632a87195719741734153417041)) = box27679_10_gram156_run0 := by decide +kernel

private def box27679_10_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram156_run0.bind (run row27679Orientation.signs 15 0x106363726072768160515031327063b953a76197b387b796759661a5a175))).map Grid.toRows)
private def box27679_10_gram156_run32 : Option (Grid 12) := box27679_10_gram156_run32Rows.map Grid.ofRows
private theorem box27679_10_gram156_run32_eq : (box27679_10_gram156_run0.bind (run row27679Orientation.signs 15 0x106363726072768160515031327063b953a76197b387b796759661a5a175)) = box27679_10_gram156_run32 := by decide +kernel

private theorem box27679_10_gram156_run : box27679_10_gram155_left.bind (run row27679Orientation.signs 47 0x106363726072768160515031327063b953a76197b387b796759661a5a17575a3b683a67386737632b7817681957150417031327086b963b9b398a387a1877596a395617575a38193b683a973987386737632a87195719741734153417041) = box27679_10_gram156_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x106363726072768160515031327063b953a76197b387b796759661a5a17575a3b683a67386737632b7817681957150417031327086b963b9b398a387a1877596a395617575a38193b683a973987386737632a87195719741734153417041 box27679_10_gram156_run0_eq (box27679_10_gram156_run32_eq)

def box27679_10_gram156 : Tree 12 := .close 47 0x106363726072768160515031327063b953a76197b387b796759661a5a17575a3b683a67386737632b7817681957150417031327086b963b9b398a387a1877596a395617575a38193b683a973987386737632a87195719741734153417041
private theorem box27679_10_gram156_checked : box27679_10_gram156.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram155_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram156_run (by decide +kernel)

private def box27679_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram155_right.bind (run row27679Orientation.signs 21 0x7541543153a77596a39575a3a973763295713270a397a387759675a37632a87195719741734153417041))).map Grid.toRows)
private def box27679_10_gram157_run0 : Option (Grid 12) := box27679_10_gram157_run0Rows.map Grid.ofRows
private theorem box27679_10_gram157_run0_eq : (box27679_10_gram155_right.bind (run row27679Orientation.signs 21 0x7541543153a77596a39575a3a973763295713270a397a387759675a37632a87195719741734153417041)) = box27679_10_gram157_run0 := by decide +kernel

private theorem box27679_10_gram157_run : box27679_10_gram155_right.bind (run row27679Orientation.signs 21 0x7541543153a77596a39575a3a973763295713270a397a387759675a37632a87195719741734153417041) = box27679_10_gram157_run0 :=
  box27679_10_gram157_run0_eq

def box27679_10_gram157 : Tree 12 := .close 21 0x7541543153a77596a39575a3a973763295713270a397a387759675a37632a87195719741734153417041
private theorem box27679_10_gram157_checked : box27679_10_gram157.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram155_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram157_run (by decide +kernel)

def box27679_10_gram155 : Tree 12 := .split 39 0xa39575a3957154715341a39575a3a973a387a187a895a9738573b67186719571857185baa897a397619775a3987376329871b571547197413270a397a38775a3b193817398439143734170414031 1 7 (-75438716631535) box27679_10_gram156 box27679_10_gram157
private theorem box27679_10_gram155_checked : box27679_10_gram155.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram154_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram155_run box27679_10_gram155_left_eq box27679_10_gram155_right_eq box27679_10_gram156_checked box27679_10_gram157_checked

private def box27679_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram154_right.bind (run row27679Orientation.signs 32 0x547175a35341a387a187a895a97385739571547185baa387a89575a3a973b5719571857185baa387a897a39775a3b7819871b57197413270a397a38775a3b1938193817398439143734170414031))).map Grid.toRows)
private def box27679_10_gram158_run0 : Option (Grid 12) := box27679_10_gram158_run0Rows.map Grid.ofRows
private theorem box27679_10_gram158_run0_eq : (box27679_10_gram154_right.bind (run row27679Orientation.signs 32 0x547175a35341a387a187a895a97385739571547185baa387a89575a3a973b5719571857185baa387a897a39775a3b7819871b57197413270a397a38775a3b1938193817398439143734170414031)) = box27679_10_gram158_run0 := by decide +kernel

private def box27679_10_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram158_run0.bind (run row27679Orientation.signs 7 0x547175a35341a387a187a895a973))).map Grid.toRows)
private def box27679_10_gram158_run32 : Option (Grid 12) := box27679_10_gram158_run32Rows.map Grid.ofRows
private theorem box27679_10_gram158_run32_eq : (box27679_10_gram158_run0.bind (run row27679Orientation.signs 7 0x547175a35341a387a187a895a973)) = box27679_10_gram158_run32 := by decide +kernel

private theorem box27679_10_gram158_run : box27679_10_gram154_right.bind (run row27679Orientation.signs 39 0x547175a35341a387a187a895a97385739571547185baa387a89575a3a973b5719571857185baa387a897a39775a3b7819871b57197413270a397a38775a3b1938193817398439143734170414031) = box27679_10_gram158_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x547175a35341a387a187a895a97385739571547185baa387a89575a3a973b5719571857185baa387a897a39775a3b7819871b57197413270a397a38775a3b1938193817398439143734170414031 box27679_10_gram158_run0_eq (box27679_10_gram158_run32_eq)

private def box27679_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram158_run32 0 0 1 7 (-75438716631535) false).map Grid.toRows)
private def box27679_10_gram158_left : Option (Grid 12) := box27679_10_gram158_leftRows.map Grid.ofRows
private theorem box27679_10_gram158_left_eq : splitChild? row27679Orientation.signs box27679_10_gram158_run32 0 0 1 7 (-75438716631535) false = box27679_10_gram158_left := by decide +kernel

private def box27679_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram158_run32 0 0 1 7 (-75438716631535) true).map Grid.toRows)
private def box27679_10_gram158_right : Option (Grid 12) := box27679_10_gram158_rightRows.map Grid.ofRows
private theorem box27679_10_gram158_right_eq : splitChild? row27679Orientation.signs box27679_10_gram158_run32 0 0 1 7 (-75438716631535) true = box27679_10_gram158_right := by decide +kernel

private def box27679_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram158_left.bind (run row27679Orientation.signs 24 0x543153a77596a39575a3a973763295715471537153413270a3877596a39575a37632a871957154719741734153417041))).map Grid.toRows)
private def box27679_10_gram159_run0 : Option (Grid 12) := box27679_10_gram159_run0Rows.map Grid.ofRows
private theorem box27679_10_gram159_run0_eq : (box27679_10_gram158_left.bind (run row27679Orientation.signs 24 0x543153a77596a39575a3a973763295715471537153413270a3877596a39575a37632a871957154719741734153417041)) = box27679_10_gram159_run0 := by decide +kernel

private theorem box27679_10_gram159_run : box27679_10_gram158_left.bind (run row27679Orientation.signs 24 0x543153a77596a39575a3a973763295715471537153413270a3877596a39575a37632a871957154719741734153417041) = box27679_10_gram159_run0 :=
  box27679_10_gram159_run0_eq

def box27679_10_gram159 : Tree 12 := .close 24 0x543153a77596a39575a3a973763295715471537153413270a3877596a39575a37632a871957154719741734153417041
private theorem box27679_10_gram159_checked : box27679_10_gram159.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram158_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram159_run (by decide +kernel)

private def box27679_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram158_right.bind (run row27679Orientation.signs 31 0x51a7a18775967196957661a57695a175976575a3a67376329571537153413270a3976197a387a187759675a381737632a871957154719741734153417041))).map Grid.toRows)
private def box27679_10_gram160_run0 : Option (Grid 12) := box27679_10_gram160_run0Rows.map Grid.ofRows
private theorem box27679_10_gram160_run0_eq : (box27679_10_gram158_right.bind (run row27679Orientation.signs 31 0x51a7a18775967196957661a57695a175976575a3a67376329571537153413270a3976197a387a187759675a381737632a871957154719741734153417041)) = box27679_10_gram160_run0 := by decide +kernel

private theorem box27679_10_gram160_run : box27679_10_gram158_right.bind (run row27679Orientation.signs 31 0x51a7a18775967196957661a57695a175976575a3a67376329571537153413270a3976197a387a187759675a381737632a871957154719741734153417041) = box27679_10_gram160_run0 :=
  box27679_10_gram160_run0_eq

def box27679_10_gram160 : Tree 12 := .close 31 0x51a7a18775967196957661a57695a175976575a3a67376329571537153413270a3976197a387a187759675a381737632a871957154719741734153417041
private theorem box27679_10_gram160_checked : box27679_10_gram160.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram158_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram160_run (by decide +kernel)

def box27679_10_gram158 : Tree 12 := .split 39 0x547175a35341a387a187a895a97385739571547185baa387a89575a3a973b5719571857185baa387a897a39775a3b7819871b57197413270a397a38775a3b1938193817398439143734170414031 1 7 (-75438716631535) box27679_10_gram159 box27679_10_gram160
private theorem box27679_10_gram158_checked : box27679_10_gram158.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram154_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram158_run box27679_10_gram158_left_eq box27679_10_gram158_right_eq box27679_10_gram159_checked box27679_10_gram160_checked

def box27679_10_gram154 : Tree 12 := .split 11 0x8631a897a3976197a387756376539871974173417031 3 4 (141653460223802) box27679_10_gram155 box27679_10_gram158
private theorem box27679_10_gram154_checked : box27679_10_gram154.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram153_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram154_run box27679_10_gram154_left_eq box27679_10_gram154_right_eq box27679_10_gram155_checked box27679_10_gram158_checked

private def box27679_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram153_right.bind (run row27679Orientation.signs 10 0xb57175a3a387a8b7a3977653b781974173417031))).map Grid.toRows)
private def box27679_10_gram161_run0 : Option (Grid 12) := box27679_10_gram161_run0Rows.map Grid.ofRows
private theorem box27679_10_gram161_run0_eq : (box27679_10_gram153_right.bind (run row27679Orientation.signs 10 0xb57175a3a387a8b7a3977653b781974173417031)) = box27679_10_gram161_run0 := by decide +kernel

private theorem box27679_10_gram161_run : box27679_10_gram153_right.bind (run row27679Orientation.signs 10 0xb57175a3a387a8b7a3977653b781974173417031) = box27679_10_gram161_run0 :=
  box27679_10_gram161_run0_eq

private def box27679_10_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram161_run0 0 0 3 4 (141653460223802) false).map Grid.toRows)
private def box27679_10_gram161_left : Option (Grid 12) := box27679_10_gram161_leftRows.map Grid.ofRows
private theorem box27679_10_gram161_left_eq : splitChild? row27679Orientation.signs box27679_10_gram161_run0 0 0 3 4 (141653460223802) false = box27679_10_gram161_left := by decide +kernel

private def box27679_10_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram161_run0 0 0 3 4 (141653460223802) true).map Grid.toRows)
private def box27679_10_gram161_right : Option (Grid 12) := box27679_10_gram161_rightRows.map Grid.ofRows
private theorem box27679_10_gram161_right_eq : splitChild? row27679Orientation.signs box27679_10_gram161_run0 0 0 3 4 (141653460223802) true = box27679_10_gram161_right := by decide +kernel

private def box27679_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram161_left.bind (run row27679Orientation.signs 25 0xa387a871a3976197a187a895a17575a3a9738573763298719571857154719741327085baa387817398439143734170414031))).map Grid.toRows)
private def box27679_10_gram162_run0 : Option (Grid 12) := box27679_10_gram162_run0Rows.map Grid.ofRows
private theorem box27679_10_gram162_run0_eq : (box27679_10_gram161_left.bind (run row27679Orientation.signs 25 0xa387a871a3976197a187a895a17575a3a9738573763298719571857154719741327085baa387817398439143734170414031)) = box27679_10_gram162_run0 := by decide +kernel

private theorem box27679_10_gram162_run : box27679_10_gram161_left.bind (run row27679Orientation.signs 25 0xa387a871a3976197a187a895a17575a3a9738573763298719571857154719741327085baa387817398439143734170414031) = box27679_10_gram162_run0 :=
  box27679_10_gram162_run0_eq

private def box27679_10_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram162_run0 0 0 1 7 (-66159989764756) false).map Grid.toRows)
private def box27679_10_gram162_left : Option (Grid 12) := box27679_10_gram162_leftRows.map Grid.ofRows
private theorem box27679_10_gram162_left_eq : splitChild? row27679Orientation.signs box27679_10_gram162_run0 0 0 1 7 (-66159989764756) false = box27679_10_gram162_left := by decide +kernel

private def box27679_10_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram162_run0 0 0 1 7 (-66159989764756) true).map Grid.toRows)
private def box27679_10_gram162_right : Option (Grid 12) := box27679_10_gram162_rightRows.map Grid.ofRows
private theorem box27679_10_gram162_right_eq : splitChild? row27679Orientation.signs box27679_10_gram162_run0 0 0 1 7 (-66159989764756) true = box27679_10_gram162_right := by decide +kernel

private def box27679_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram162_left.bind (run row27679Orientation.signs 24 0x753153a77596957675a376327681867195715371327086b9a397a387617575a3987381737632b6719741734153417041))).map Grid.toRows)
private def box27679_10_gram163_run0 : Option (Grid 12) := box27679_10_gram163_run0Rows.map Grid.ofRows
private theorem box27679_10_gram163_run0_eq : (box27679_10_gram162_left.bind (run row27679Orientation.signs 24 0x753153a77596957675a376327681867195715371327086b9a397a387617575a3987381737632b6719741734153417041)) = box27679_10_gram163_run0 := by decide +kernel

private theorem box27679_10_gram163_run : box27679_10_gram162_left.bind (run row27679Orientation.signs 24 0x753153a77596957675a376327681867195715371327086b9a397a387617575a3987381737632b6719741734153417041) = box27679_10_gram163_run0 :=
  box27679_10_gram163_run0_eq

def box27679_10_gram163 : Tree 12 := .close 24 0x753153a77596957675a376327681867195715371327086b9a397a387617575a3987381737632b6719741734153417041
private theorem box27679_10_gram163_checked : box27679_10_gram163.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram162_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram163_run (by decide +kernel)

private def box27679_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram162_right.bind (run row27679Orientation.signs 13 0x719661a5a165a67376323270a3976197a1878173974173417041))).map Grid.toRows)
private def box27679_10_gram164_run0 : Option (Grid 12) := box27679_10_gram164_run0Rows.map Grid.ofRows
private theorem box27679_10_gram164_run0_eq : (box27679_10_gram162_right.bind (run row27679Orientation.signs 13 0x719661a5a165a67376323270a3976197a1878173974173417041)) = box27679_10_gram164_run0 := by decide +kernel

private theorem box27679_10_gram164_run : box27679_10_gram162_right.bind (run row27679Orientation.signs 13 0x719661a5a165a67376323270a3976197a1878173974173417041) = box27679_10_gram164_run0 :=
  box27679_10_gram164_run0_eq

def box27679_10_gram164 : Tree 12 := .close 13 0x719661a5a165a67376323270a3976197a1878173974173417041
private theorem box27679_10_gram164_checked : box27679_10_gram164.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram162_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram164_run (by decide +kernel)

def box27679_10_gram162 : Tree 12 := .split 25 0xa387a871a3976197a187a895a17575a3a9738573763298719571857154719741327085baa387817398439143734170414031 1 7 (-66159989764756) box27679_10_gram163 box27679_10_gram164
private theorem box27679_10_gram162_checked : box27679_10_gram162.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram161_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram162_run box27679_10_gram162_left_eq box27679_10_gram162_right_eq box27679_10_gram163_checked box27679_10_gram164_checked

private def box27679_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram161_right.bind (run row27679Orientation.signs 28 0x75a3a387a871a187a895a17575a3a9739571857185baa397a387a89575a3a9739871957185719741327085baa38798439143734170414031))).map Grid.toRows)
private def box27679_10_gram165_run0 : Option (Grid 12) := box27679_10_gram165_run0Rows.map Grid.ofRows
private theorem box27679_10_gram165_run0_eq : (box27679_10_gram161_right.bind (run row27679Orientation.signs 28 0x75a3a387a871a187a895a17575a3a9739571857185baa397a387a89575a3a9739871957185719741327085baa38798439143734170414031)) = box27679_10_gram165_run0 := by decide +kernel

private theorem box27679_10_gram165_run : box27679_10_gram161_right.bind (run row27679Orientation.signs 28 0x75a3a387a871a187a895a17575a3a9739571857185baa397a387a89575a3a9739871957185719741327085baa38798439143734170414031) = box27679_10_gram165_run0 :=
  box27679_10_gram165_run0_eq

private def box27679_10_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram165_run0 0 0 1 7 (-66159989764756) false).map Grid.toRows)
private def box27679_10_gram165_left : Option (Grid 12) := box27679_10_gram165_leftRows.map Grid.ofRows
private theorem box27679_10_gram165_left_eq : splitChild? row27679Orientation.signs box27679_10_gram165_run0 0 0 1 7 (-66159989764756) false = box27679_10_gram165_left := by decide +kernel

private def box27679_10_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram165_run0 0 0 1 7 (-66159989764756) true).map Grid.toRows)
private def box27679_10_gram165_right : Option (Grid 12) := box27679_10_gram165_rightRows.map Grid.ofRows
private theorem box27679_10_gram165_right_eq : splitChild? row27679Orientation.signs box27679_10_gram165_run0 0 0 1 7 (-66159989764756) true = box27679_10_gram165_right := by decide +kernel

private def box27679_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram165_left.bind (run row27679Orientation.signs 19 0x71966175976576a375a3a6537632537153413270a397a3877596763295715471974173417041))).map Grid.toRows)
private def box27679_10_gram166_run0 : Option (Grid 12) := box27679_10_gram166_run0Rows.map Grid.ofRows
private theorem box27679_10_gram166_run0_eq : (box27679_10_gram165_left.bind (run row27679Orientation.signs 19 0x71966175976576a375a3a6537632537153413270a397a3877596763295715471974173417041)) = box27679_10_gram166_run0 := by decide +kernel

private theorem box27679_10_gram166_run : box27679_10_gram165_left.bind (run row27679Orientation.signs 19 0x71966175976576a375a3a6537632537153413270a397a3877596763295715471974173417041) = box27679_10_gram166_run0 :=
  box27679_10_gram166_run0_eq

def box27679_10_gram166 : Tree 12 := .close 19 0x71966175976576a375a3a6537632537153413270a397a3877596763295715471974173417041
private theorem box27679_10_gram166_checked : box27679_10_gram166.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram165_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram166_run (by decide +kernel)

private def box27679_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram165_right.bind (run row27679Orientation.signs 31 0x917676a561a5a6759765a16576a375a3a67361737563a65376329571537153413270a397a387a1877596957675a381737632957154715371974173417041))).map Grid.toRows)
private def box27679_10_gram167_run0 : Option (Grid 12) := box27679_10_gram167_run0Rows.map Grid.ofRows
private theorem box27679_10_gram167_run0_eq : (box27679_10_gram165_right.bind (run row27679Orientation.signs 31 0x917676a561a5a6759765a16576a375a3a67361737563a65376329571537153413270a397a387a1877596957675a381737632957154715371974173417041)) = box27679_10_gram167_run0 := by decide +kernel

private theorem box27679_10_gram167_run : box27679_10_gram165_right.bind (run row27679Orientation.signs 31 0x917676a561a5a6759765a16576a375a3a67361737563a65376329571537153413270a397a387a1877596957675a381737632957154715371974173417041) = box27679_10_gram167_run0 :=
  box27679_10_gram167_run0_eq

def box27679_10_gram167 : Tree 12 := .close 31 0x917676a561a5a6759765a16576a375a3a67361737563a65376329571537153413270a397a387a1877596957675a381737632957154715371974173417041
private theorem box27679_10_gram167_checked : box27679_10_gram167.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram165_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram167_run (by decide +kernel)

def box27679_10_gram165 : Tree 12 := .split 28 0x75a3a387a871a187a895a17575a3a9739571857185baa397a387a89575a3a9739871957185719741327085baa38798439143734170414031 1 7 (-66159989764756) box27679_10_gram166 box27679_10_gram167
private theorem box27679_10_gram165_checked : box27679_10_gram165.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram161_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram165_run box27679_10_gram165_left_eq box27679_10_gram165_right_eq box27679_10_gram166_checked box27679_10_gram167_checked

def box27679_10_gram161 : Tree 12 := .split 10 0xb57175a3a387a8b7a3977653b781974173417031 3 4 (141653460223802) box27679_10_gram162 box27679_10_gram165
private theorem box27679_10_gram161_checked : box27679_10_gram161.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram153_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram161_run box27679_10_gram161_left_eq box27679_10_gram161_right_eq box27679_10_gram162_checked box27679_10_gram165_checked

def box27679_10_gram153 : Tree 12 := .split 4 0xb384b19391437341 1 7 (-70799353198145) box27679_10_gram154 box27679_10_gram161
theorem box27679_10_gram153_checked : box27679_10_gram153.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram143_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram153_run box27679_10_gram153_left_eq box27679_10_gram153_right_eq box27679_10_gram154_checked box27679_10_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
