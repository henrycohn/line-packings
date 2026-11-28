module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.Bounds

/-! # Gram checks for row 11104 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram0_right.bind (run row11104Orientation.signs 1 0x8463))).map Grid.toRows)
private def box11104_7_gram40_run0 : Option (Grid 12) := box11104_7_gram40_run0Rows.map Grid.ofRows
private theorem box11104_7_gram40_run0_eq : (box11104_7_gram0_right.bind (run row11104Orientation.signs 1 0x8463)) = box11104_7_gram40_run0 := by decide +kernel

private theorem box11104_7_gram40_run : box11104_7_gram0_right.bind (run row11104Orientation.signs 1 0x8463) = box11104_7_gram40_run0 :=
  box11104_7_gram40_run0_eq

private def box11104_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram40_run0 0 0 3 4 (65324933798566) false).map Grid.toRows)
private def box11104_7_gram40_left : Option (Grid 12) := box11104_7_gram40_leftRows.map Grid.ofRows
private theorem box11104_7_gram40_left_eq : splitChild? row11104Orientation.signs box11104_7_gram40_run0 0 0 3 4 (65324933798566) false = box11104_7_gram40_left := by decide +kernel

private def box11104_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram40_run0 0 0 3 4 (65324933798566) true).map Grid.toRows)
private def box11104_7_gram40_right : Option (Grid 12) := box11104_7_gram40_rightRows.map Grid.ofRows
private theorem box11104_7_gram40_right_eq : splitChild? row11104Orientation.signs box11104_7_gram40_run0 0 0 3 4 (65324933798566) true = box11104_7_gram40_right := by decide +kernel

private def box11104_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram40_left.bind (run row11104Orientation.signs 2 0x72613210))).map Grid.toRows)
private def box11104_7_gram41_run0 : Option (Grid 12) := box11104_7_gram41_run0Rows.map Grid.ofRows
private theorem box11104_7_gram41_run0_eq : (box11104_7_gram40_left.bind (run row11104Orientation.signs 2 0x72613210)) = box11104_7_gram41_run0 := by decide +kernel

private theorem box11104_7_gram41_run : box11104_7_gram40_left.bind (run row11104Orientation.signs 2 0x72613210) = box11104_7_gram41_run0 :=
  box11104_7_gram41_run0_eq

private def box11104_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram41_run0 0 0 3 6 (140478785479617) false).map Grid.toRows)
private def box11104_7_gram41_left : Option (Grid 12) := box11104_7_gram41_leftRows.map Grid.ofRows
private theorem box11104_7_gram41_left_eq : splitChild? row11104Orientation.signs box11104_7_gram41_run0 0 0 3 6 (140478785479617) false = box11104_7_gram41_left := by decide +kernel

private def box11104_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram41_run0 0 0 3 6 (140478785479617) true).map Grid.toRows)
private def box11104_7_gram41_right : Option (Grid 12) := box11104_7_gram41_rightRows.map Grid.ofRows
private theorem box11104_7_gram41_right_eq : splitChild? row11104Orientation.signs box11104_7_gram41_run0 0 0 3 6 (140478785479617) true = box11104_7_gram41_right := by decide +kernel

private theorem box11104_7_gram42_run : box11104_7_gram41_left.bind (run row11104Orientation.signs 0 0x0) = box11104_7_gram41_left :=
  run_from_zero row11104Orientation.signs 0 box11104_7_gram41_left

private def box11104_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram41_left 0 0 3 4 (43235767635673) false).map Grid.toRows)
private def box11104_7_gram42_left : Option (Grid 12) := box11104_7_gram42_leftRows.map Grid.ofRows
private theorem box11104_7_gram42_left_eq : splitChild? row11104Orientation.signs box11104_7_gram41_left 0 0 3 4 (43235767635673) false = box11104_7_gram42_left := by decide +kernel

private def box11104_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram41_left 0 0 3 4 (43235767635673) true).map Grid.toRows)
private def box11104_7_gram42_right : Option (Grid 12) := box11104_7_gram42_rightRows.map Grid.ofRows
private theorem box11104_7_gram42_right_eq : splitChild? row11104Orientation.signs box11104_7_gram41_left 0 0 3 4 (43235767635673) true = box11104_7_gram42_right := by decide +kernel

private def box11104_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram42_left.bind (run row11104Orientation.signs 17 0x75627432213075bab5939583b4837263954392433240b398936432646543a3414031))).map Grid.toRows)
private def box11104_7_gram43_run0 : Option (Grid 12) := box11104_7_gram43_run0Rows.map Grid.ofRows
private theorem box11104_7_gram43_run0_eq : (box11104_7_gram42_left.bind (run row11104Orientation.signs 17 0x75627432213075bab5939583b4837263954392433240b398936432646543a3414031)) = box11104_7_gram43_run0 := by decide +kernel

private theorem box11104_7_gram43_run : box11104_7_gram42_left.bind (run row11104Orientation.signs 17 0x75627432213075bab5939583b4837263954392433240b398936432646543a3414031) = box11104_7_gram43_run0 :=
  box11104_7_gram43_run0_eq

private def box11104_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram43_run0 0 0 3 6 (126762383258136) false).map Grid.toRows)
private def box11104_7_gram43_left : Option (Grid 12) := box11104_7_gram43_leftRows.map Grid.ofRows
private theorem box11104_7_gram43_left_eq : splitChild? row11104Orientation.signs box11104_7_gram43_run0 0 0 3 6 (126762383258136) false = box11104_7_gram43_left := by decide +kernel

private def box11104_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram43_run0 0 0 3 6 (126762383258136) true).map Grid.toRows)
private def box11104_7_gram43_right : Option (Grid 12) := box11104_7_gram43_rightRows.map Grid.ofRows
private theorem box11104_7_gram43_right_eq : splitChild? row11104Orientation.signs box11104_7_gram43_run0 0 0 3 6 (126762383258136) true = box11104_7_gram43_right := by decide +kernel

private def box11104_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram43_left.bind (run row11104Orientation.signs 32 0x321032b7b376b2a5a254b6737263b362b621213054ba72b932b6b2a5a254b5737563b453b632653254ba53b8b2a5a254b573b45354ba75b8b297b573b2638753b45375ba54bab197b1a6b493b183b673b5737563a643a2437521b397a397a376a6749364b2738763746372638163516375626532))).map Grid.toRows)
private def box11104_7_gram44_run0 : Option (Grid 12) := box11104_7_gram44_run0Rows.map Grid.ofRows
private theorem box11104_7_gram44_run0_eq : (box11104_7_gram43_left.bind (run row11104Orientation.signs 32 0x321032b7b376b2a5a254b6737263b362b621213054ba72b932b6b2a5a254b5737563b453b632653254ba53b8b2a5a254b573b45354ba75b8b297b573b2638753b45375ba54bab197b1a6b493b183b673b5737563a643a2437521b397a397a376a6749364b2738763746372638163516375626532)) = box11104_7_gram44_run0 := by decide +kernel

private def box11104_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram44_run0.bind (run row11104Orientation.signs 26 0x321032b7b376b2a5a254b6737263b362b621213054ba72b932b6b2a5a254b5737563b453b632653254ba53b8b2a5a254b573b453))).map Grid.toRows)
private def box11104_7_gram44_run32 : Option (Grid 12) := box11104_7_gram44_run32Rows.map Grid.ofRows
private theorem box11104_7_gram44_run32_eq : (box11104_7_gram44_run0.bind (run row11104Orientation.signs 26 0x321032b7b376b2a5a254b6737263b362b621213054ba72b932b6b2a5a254b5737563b453b632653254ba53b8b2a5a254b573b453)) = box11104_7_gram44_run32 := by decide +kernel

private theorem box11104_7_gram44_run : box11104_7_gram43_left.bind (run row11104Orientation.signs 58 0x321032b7b376b2a5a254b6737263b362b621213054ba72b932b6b2a5a254b5737563b453b632653254ba53b8b2a5a254b573b45354ba75b8b297b573b2638753b45375ba54bab197b1a6b493b183b673b5737563a643a2437521b397a397a376a6749364b2738763746372638163516375626532) = box11104_7_gram44_run32 :=
  run_from_eq row11104Orientation.signs 32 26 0x321032b7b376b2a5a254b6737263b362b621213054ba72b932b6b2a5a254b5737563b453b632653254ba53b8b2a5a254b573b45354ba75b8b297b573b2638753b45375ba54bab197b1a6b493b183b673b5737563a643a2437521b397a397a376a6749364b2738763746372638163516375626532 box11104_7_gram44_run0_eq (box11104_7_gram44_run32_eq)

def box11104_7_gram44 : Tree 12 := .close 58 0x321032b7b376b2a5a254b6737263b362b621213054ba72b932b6b2a5a254b5737563b453b632653254ba53b8b2a5a254b573b45354ba75b8b297b573b2638753b45375ba54bab197b1a6b493b183b673b5737563a643a2437521b397a397a376a6749364b2738763746372638163516375626532
private theorem box11104_7_gram44_checked : box11104_7_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box11104_7_gram44_run (by decide +kernel)

private def box11104_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram43_right.bind (run row11104Orientation.signs 14 0xb36565b3b673b573b653653253b8b398b39793643264b57375636543))).map Grid.toRows)
private def box11104_7_gram45_run0 : Option (Grid 12) := box11104_7_gram45_run0Rows.map Grid.ofRows
private theorem box11104_7_gram45_run0_eq : (box11104_7_gram43_right.bind (run row11104Orientation.signs 14 0xb36565b3b673b573b653653253b8b398b39793643264b57375636543)) = box11104_7_gram45_run0 := by decide +kernel

private theorem box11104_7_gram45_run : box11104_7_gram43_right.bind (run row11104Orientation.signs 14 0xb36565b3b673b573b653653253b8b398b39793643264b57375636543) = box11104_7_gram45_run0 :=
  box11104_7_gram45_run0_eq

def box11104_7_gram45 : Tree 12 := .close 14 0xb36565b3b673b573b653653253b8b398b39793643264b57375636543
private theorem box11104_7_gram45_checked : box11104_7_gram45.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram45_run (by decide +kernel)

def box11104_7_gram43 : Tree 12 := .split 17 0x75627432213075bab5939583b4837263954392433240b398936432646543a3414031 3 6 (126762383258136) box11104_7_gram44 box11104_7_gram45
private theorem box11104_7_gram43_checked : box11104_7_gram43.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram43_run box11104_7_gram43_left_eq box11104_7_gram43_right_eq box11104_7_gram44_checked box11104_7_gram45_checked

private def box11104_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram42_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_7_gram46_run0 : Option (Grid 12) := box11104_7_gram46_run0Rows.map Grid.ofRows
private theorem box11104_7_gram46_run0_eq : (box11104_7_gram42_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_7_gram46_run0 := by decide +kernel

private theorem box11104_7_gram46_run : box11104_7_gram42_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_7_gram46_run0 :=
  box11104_7_gram46_run0_eq

def box11104_7_gram46 : Tree 12 := .close 3 0x432032644031
private theorem box11104_7_gram46_checked : box11104_7_gram46.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram46_run (by decide +kernel)

def box11104_7_gram42 : Tree 12 := .split 0 0x0 3 4 (43235767635673) box11104_7_gram43 box11104_7_gram46
private theorem box11104_7_gram42_checked : box11104_7_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram42_run box11104_7_gram42_left_eq box11104_7_gram42_right_eq box11104_7_gram43_checked box11104_7_gram46_checked

private def box11104_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram41_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_7_gram47_run0 : Option (Grid 12) := box11104_7_gram47_run0Rows.map Grid.ofRows
private theorem box11104_7_gram47_run0_eq : (box11104_7_gram41_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_7_gram47_run0 := by decide +kernel

private theorem box11104_7_gram47_run : box11104_7_gram41_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_7_gram47_run0 :=
  box11104_7_gram47_run0_eq

def box11104_7_gram47 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_7_gram47_checked : box11104_7_gram47.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram47_run (by decide +kernel)

def box11104_7_gram41 : Tree 12 := .split 2 0x72613210 3 6 (140478785479617) box11104_7_gram42 box11104_7_gram47
private theorem box11104_7_gram41_checked : box11104_7_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram41_run box11104_7_gram41_left_eq box11104_7_gram41_right_eq box11104_7_gram42_checked box11104_7_gram47_checked

private def box11104_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram40_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_7_gram48_run0 : Option (Grid 12) := box11104_7_gram48_run0Rows.map Grid.ofRows
private theorem box11104_7_gram48_run0_eq : (box11104_7_gram40_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_7_gram48_run0 := by decide +kernel

private theorem box11104_7_gram48_run : box11104_7_gram40_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_7_gram48_run0 :=
  box11104_7_gram48_run0_eq

def box11104_7_gram48 : Tree 12 := .close 3 0x432032644031
private theorem box11104_7_gram48_checked : box11104_7_gram48.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram48_run (by decide +kernel)

def box11104_7_gram40 : Tree 12 := .split 1 0x8463 3 4 (65324933798566) box11104_7_gram41 box11104_7_gram48
theorem box11104_7_gram40_checked : box11104_7_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_7_gram40_run box11104_7_gram40_left_eq box11104_7_gram40_right_eq box11104_7_gram41_checked box11104_7_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
