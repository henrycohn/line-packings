module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.Bounds

/-! # Gram checks for row 11104 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram0_right.bind (run row11104Orientation.signs 1 0x4365))).map Grid.toRows)
private def box11104_9_gram52_run0 : Option (Grid 12) := box11104_9_gram52_run0Rows.map Grid.ofRows
private theorem box11104_9_gram52_run0_eq : (box11104_9_gram0_right.bind (run row11104Orientation.signs 1 0x4365)) = box11104_9_gram52_run0 := by decide +kernel

private theorem box11104_9_gram52_run : box11104_9_gram0_right.bind (run row11104Orientation.signs 1 0x4365) = box11104_9_gram52_run0 :=
  box11104_9_gram52_run0_eq

private def box11104_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram52_run0 0 0 3 4 (62778091282224) false).map Grid.toRows)
private def box11104_9_gram52_left : Option (Grid 12) := box11104_9_gram52_leftRows.map Grid.ofRows
private theorem box11104_9_gram52_left_eq : splitChild? row11104Orientation.signs box11104_9_gram52_run0 0 0 3 4 (62778091282224) false = box11104_9_gram52_left := by decide +kernel

private def box11104_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram52_run0 0 0 3 4 (62778091282224) true).map Grid.toRows)
private def box11104_9_gram52_right : Option (Grid 12) := box11104_9_gram52_rightRows.map Grid.ofRows
private theorem box11104_9_gram52_right_eq : splitChild? row11104Orientation.signs box11104_9_gram52_run0 0 0 3 4 (62778091282224) true = box11104_9_gram52_right := by decide +kernel

private def box11104_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram52_left.bind (run row11104Orientation.signs 5 0x32102130321032646543))).map Grid.toRows)
private def box11104_9_gram53_run0 : Option (Grid 12) := box11104_9_gram53_run0Rows.map Grid.ofRows
private theorem box11104_9_gram53_run0_eq : (box11104_9_gram52_left.bind (run row11104Orientation.signs 5 0x32102130321032646543)) = box11104_9_gram53_run0 := by decide +kernel

private theorem box11104_9_gram53_run : box11104_9_gram52_left.bind (run row11104Orientation.signs 5 0x32102130321032646543) = box11104_9_gram53_run0 :=
  box11104_9_gram53_run0_eq

private def box11104_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram53_run0 0 0 3 6 (138150453390217) false).map Grid.toRows)
private def box11104_9_gram53_left : Option (Grid 12) := box11104_9_gram53_leftRows.map Grid.ofRows
private theorem box11104_9_gram53_left_eq : splitChild? row11104Orientation.signs box11104_9_gram53_run0 0 0 3 6 (138150453390217) false = box11104_9_gram53_left := by decide +kernel

private def box11104_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram53_run0 0 0 3 6 (138150453390217) true).map Grid.toRows)
private def box11104_9_gram53_right : Option (Grid 12) := box11104_9_gram53_rightRows.map Grid.ofRows
private theorem box11104_9_gram53_right_eq : splitChild? row11104Orientation.signs box11104_9_gram53_run0 0 0 3 6 (138150453390217) true = box11104_9_gram53_right := by decide +kernel

private def box11104_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram53_left.bind (run row11104Orientation.signs 3 0x756272635163))).map Grid.toRows)
private def box11104_9_gram54_run0 : Option (Grid 12) := box11104_9_gram54_run0Rows.map Grid.ofRows
private theorem box11104_9_gram54_run0_eq : (box11104_9_gram53_left.bind (run row11104Orientation.signs 3 0x756272635163)) = box11104_9_gram54_run0 := by decide +kernel

private theorem box11104_9_gram54_run : box11104_9_gram53_left.bind (run row11104Orientation.signs 3 0x756272635163) = box11104_9_gram54_run0 :=
  box11104_9_gram54_run0_eq

private def box11104_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram54_run0 0 0 3 4 (43047749072069) false).map Grid.toRows)
private def box11104_9_gram54_left : Option (Grid 12) := box11104_9_gram54_leftRows.map Grid.ofRows
private theorem box11104_9_gram54_left_eq : splitChild? row11104Orientation.signs box11104_9_gram54_run0 0 0 3 4 (43047749072069) false = box11104_9_gram54_left := by decide +kernel

private def box11104_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram54_run0 0 0 3 4 (43047749072069) true).map Grid.toRows)
private def box11104_9_gram54_right : Option (Grid 12) := box11104_9_gram54_rightRows.map Grid.ofRows
private theorem box11104_9_gram54_right_eq : splitChild? row11104Orientation.signs box11104_9_gram54_run0 0 0 3 4 (43047749072069) true = box11104_9_gram54_right := by decide +kernel

private def box11104_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram54_left.bind (run row11104Orientation.signs 11 0x743275bab5939583726375613240b398936465434031))).map Grid.toRows)
private def box11104_9_gram55_run0 : Option (Grid 12) := box11104_9_gram55_run0Rows.map Grid.ofRows
private theorem box11104_9_gram55_run0_eq : (box11104_9_gram54_left.bind (run row11104Orientation.signs 11 0x743275bab5939583726375613240b398936465434031)) = box11104_9_gram55_run0 := by decide +kernel

private theorem box11104_9_gram55_run : box11104_9_gram54_left.bind (run row11104Orientation.signs 11 0x743275bab5939583726375613240b398936465434031) = box11104_9_gram55_run0 :=
  box11104_9_gram55_run0_eq

private def box11104_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram55_run0 0 0 3 6 (125342942600900) false).map Grid.toRows)
private def box11104_9_gram55_left : Option (Grid 12) := box11104_9_gram55_leftRows.map Grid.ofRows
private theorem box11104_9_gram55_left_eq : splitChild? row11104Orientation.signs box11104_9_gram55_run0 0 0 3 6 (125342942600900) false = box11104_9_gram55_left := by decide +kernel

private def box11104_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram55_run0 0 0 3 6 (125342942600900) true).map Grid.toRows)
private def box11104_9_gram55_right : Option (Grid 12) := box11104_9_gram55_rightRows.map Grid.ofRows
private theorem box11104_9_gram55_right_eq : splitChild? row11104Orientation.signs box11104_9_gram55_run0 0 0 3 6 (125342942600900) true = box11104_9_gram55_right := by decide +kernel

private def box11104_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram55_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa154657372637063b45350435162506260525170217054ba75b83254b5736573516370638753b453504350626052504254ba75b8b573657375638753b453504354ba75b853b8b57375638753b45354ba75b853b8a397b483b183b673b57375638753b45375baa3b953b8b397a376a6749364b57387637563746354637263816360436031))).map Grid.toRows)
private def box11104_9_gram56_run0 : Option (Grid 12) := box11104_9_gram56_run0Rows.map Grid.ofRows
private theorem box11104_9_gram56_run0_eq : (box11104_9_gram55_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa154657372637063b45350435162506260525170217054ba75b83254b5736573516370638753b453504350626052504254ba75b8b573657375638753b453504354ba75b853b8b57375638753b45354ba75b853b8a397b483b183b673b57375638753b45375baa3b953b8b397a376a6749364b57387637563746354637263816360436031)) = box11104_9_gram56_run0 := by decide +kernel

private def box11104_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram56_run0.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa154657372637063b45350435162506260525170217054ba75b83254b5736573516370638753b453504350626052504254ba75b8b573657375638753b453504354ba75b8))).map Grid.toRows)
private def box11104_9_gram56_run32 : Option (Grid 12) := box11104_9_gram56_run32Rows.map Grid.ofRows
private theorem box11104_9_gram56_run32_eq : (box11104_9_gram56_run0.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa154657372637063b45350435162506260525170217054ba75b83254b5736573516370638753b453504350626052504254ba75b8b573657375638753b453504354ba75b8)) = box11104_9_gram56_run32 := by decide +kernel

private def box11104_9_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram56_run32.bind (run row11104Orientation.signs 28 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa1546573))).map Grid.toRows)
private def box11104_9_gram56_run64 : Option (Grid 12) := box11104_9_gram56_run64Rows.map Grid.ofRows
private theorem box11104_9_gram56_run64_eq : (box11104_9_gram56_run32.bind (run row11104Orientation.signs 28 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa1546573)) = box11104_9_gram56_run64 := by decide +kernel

private theorem box11104_9_gram56_run : box11104_9_gram55_left.bind (run row11104Orientation.signs 92 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa154657372637063b45350435162506260525170217054ba75b83254b5736573516370638753b453504350626052504254ba75b8b573657375638753b453504354ba75b853b8b57375638753b45354ba75b853b8a397b483b183b673b57375638753b45375baa3b953b8b397a376a6749364b57387637563746354637263816360436031) = box11104_9_gram56_run64 :=
  run_from_eq row11104Orientation.signs 32 60 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa154657372637063b45350435162506260525170217054ba75b83254b5736573516370638753b453504350626052504254ba75b8b573657375638753b453504354ba75b853b8b57375638753b45354ba75b853b8a397b483b183b673b57375638753b45375baa3b953b8b397a376a6749364b57387637563746354637263816360436031 box11104_9_gram56_run0_eq (run_from_eq row11104Orientation.signs 32 28 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa154657372637063b45350435162506260525170217054ba75b83254b5736573516370638753b453504350626052504254ba75b8b573657375638753b453504354ba75b8 box11104_9_gram56_run32_eq (box11104_9_gram56_run64_eq))

def box11104_9_gram56 : Tree 12 := .close 92 0x21b7b1a6b176b2a5b685a254a154b57365737563726386537153a643a243536265327251a34151702170326061305120321054baa154657372637063b45350435162506260525170217054ba75b83254b5736573516370638753b453504350626052504254ba75b8b573657375638753b453504354ba75b853b8b57375638753b45354ba75b853b8a397b483b183b673b57375638753b45375baa3b953b8b397a376a6749364b57387637563746354637263816360436031
private theorem box11104_9_gram56_checked : box11104_9_gram56.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram56_run (by decide +kernel)

private def box11104_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram55_right.bind (run row11104Orientation.signs 14 0xb376b685869465b3b673845353b8b398b3979364b573756384636543))).map Grid.toRows)
private def box11104_9_gram57_run0 : Option (Grid 12) := box11104_9_gram57_run0Rows.map Grid.ofRows
private theorem box11104_9_gram57_run0_eq : (box11104_9_gram55_right.bind (run row11104Orientation.signs 14 0xb376b685869465b3b673845353b8b398b3979364b573756384636543)) = box11104_9_gram57_run0 := by decide +kernel

private theorem box11104_9_gram57_run : box11104_9_gram55_right.bind (run row11104Orientation.signs 14 0xb376b685869465b3b673845353b8b398b3979364b573756384636543) = box11104_9_gram57_run0 :=
  box11104_9_gram57_run0_eq

def box11104_9_gram57 : Tree 12 := .close 14 0xb376b685869465b3b673845353b8b398b3979364b573756384636543
private theorem box11104_9_gram57_checked : box11104_9_gram57.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram57_run (by decide +kernel)

def box11104_9_gram55 : Tree 12 := .split 11 0x743275bab5939583726375613240b398936465434031 3 6 (125342942600900) box11104_9_gram56 box11104_9_gram57
private theorem box11104_9_gram55_checked : box11104_9_gram55.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram55_run box11104_9_gram55_left_eq box11104_9_gram55_right_eq box11104_9_gram56_checked box11104_9_gram57_checked

private def box11104_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram54_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_9_gram58_run0 : Option (Grid 12) := box11104_9_gram58_run0Rows.map Grid.ofRows
private theorem box11104_9_gram58_run0_eq : (box11104_9_gram54_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_9_gram58_run0 := by decide +kernel

private theorem box11104_9_gram58_run : box11104_9_gram54_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_9_gram58_run0 :=
  box11104_9_gram58_run0_eq

def box11104_9_gram58 : Tree 12 := .close 3 0x432032644031
private theorem box11104_9_gram58_checked : box11104_9_gram58.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram58_run (by decide +kernel)

def box11104_9_gram54 : Tree 12 := .split 3 0x756272635163 3 4 (43047749072069) box11104_9_gram55 box11104_9_gram58
private theorem box11104_9_gram54_checked : box11104_9_gram54.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram54_run box11104_9_gram54_left_eq box11104_9_gram54_right_eq box11104_9_gram55_checked box11104_9_gram58_checked

private def box11104_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram53_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_9_gram59_run0 : Option (Grid 12) := box11104_9_gram59_run0Rows.map Grid.ofRows
private theorem box11104_9_gram59_run0_eq : (box11104_9_gram53_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_9_gram59_run0 := by decide +kernel

private theorem box11104_9_gram59_run : box11104_9_gram53_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_9_gram59_run0 :=
  box11104_9_gram59_run0_eq

def box11104_9_gram59 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_9_gram59_checked : box11104_9_gram59.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram59_run (by decide +kernel)

def box11104_9_gram53 : Tree 12 := .split 5 0x32102130321032646543 3 6 (138150453390217) box11104_9_gram54 box11104_9_gram59
private theorem box11104_9_gram53_checked : box11104_9_gram53.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram53_run box11104_9_gram53_left_eq box11104_9_gram53_right_eq box11104_9_gram54_checked box11104_9_gram59_checked

private def box11104_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram52_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_9_gram60_run0 : Option (Grid 12) := box11104_9_gram60_run0Rows.map Grid.ofRows
private theorem box11104_9_gram60_run0_eq : (box11104_9_gram52_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_9_gram60_run0 := by decide +kernel

private theorem box11104_9_gram60_run : box11104_9_gram52_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_9_gram60_run0 :=
  box11104_9_gram60_run0_eq

def box11104_9_gram60 : Tree 12 := .close 3 0x432032644031
private theorem box11104_9_gram60_checked : box11104_9_gram60.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram60_run (by decide +kernel)

def box11104_9_gram52 : Tree 12 := .split 1 0x4365 3 4 (62778091282224) box11104_9_gram53 box11104_9_gram60
theorem box11104_9_gram52_checked : box11104_9_gram52.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram52_run box11104_9_gram52_left_eq box11104_9_gram52_right_eq box11104_9_gram53_checked box11104_9_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
