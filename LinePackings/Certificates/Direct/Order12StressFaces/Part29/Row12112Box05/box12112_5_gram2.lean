module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram1_left.bind (run row12112Orientation.signs 8 0x32606032326060323260b26360326130))).map Grid.toRows)
private def box12112_5_gram2_run0 : Option (Grid 12) := box12112_5_gram2_run0Rows.map Grid.ofRows
private theorem box12112_5_gram2_run0_eq : (box12112_5_gram1_left.bind (run row12112Orientation.signs 8 0x32606032326060323260b26360326130)) = box12112_5_gram2_run0 := by decide +kernel

private theorem box12112_5_gram2_run : box12112_5_gram1_left.bind (run row12112Orientation.signs 8 0x32606032326060323260b26360326130) = box12112_5_gram2_run0 :=
  box12112_5_gram2_run0_eq

private def box12112_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram2_run0 0 0 2 8 (-110593422978630) false).map Grid.toRows)
private def box12112_5_gram2_left : Option (Grid 12) := box12112_5_gram2_leftRows.map Grid.ofRows
private theorem box12112_5_gram2_left_eq : splitChild? row12112Orientation.signs box12112_5_gram2_run0 0 0 2 8 (-110593422978630) false = box12112_5_gram2_left := by decide +kernel

private def box12112_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram2_run0 0 0 2 8 (-110593422978630) true).map Grid.toRows)
private def box12112_5_gram2_right : Option (Grid 12) := box12112_5_gram2_rightRows.map Grid.ofRows
private theorem box12112_5_gram2_right_eq : splitChild? row12112Orientation.signs box12112_5_gram2_run0 0 0 2 8 (-110593422978630) true = box12112_5_gram2_right := by decide +kernel

private def box12112_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_5_gram3_run0 : Option (Grid 12) := box12112_5_gram3_run0Rows.map Grid.ofRows
private theorem box12112_5_gram3_run0_eq : (box12112_5_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_5_gram3_run0 := by decide +kernel

private theorem box12112_5_gram3_run : box12112_5_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_5_gram3_run0 :=
  box12112_5_gram3_run0_eq

private def box12112_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram3_run0 0 0 3 6 (-133624624793258) false).map Grid.toRows)
private def box12112_5_gram3_left : Option (Grid 12) := box12112_5_gram3_leftRows.map Grid.ofRows
private theorem box12112_5_gram3_left_eq : splitChild? row12112Orientation.signs box12112_5_gram3_run0 0 0 3 6 (-133624624793258) false = box12112_5_gram3_left := by decide +kernel

private def box12112_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram3_run0 0 0 3 6 (-133624624793258) true).map Grid.toRows)
private def box12112_5_gram3_right : Option (Grid 12) := box12112_5_gram3_rightRows.map Grid.ofRows
private theorem box12112_5_gram3_right_eq : splitChild? row12112Orientation.signs box12112_5_gram3_run0 0 0 3 6 (-133624624793258) true = box12112_5_gram3_right := by decide +kernel

private def box12112_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram3_left.bind (run row12112Orientation.signs 15 0x729692767683639872989287928693767683728386738273726386323260))).map Grid.toRows)
private def box12112_5_gram4_run0 : Option (Grid 12) := box12112_5_gram4_run0Rows.map Grid.ofRows
private theorem box12112_5_gram4_run0_eq : (box12112_5_gram3_left.bind (run row12112Orientation.signs 15 0x729692767683639872989287928693767683728386738273726386323260)) = box12112_5_gram4_run0 := by decide +kernel

private theorem box12112_5_gram4_run : box12112_5_gram3_left.bind (run row12112Orientation.signs 15 0x729692767683639872989287928693767683728386738273726386323260) = box12112_5_gram4_run0 :=
  box12112_5_gram4_run0_eq

def box12112_5_gram4 : Tree 12 := .close 15 0x729692767683639872989287928693767683728386738273726386323260
private theorem box12112_5_gram4_checked : box12112_5_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram4_run (by decide +kernel)

private def box12112_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_5_gram5_run0 : Option (Grid 12) := box12112_5_gram5_run0Rows.map Grid.ofRows
private theorem box12112_5_gram5_run0_eq : (box12112_5_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_5_gram5_run0 := by decide +kernel

private theorem box12112_5_gram5_run : box12112_5_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_5_gram5_run0 :=
  box12112_5_gram5_run0_eq

private def box12112_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram5_run0 0 0 2 8 (-157744806918971) false).map Grid.toRows)
private def box12112_5_gram5_left : Option (Grid 12) := box12112_5_gram5_leftRows.map Grid.ofRows
private theorem box12112_5_gram5_left_eq : splitChild? row12112Orientation.signs box12112_5_gram5_run0 0 0 2 8 (-157744806918971) false = box12112_5_gram5_left := by decide +kernel

private def box12112_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram5_run0 0 0 2 8 (-157744806918971) true).map Grid.toRows)
private def box12112_5_gram5_right : Option (Grid 12) := box12112_5_gram5_rightRows.map Grid.ofRows
private theorem box12112_5_gram5_right_eq : splitChild? row12112Orientation.signs box12112_5_gram5_run0 0 0 2 8 (-157744806918971) true = box12112_5_gram5_right := by decide +kernel

private def box12112_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram5_left.bind (run row12112Orientation.signs 18 0x719691726172763271322130321072982197729692769285728321309286328576838632))).map Grid.toRows)
private def box12112_5_gram6_run0 : Option (Grid 12) := box12112_5_gram6_run0Rows.map Grid.ofRows
private theorem box12112_5_gram6_run0_eq : (box12112_5_gram5_left.bind (run row12112Orientation.signs 18 0x719691726172763271322130321072982197729692769285728321309286328576838632)) = box12112_5_gram6_run0 := by decide +kernel

private theorem box12112_5_gram6_run : box12112_5_gram5_left.bind (run row12112Orientation.signs 18 0x719691726172763271322130321072982197729692769285728321309286328576838632) = box12112_5_gram6_run0 :=
  box12112_5_gram6_run0_eq

def box12112_5_gram6 : Tree 12 := .close 18 0x719691726172763271322130321072982197729692769285728321309286328576838632
private theorem box12112_5_gram6_checked : box12112_5_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram6_run (by decide +kernel)

private theorem box12112_5_gram7_run : box12112_5_gram5_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram5_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram5_right

private def box12112_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram5_right 0 0 2 3 (60475106196515) false).map Grid.toRows)
private def box12112_5_gram7_left : Option (Grid 12) := box12112_5_gram7_leftRows.map Grid.ofRows
private theorem box12112_5_gram7_left_eq : splitChild? row12112Orientation.signs box12112_5_gram5_right 0 0 2 3 (60475106196515) false = box12112_5_gram7_left := by decide +kernel

private def box12112_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram5_right 0 0 2 3 (60475106196515) true).map Grid.toRows)
private def box12112_5_gram7_right : Option (Grid 12) := box12112_5_gram7_rightRows.map Grid.ofRows
private theorem box12112_5_gram7_right_eq : splitChild? row12112Orientation.signs box12112_5_gram5_right 0 0 2 3 (60475106196515) true = box12112_5_gram7_right := by decide +kernel

private def box12112_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram7_left.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_5_gram8_run0 : Option (Grid 12) := box12112_5_gram8_run0Rows.map Grid.ofRows
private theorem box12112_5_gram8_run0_eq : (box12112_5_gram7_left.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_5_gram8_run0 := by decide +kernel

private theorem box12112_5_gram8_run : box12112_5_gram7_left.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_5_gram8_run0 :=
  box12112_5_gram8_run0_eq

private def box12112_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram8_run0 0 0 3 6 (-109444566532360) false).map Grid.toRows)
private def box12112_5_gram8_left : Option (Grid 12) := box12112_5_gram8_leftRows.map Grid.ofRows
private theorem box12112_5_gram8_left_eq : splitChild? row12112Orientation.signs box12112_5_gram8_run0 0 0 3 6 (-109444566532360) false = box12112_5_gram8_left := by decide +kernel

private def box12112_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram8_run0 0 0 3 6 (-109444566532360) true).map Grid.toRows)
private def box12112_5_gram8_right : Option (Grid 12) := box12112_5_gram8_rightRows.map Grid.ofRows
private theorem box12112_5_gram8_right_eq : splitChild? row12112Orientation.signs box12112_5_gram8_run0 0 0 3 6 (-109444566532360) true = box12112_5_gram8_right := by decide +kernel

private def box12112_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram8_left.bind (run row12112Orientation.signs 2 0x86738632))).map Grid.toRows)
private def box12112_5_gram9_run0 : Option (Grid 12) := box12112_5_gram9_run0Rows.map Grid.ofRows
private theorem box12112_5_gram9_run0_eq : (box12112_5_gram8_left.bind (run row12112Orientation.signs 2 0x86738632)) = box12112_5_gram9_run0 := by decide +kernel

private theorem box12112_5_gram9_run : box12112_5_gram8_left.bind (run row12112Orientation.signs 2 0x86738632) = box12112_5_gram9_run0 :=
  box12112_5_gram9_run0_eq

private def box12112_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram9_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram9_left : Option (Grid 12) := box12112_5_gram9_leftRows.map Grid.ofRows
private theorem box12112_5_gram9_left_eq : splitChild? row12112Orientation.signs box12112_5_gram9_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram9_left := by decide +kernel

private def box12112_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram9_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram9_right : Option (Grid 12) := box12112_5_gram9_rightRows.map Grid.ofRows
private theorem box12112_5_gram9_right_eq : splitChild? row12112Orientation.signs box12112_5_gram9_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram9_right := by decide +kernel

private def box12112_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram9_left.bind (run row12112Orientation.signs 8 0x63959365958292717298928665828632))).map Grid.toRows)
private def box12112_5_gram10_run0 : Option (Grid 12) := box12112_5_gram10_run0Rows.map Grid.ofRows
private theorem box12112_5_gram10_run0_eq : (box12112_5_gram9_left.bind (run row12112Orientation.signs 8 0x63959365958292717298928665828632)) = box12112_5_gram10_run0 := by decide +kernel

private theorem box12112_5_gram10_run : box12112_5_gram9_left.bind (run row12112Orientation.signs 8 0x63959365958292717298928665828632) = box12112_5_gram10_run0 :=
  box12112_5_gram10_run0_eq

def box12112_5_gram10 : Tree 12 := .close 8 0x63959365958292717298928665828632
private theorem box12112_5_gram10_checked : box12112_5_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram10_run (by decide +kernel)

private def box12112_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram9_right.bind (run row12112Orientation.signs 7 0x6398936292868673639893629286))).map Grid.toRows)
private def box12112_5_gram11_run0 : Option (Grid 12) := box12112_5_gram11_run0Rows.map Grid.ofRows
private theorem box12112_5_gram11_run0_eq : (box12112_5_gram9_right.bind (run row12112Orientation.signs 7 0x6398936292868673639893629286)) = box12112_5_gram11_run0 := by decide +kernel

private theorem box12112_5_gram11_run : box12112_5_gram9_right.bind (run row12112Orientation.signs 7 0x6398936292868673639893629286) = box12112_5_gram11_run0 :=
  box12112_5_gram11_run0_eq

def box12112_5_gram11 : Tree 12 := .close 7 0x6398936292868673639893629286
private theorem box12112_5_gram11_checked : box12112_5_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram11_run (by decide +kernel)

def box12112_5_gram9 : Tree 12 := .split 2 0x86738632 2 8 (-134169114948801) box12112_5_gram10 box12112_5_gram11
private theorem box12112_5_gram9_checked : box12112_5_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram9_run box12112_5_gram9_left_eq box12112_5_gram9_right_eq box12112_5_gram10_checked box12112_5_gram11_checked

private def box12112_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram8_right.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_5_gram12_run0 : Option (Grid 12) := box12112_5_gram12_run0Rows.map Grid.ofRows
private theorem box12112_5_gram12_run0_eq : (box12112_5_gram8_right.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_5_gram12_run0 := by decide +kernel

private theorem box12112_5_gram12_run : box12112_5_gram8_right.bind (run row12112Orientation.signs 2 0x86736532) = box12112_5_gram12_run0 :=
  box12112_5_gram12_run0_eq

private def box12112_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram12_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram12_left : Option (Grid 12) := box12112_5_gram12_leftRows.map Grid.ofRows
private theorem box12112_5_gram12_left_eq : splitChild? row12112Orientation.signs box12112_5_gram12_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram12_left := by decide +kernel

private def box12112_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram12_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram12_right : Option (Grid 12) := box12112_5_gram12_rightRows.map Grid.ofRows
private theorem box12112_5_gram12_right_eq : splitChild? row12112Orientation.signs box12112_5_gram12_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram12_right := by decide +kernel

private def box12112_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram12_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293629271728365828632))).map Grid.toRows)
private def box12112_5_gram13_run0 : Option (Grid 12) := box12112_5_gram13_run0Rows.map Grid.ofRows
private theorem box12112_5_gram13_run0_eq : (box12112_5_gram12_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293629271728365828632)) = box12112_5_gram13_run0 := by decide +kernel

private theorem box12112_5_gram13_run : box12112_5_gram12_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293629271728365828632) = box12112_5_gram13_run0 :=
  box12112_5_gram13_run0_eq

def box12112_5_gram13 : Tree 12 := .close 10 0x6398867363989365958293629271728365828632
private theorem box12112_5_gram13_checked : box12112_5_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram13_run (by decide +kernel)

private theorem box12112_5_gram14_run : box12112_5_gram12_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram12_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram12_right

private def box12112_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram12_right 0 0 2 3 (38382880647231) false).map Grid.toRows)
private def box12112_5_gram14_left : Option (Grid 12) := box12112_5_gram14_leftRows.map Grid.ofRows
private theorem box12112_5_gram14_left_eq : splitChild? row12112Orientation.signs box12112_5_gram12_right 0 0 2 3 (38382880647231) false = box12112_5_gram14_left := by decide +kernel

private def box12112_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram12_right 0 0 2 3 (38382880647231) true).map Grid.toRows)
private def box12112_5_gram14_right : Option (Grid 12) := box12112_5_gram14_rightRows.map Grid.ofRows
private theorem box12112_5_gram14_right_eq : splitChild? row12112Orientation.signs box12112_5_gram12_right 0 0 2 3 (38382880647231) true = box12112_5_gram14_right := by decide +kernel

private def box12112_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram14_left.bind (run row12112Orientation.signs 11 0x82969285956393626532927163987283538293628632))).map Grid.toRows)
private def box12112_5_gram15_run0 : Option (Grid 12) := box12112_5_gram15_run0Rows.map Grid.ofRows
private theorem box12112_5_gram15_run0_eq : (box12112_5_gram14_left.bind (run row12112Orientation.signs 11 0x82969285956393626532927163987283538293628632)) = box12112_5_gram15_run0 := by decide +kernel

private theorem box12112_5_gram15_run : box12112_5_gram14_left.bind (run row12112Orientation.signs 11 0x82969285956393626532927163987283538293628632) = box12112_5_gram15_run0 :=
  box12112_5_gram15_run0_eq

def box12112_5_gram15 : Tree 12 := .close 11 0x82969285956393626532927163987283538293628632
private theorem box12112_5_gram15_checked : box12112_5_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram15_run (by decide +kernel)

private def box12112_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram14_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130))).map Grid.toRows)
private def box12112_5_gram16_run0 : Option (Grid 12) := box12112_5_gram16_run0Rows.map Grid.ofRows
private theorem box12112_5_gram16_run0_eq : (box12112_5_gram14_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130)) = box12112_5_gram16_run0 := by decide +kernel

private theorem box12112_5_gram16_run : box12112_5_gram14_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130) = box12112_5_gram16_run0 :=
  box12112_5_gram16_run0_eq

def box12112_5_gram16 : Tree 12 := .close 11 0x92868695928595639582956293628632653292712130
private theorem box12112_5_gram16_checked : box12112_5_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram16_run (by decide +kernel)

def box12112_5_gram14 : Tree 12 := .split 0 0x0 2 3 (38382880647231) box12112_5_gram15 box12112_5_gram16
private theorem box12112_5_gram14_checked : box12112_5_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram14_run box12112_5_gram14_left_eq box12112_5_gram14_right_eq box12112_5_gram15_checked box12112_5_gram16_checked

def box12112_5_gram12 : Tree 12 := .split 2 0x86736532 2 8 (-134169114948801) box12112_5_gram13 box12112_5_gram14
private theorem box12112_5_gram12_checked : box12112_5_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram12_run box12112_5_gram12_left_eq box12112_5_gram12_right_eq box12112_5_gram13_checked box12112_5_gram14_checked

def box12112_5_gram8 : Tree 12 := .split 3 0x927172832130 3 6 (-109444566532360) box12112_5_gram9 box12112_5_gram12
private theorem box12112_5_gram8_checked : box12112_5_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram8_run box12112_5_gram8_left_eq box12112_5_gram8_right_eq box12112_5_gram9_checked box12112_5_gram12_checked

private def box12112_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130))).map Grid.toRows)
private def box12112_5_gram17_run0 : Option (Grid 12) := box12112_5_gram17_run0Rows.map Grid.ofRows
private theorem box12112_5_gram17_run0_eq : (box12112_5_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130)) = box12112_5_gram17_run0 := by decide +kernel

private theorem box12112_5_gram17_run : box12112_5_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130) = box12112_5_gram17_run0 :=
  box12112_5_gram17_run0_eq

def box12112_5_gram17 : Tree 12 := .close 11 0x92869276928576837283726395628632653292712130
private theorem box12112_5_gram17_checked : box12112_5_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram17_run (by decide +kernel)

def box12112_5_gram7 : Tree 12 := .split 0 0x0 2 3 (60475106196515) box12112_5_gram8 box12112_5_gram17
private theorem box12112_5_gram7_checked : box12112_5_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram7_run box12112_5_gram7_left_eq box12112_5_gram7_right_eq box12112_5_gram8_checked box12112_5_gram17_checked

def box12112_5_gram5 : Tree 12 := .split 1 0x7263 2 8 (-157744806918971) box12112_5_gram6 box12112_5_gram7
private theorem box12112_5_gram5_checked : box12112_5_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram5_run box12112_5_gram5_left_eq box12112_5_gram5_right_eq box12112_5_gram6_checked box12112_5_gram7_checked

def box12112_5_gram3 : Tree 12 := .split 1 0x7283 3 6 (-133624624793258) box12112_5_gram4 box12112_5_gram5
private theorem box12112_5_gram3_checked : box12112_5_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram3_run box12112_5_gram3_left_eq box12112_5_gram3_right_eq box12112_5_gram4_checked box12112_5_gram5_checked

private theorem box12112_5_gram18_run : box12112_5_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram2_right

private def box12112_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram2_right 0 0 3 6 (-133624624793258) false).map Grid.toRows)
private def box12112_5_gram18_left : Option (Grid 12) := box12112_5_gram18_leftRows.map Grid.ofRows
private theorem box12112_5_gram18_left_eq : splitChild? row12112Orientation.signs box12112_5_gram2_right 0 0 3 6 (-133624624793258) false = box12112_5_gram18_left := by decide +kernel

private def box12112_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram2_right 0 0 3 6 (-133624624793258) true).map Grid.toRows)
private def box12112_5_gram18_right : Option (Grid 12) := box12112_5_gram18_rightRows.map Grid.ofRows
private theorem box12112_5_gram18_right_eq : splitChild? row12112Orientation.signs box12112_5_gram2_right 0 0 3 6 (-133624624793258) true = box12112_5_gram18_right := by decide +kernel

private def box12112_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram18_left.bind (run row12112Orientation.signs 16 0x63988673639886739362326086306398936260323260863092b68673b2636032))).map Grid.toRows)
private def box12112_5_gram19_run0 : Option (Grid 12) := box12112_5_gram19_run0Rows.map Grid.ofRows
private theorem box12112_5_gram19_run0_eq : (box12112_5_gram18_left.bind (run row12112Orientation.signs 16 0x63988673639886739362326086306398936260323260863092b68673b2636032)) = box12112_5_gram19_run0 := by decide +kernel

private theorem box12112_5_gram19_run : box12112_5_gram18_left.bind (run row12112Orientation.signs 16 0x63988673639886739362326086306398936260323260863092b68673b2636032) = box12112_5_gram19_run0 :=
  box12112_5_gram19_run0_eq

def box12112_5_gram19 : Tree 12 := .close 16 0x63988673639886739362326086306398936260323260863092b68673b2636032
private theorem box12112_5_gram19_checked : box12112_5_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram19_run (by decide +kernel)

private def box12112_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram18_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_5_gram20_run0 : Option (Grid 12) := box12112_5_gram20_run0Rows.map Grid.ofRows
private theorem box12112_5_gram20_run0_eq : (box12112_5_gram18_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_5_gram20_run0 := by decide +kernel

private theorem box12112_5_gram20_run : box12112_5_gram18_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_5_gram20_run0 :=
  box12112_5_gram20_run0_eq

private def box12112_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram20_run0 0 0 2 8 (-63442039038289) false).map Grid.toRows)
private def box12112_5_gram20_left : Option (Grid 12) := box12112_5_gram20_leftRows.map Grid.ofRows
private theorem box12112_5_gram20_left_eq : splitChild? row12112Orientation.signs box12112_5_gram20_run0 0 0 2 8 (-63442039038289) false = box12112_5_gram20_left := by decide +kernel

private def box12112_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram20_run0 0 0 2 8 (-63442039038289) true).map Grid.toRows)
private def box12112_5_gram20_right : Option (Grid 12) := box12112_5_gram20_rightRows.map Grid.ofRows
private theorem box12112_5_gram20_right_eq : splitChild? row12112Orientation.signs box12112_5_gram20_run0 0 0 2 8 (-63442039038289) true = box12112_5_gram20_right := by decide +kernel

private theorem box12112_5_gram21_run : box12112_5_gram20_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram20_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram20_left

private def box12112_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram20_left 0 0 2 3 (60475106196515) false).map Grid.toRows)
private def box12112_5_gram21_left : Option (Grid 12) := box12112_5_gram21_leftRows.map Grid.ofRows
private theorem box12112_5_gram21_left_eq : splitChild? row12112Orientation.signs box12112_5_gram20_left 0 0 2 3 (60475106196515) false = box12112_5_gram21_left := by decide +kernel

private def box12112_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram20_left 0 0 2 3 (60475106196515) true).map Grid.toRows)
private def box12112_5_gram21_right : Option (Grid 12) := box12112_5_gram21_rightRows.map Grid.ofRows
private theorem box12112_5_gram21_right_eq : splitChild? row12112Orientation.signs box12112_5_gram20_left 0 0 2 3 (60475106196515) true = box12112_5_gram21_right := by decide +kernel

private def box12112_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram21_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_5_gram22_run0 : Option (Grid 12) := box12112_5_gram22_run0Rows.map Grid.ofRows
private theorem box12112_5_gram22_run0_eq : (box12112_5_gram21_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_5_gram22_run0 := by decide +kernel

private theorem box12112_5_gram22_run : box12112_5_gram21_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_5_gram22_run0 :=
  box12112_5_gram22_run0_eq

private def box12112_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram22_run0 0 0 3 6 (-109444566532360) false).map Grid.toRows)
private def box12112_5_gram22_left : Option (Grid 12) := box12112_5_gram22_leftRows.map Grid.ofRows
private theorem box12112_5_gram22_left_eq : splitChild? row12112Orientation.signs box12112_5_gram22_run0 0 0 3 6 (-109444566532360) false = box12112_5_gram22_left := by decide +kernel

private def box12112_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram22_run0 0 0 3 6 (-109444566532360) true).map Grid.toRows)
private def box12112_5_gram22_right : Option (Grid 12) := box12112_5_gram22_rightRows.map Grid.ofRows
private theorem box12112_5_gram22_right_eq : splitChild? row12112Orientation.signs box12112_5_gram22_run0 0 0 3 6 (-109444566532360) true = box12112_5_gram22_right := by decide +kernel

private def box12112_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram22_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_5_gram23_run0 : Option (Grid 12) := box12112_5_gram23_run0Rows.map Grid.ofRows
private theorem box12112_5_gram23_run0_eq : (box12112_5_gram22_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_5_gram23_run0 := by decide +kernel

private theorem box12112_5_gram23_run : box12112_5_gram22_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_5_gram23_run0 :=
  box12112_5_gram23_run0_eq

private def box12112_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram23_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram23_left : Option (Grid 12) := box12112_5_gram23_leftRows.map Grid.ofRows
private theorem box12112_5_gram23_left_eq : splitChild? row12112Orientation.signs box12112_5_gram23_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram23_left := by decide +kernel

private def box12112_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram23_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram23_right : Option (Grid 12) := box12112_5_gram23_rightRows.map Grid.ofRows
private theorem box12112_5_gram23_right_eq : splitChild? row12112Orientation.signs box12112_5_gram23_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram23_right := by decide +kernel

private def box12112_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram23_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_5_gram24_run0 : Option (Grid 12) := box12112_5_gram24_run0Rows.map Grid.ofRows
private theorem box12112_5_gram24_run0_eq : (box12112_5_gram23_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_5_gram24_run0 := by decide +kernel

private theorem box12112_5_gram24_run : box12112_5_gram23_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_5_gram24_run0 :=
  box12112_5_gram24_run0_eq

private def box12112_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram24_run0 0 0 2 3 (38382880647231) false).map Grid.toRows)
private def box12112_5_gram24_left : Option (Grid 12) := box12112_5_gram24_leftRows.map Grid.ofRows
private theorem box12112_5_gram24_left_eq : splitChild? row12112Orientation.signs box12112_5_gram24_run0 0 0 2 3 (38382880647231) false = box12112_5_gram24_left := by decide +kernel

private def box12112_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram24_run0 0 0 2 3 (38382880647231) true).map Grid.toRows)
private def box12112_5_gram24_right : Option (Grid 12) := box12112_5_gram24_rightRows.map Grid.ofRows
private theorem box12112_5_gram24_right_eq : splitChild? row12112Orientation.signs box12112_5_gram24_run0 0 0 2 3 (38382880647231) true = box12112_5_gram24_right := by decide +kernel

private def box12112_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram24_left.bind (run row12112Orientation.signs 10 0x9286928595638632653263989362863292712130))).map Grid.toRows)
private def box12112_5_gram25_run0 : Option (Grid 12) := box12112_5_gram25_run0Rows.map Grid.ofRows
private theorem box12112_5_gram25_run0_eq : (box12112_5_gram24_left.bind (run row12112Orientation.signs 10 0x9286928595638632653263989362863292712130)) = box12112_5_gram25_run0 := by decide +kernel

private theorem box12112_5_gram25_run : box12112_5_gram24_left.bind (run row12112Orientation.signs 10 0x9286928595638632653263989362863292712130) = box12112_5_gram25_run0 :=
  box12112_5_gram25_run0_eq

def box12112_5_gram25 : Tree 12 := .close 10 0x9286928595638632653263989362863292712130
private theorem box12112_5_gram25_checked : box12112_5_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram25_run (by decide +kernel)

private def box12112_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram24_right.bind (run row12112Orientation.signs 7 0x2087729692867683863292712130))).map Grid.toRows)
private def box12112_5_gram26_run0 : Option (Grid 12) := box12112_5_gram26_run0Rows.map Grid.ofRows
private theorem box12112_5_gram26_run0_eq : (box12112_5_gram24_right.bind (run row12112Orientation.signs 7 0x2087729692867683863292712130)) = box12112_5_gram26_run0 := by decide +kernel

private theorem box12112_5_gram26_run : box12112_5_gram24_right.bind (run row12112Orientation.signs 7 0x2087729692867683863292712130) = box12112_5_gram26_run0 :=
  box12112_5_gram26_run0_eq

def box12112_5_gram26 : Tree 12 := .close 7 0x2087729692867683863292712130
private theorem box12112_5_gram26_checked : box12112_5_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram26_run (by decide +kernel)

def box12112_5_gram24 : Tree 12 := .split 1 0x7283 2 3 (38382880647231) box12112_5_gram25 box12112_5_gram26
private theorem box12112_5_gram24_checked : box12112_5_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram24_run box12112_5_gram24_left_eq box12112_5_gram24_right_eq box12112_5_gram25_checked box12112_5_gram26_checked

private def box12112_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram23_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_5_gram27_run0 : Option (Grid 12) := box12112_5_gram27_run0Rows.map Grid.ofRows
private theorem box12112_5_gram27_run0_eq : (box12112_5_gram23_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_5_gram27_run0 := by decide +kernel

private theorem box12112_5_gram27_run : box12112_5_gram23_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_5_gram27_run0 :=
  box12112_5_gram27_run0_eq

private def box12112_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram27_run0 0 0 2 3 (38382880647231) false).map Grid.toRows)
private def box12112_5_gram27_left : Option (Grid 12) := box12112_5_gram27_leftRows.map Grid.ofRows
private theorem box12112_5_gram27_left_eq : splitChild? row12112Orientation.signs box12112_5_gram27_run0 0 0 2 3 (38382880647231) false = box12112_5_gram27_left := by decide +kernel

private def box12112_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram27_run0 0 0 2 3 (38382880647231) true).map Grid.toRows)
private def box12112_5_gram27_right : Option (Grid 12) := box12112_5_gram27_rightRows.map Grid.ofRows
private theorem box12112_5_gram27_right_eq : splitChild? row12112Orientation.signs box12112_5_gram27_run0 0 0 2 3 (38382880647231) true = box12112_5_gram27_right := by decide +kernel

private def box12112_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram27_left.bind (run row12112Orientation.signs 7 0x6398936286329287728386526532))).map Grid.toRows)
private def box12112_5_gram28_run0 : Option (Grid 12) := box12112_5_gram28_run0Rows.map Grid.ofRows
private theorem box12112_5_gram28_run0_eq : (box12112_5_gram27_left.bind (run row12112Orientation.signs 7 0x6398936286329287728386526532)) = box12112_5_gram28_run0 := by decide +kernel

private theorem box12112_5_gram28_run : box12112_5_gram27_left.bind (run row12112Orientation.signs 7 0x6398936286329287728386526532) = box12112_5_gram28_run0 :=
  box12112_5_gram28_run0_eq

def box12112_5_gram28 : Tree 12 := .close 7 0x6398936286329287728386526532
private theorem box12112_5_gram28_checked : box12112_5_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram28_run (by decide +kernel)

private def box12112_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram27_right.bind (run row12112Orientation.signs 17 0x98656593956395826582938253829362863263988296928692839362863292712130))).map Grid.toRows)
private def box12112_5_gram29_run0 : Option (Grid 12) := box12112_5_gram29_run0Rows.map Grid.ofRows
private theorem box12112_5_gram29_run0_eq : (box12112_5_gram27_right.bind (run row12112Orientation.signs 17 0x98656593956395826582938253829362863263988296928692839362863292712130)) = box12112_5_gram29_run0 := by decide +kernel

private theorem box12112_5_gram29_run : box12112_5_gram27_right.bind (run row12112Orientation.signs 17 0x98656593956395826582938253829362863263988296928692839362863292712130) = box12112_5_gram29_run0 :=
  box12112_5_gram29_run0_eq

def box12112_5_gram29 : Tree 12 := .close 17 0x98656593956395826582938253829362863263988296928692839362863292712130
private theorem box12112_5_gram29_checked : box12112_5_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram29_run (by decide +kernel)

def box12112_5_gram27 : Tree 12 := .split 1 0x7283 2 3 (38382880647231) box12112_5_gram28 box12112_5_gram29
private theorem box12112_5_gram27_checked : box12112_5_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram27_run box12112_5_gram27_left_eq box12112_5_gram27_right_eq box12112_5_gram28_checked box12112_5_gram29_checked

def box12112_5_gram23 : Tree 12 := .split 1 0x8673 2 8 (-87017731008460) box12112_5_gram24 box12112_5_gram27
private theorem box12112_5_gram23_checked : box12112_5_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram23_run box12112_5_gram23_left_eq box12112_5_gram23_right_eq box12112_5_gram24_checked box12112_5_gram27_checked

private def box12112_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram22_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
private def box12112_5_gram30_run0 : Option (Grid 12) := box12112_5_gram30_run0Rows.map Grid.ofRows
private theorem box12112_5_gram30_run0_eq : (box12112_5_gram22_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_5_gram30_run0 := by decide +kernel

private theorem box12112_5_gram30_run : box12112_5_gram22_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_5_gram30_run0 :=
  box12112_5_gram30_run0_eq

private def box12112_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram30_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram30_left : Option (Grid 12) := box12112_5_gram30_leftRows.map Grid.ofRows
private theorem box12112_5_gram30_left_eq : splitChild? row12112Orientation.signs box12112_5_gram30_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram30_left := by decide +kernel

private def box12112_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram30_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram30_right : Option (Grid 12) := box12112_5_gram30_rightRows.map Grid.ofRows
private theorem box12112_5_gram30_right_eq : splitChild? row12112Orientation.signs box12112_5_gram30_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram30_right := by decide +kernel

private def box12112_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram30_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_5_gram31_run0 : Option (Grid 12) := box12112_5_gram31_run0Rows.map Grid.ofRows
private theorem box12112_5_gram31_run0_eq : (box12112_5_gram30_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_5_gram31_run0 := by decide +kernel

private theorem box12112_5_gram31_run : box12112_5_gram30_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_5_gram31_run0 :=
  box12112_5_gram31_run0_eq

private def box12112_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram31_run0 0 0 2 3 (38382880647231) false).map Grid.toRows)
private def box12112_5_gram31_left : Option (Grid 12) := box12112_5_gram31_leftRows.map Grid.ofRows
private theorem box12112_5_gram31_left_eq : splitChild? row12112Orientation.signs box12112_5_gram31_run0 0 0 2 3 (38382880647231) false = box12112_5_gram31_left := by decide +kernel

private def box12112_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram31_run0 0 0 2 3 (38382880647231) true).map Grid.toRows)
private def box12112_5_gram31_right : Option (Grid 12) := box12112_5_gram31_rightRows.map Grid.ofRows
private theorem box12112_5_gram31_right_eq : splitChild? row12112Orientation.signs box12112_5_gram31_run0 0 0 2 3 (38382880647231) true = box12112_5_gram31_right := by decide +kernel

private def box12112_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram31_left.bind (run row12112Orientation.signs 28 0x9683936286528632659863988296928595638652863265326598639895639582936286326532639892839362863292877283538286526532))).map Grid.toRows)
private def box12112_5_gram32_run0 : Option (Grid 12) := box12112_5_gram32_run0Rows.map Grid.ofRows
private theorem box12112_5_gram32_run0_eq : (box12112_5_gram31_left.bind (run row12112Orientation.signs 28 0x9683936286528632659863988296928595638652863265326598639895639582936286326532639892839362863292877283538286526532)) = box12112_5_gram32_run0 := by decide +kernel

private theorem box12112_5_gram32_run : box12112_5_gram31_left.bind (run row12112Orientation.signs 28 0x9683936286528632659863988296928595638652863265326598639895639582936286326532639892839362863292877283538286526532) = box12112_5_gram32_run0 :=
  box12112_5_gram32_run0_eq

def box12112_5_gram32 : Tree 12 := .close 28 0x9683936286528632659863988296928595638652863265326598639895639582936286326532639892839362863292877283538286526532
private theorem box12112_5_gram32_checked : box12112_5_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram32_run (by decide +kernel)

private def box12112_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram31_right.bind (run row12112Orientation.signs 10 0x8296928595639562653292839362863292712130))).map Grid.toRows)
private def box12112_5_gram33_run0 : Option (Grid 12) := box12112_5_gram33_run0Rows.map Grid.ofRows
private theorem box12112_5_gram33_run0_eq : (box12112_5_gram31_right.bind (run row12112Orientation.signs 10 0x8296928595639562653292839362863292712130)) = box12112_5_gram33_run0 := by decide +kernel

private theorem box12112_5_gram33_run : box12112_5_gram31_right.bind (run row12112Orientation.signs 10 0x8296928595639562653292839362863292712130) = box12112_5_gram33_run0 :=
  box12112_5_gram33_run0_eq

def box12112_5_gram33 : Tree 12 := .close 10 0x8296928595639562653292839362863292712130
private theorem box12112_5_gram33_checked : box12112_5_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram33_run (by decide +kernel)

def box12112_5_gram31 : Tree 12 := .split 1 0x7283 2 3 (38382880647231) box12112_5_gram32 box12112_5_gram33
private theorem box12112_5_gram31_checked : box12112_5_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram31_run box12112_5_gram31_left_eq box12112_5_gram31_right_eq box12112_5_gram32_checked box12112_5_gram33_checked

private def box12112_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram30_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_5_gram34_run0 : Option (Grid 12) := box12112_5_gram34_run0Rows.map Grid.ofRows
private theorem box12112_5_gram34_run0_eq : (box12112_5_gram30_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_5_gram34_run0 := by decide +kernel

private theorem box12112_5_gram34_run : box12112_5_gram30_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_5_gram34_run0 :=
  box12112_5_gram34_run0_eq

private def box12112_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram34_run0 0 0 2 3 (38382880647231) false).map Grid.toRows)
private def box12112_5_gram34_left : Option (Grid 12) := box12112_5_gram34_leftRows.map Grid.ofRows
private theorem box12112_5_gram34_left_eq : splitChild? row12112Orientation.signs box12112_5_gram34_run0 0 0 2 3 (38382880647231) false = box12112_5_gram34_left := by decide +kernel

private def box12112_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram34_run0 0 0 2 3 (38382880647231) true).map Grid.toRows)
private def box12112_5_gram34_right : Option (Grid 12) := box12112_5_gram34_rightRows.map Grid.ofRows
private theorem box12112_5_gram34_right_eq : splitChild? row12112Orientation.signs box12112_5_gram34_run0 0 0 2 3 (38382880647231) true = box12112_5_gram34_right := by decide +kernel

private def box12112_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram34_left.bind (run row12112Orientation.signs 32 0xb86386436482438284628452645286326532423121806398b38786b3b873b8324381b387b873b8328132218081304298b387b2969283b87381638153b9629362b8325132b2969283807351639362703251209287b3767683728350628632653261322130))).map Grid.toRows)
private def box12112_5_gram35_run0 : Option (Grid 12) := box12112_5_gram35_run0Rows.map Grid.ofRows
private theorem box12112_5_gram35_run0_eq : (box12112_5_gram34_left.bind (run row12112Orientation.signs 32 0xb86386436482438284628452645286326532423121806398b38786b3b873b8324381b387b873b8328132218081304298b387b2969283b87381638153b9629362b8325132b2969283807351639362703251209287b3767683728350628632653261322130)) = box12112_5_gram35_run0 := by decide +kernel

private def box12112_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram35_run0.bind (run row12112Orientation.signs 18 0xb86386436482438284628452645286326532423121806398b38786b3b873b8324381b387))).map Grid.toRows)
private def box12112_5_gram35_run32 : Option (Grid 12) := box12112_5_gram35_run32Rows.map Grid.ofRows
private theorem box12112_5_gram35_run32_eq : (box12112_5_gram35_run0.bind (run row12112Orientation.signs 18 0xb86386436482438284628452645286326532423121806398b38786b3b873b8324381b387)) = box12112_5_gram35_run32 := by decide +kernel

private theorem box12112_5_gram35_run : box12112_5_gram34_left.bind (run row12112Orientation.signs 50 0xb86386436482438284628452645286326532423121806398b38786b3b873b8324381b387b873b8328132218081304298b387b2969283b87381638153b9629362b8325132b2969283807351639362703251209287b3767683728350628632653261322130) = box12112_5_gram35_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb86386436482438284628452645286326532423121806398b38786b3b873b8324381b387b873b8328132218081304298b387b2969283b87381638153b9629362b8325132b2969283807351639362703251209287b3767683728350628632653261322130 box12112_5_gram35_run0_eq (box12112_5_gram35_run32_eq)

def box12112_5_gram35 : Tree 12 := .close 50 0xb86386436482438284628452645286326532423121806398b38786b3b873b8324381b387b873b8328132218081304298b387b2969283b87381638153b9629362b8325132b2969283807351639362703251209287b3767683728350628632653261322130
private theorem box12112_5_gram35_checked : box12112_5_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram35_run (by decide +kernel)

private def box12112_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram34_right.bind (run row12112Orientation.signs 13 0x8462428184314321648043104210863260324031438181322130))).map Grid.toRows)
private def box12112_5_gram36_run0 : Option (Grid 12) := box12112_5_gram36_run0Rows.map Grid.ofRows
private theorem box12112_5_gram36_run0_eq : (box12112_5_gram34_right.bind (run row12112Orientation.signs 13 0x8462428184314321648043104210863260324031438181322130)) = box12112_5_gram36_run0 := by decide +kernel

private theorem box12112_5_gram36_run : box12112_5_gram34_right.bind (run row12112Orientation.signs 13 0x8462428184314321648043104210863260324031438181322130) = box12112_5_gram36_run0 :=
  box12112_5_gram36_run0_eq

def box12112_5_gram36 : Tree 12 := .close 13 0x8462428184314321648043104210863260324031438181322130
private theorem box12112_5_gram36_checked : box12112_5_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram36_run (by decide +kernel)

def box12112_5_gram34 : Tree 12 := .split 2 0x42858652 2 3 (38382880647231) box12112_5_gram35 box12112_5_gram36
private theorem box12112_5_gram34_checked : box12112_5_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram34_run box12112_5_gram34_left_eq box12112_5_gram34_right_eq box12112_5_gram35_checked box12112_5_gram36_checked

def box12112_5_gram30 : Tree 12 := .split 2 0x65326130 2 8 (-87017731008460) box12112_5_gram31 box12112_5_gram34
private theorem box12112_5_gram30_checked : box12112_5_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram30_run box12112_5_gram30_left_eq box12112_5_gram30_right_eq box12112_5_gram31_checked box12112_5_gram34_checked

def box12112_5_gram22 : Tree 12 := .split 1 0x6032 3 6 (-109444566532360) box12112_5_gram23 box12112_5_gram30
private theorem box12112_5_gram22_checked : box12112_5_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram22_run box12112_5_gram22_left_eq box12112_5_gram22_right_eq box12112_5_gram23_checked box12112_5_gram30_checked

private def box12112_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram21_right.bind (run row12112Orientation.signs 11 0x92712130728365323260603232607263863260326320))).map Grid.toRows)
private def box12112_5_gram37_run0 : Option (Grid 12) := box12112_5_gram37_run0Rows.map Grid.ofRows
private theorem box12112_5_gram37_run0_eq : (box12112_5_gram21_right.bind (run row12112Orientation.signs 11 0x92712130728365323260603232607263863260326320)) = box12112_5_gram37_run0 := by decide +kernel

private theorem box12112_5_gram37_run : box12112_5_gram21_right.bind (run row12112Orientation.signs 11 0x92712130728365323260603232607263863260326320) = box12112_5_gram37_run0 :=
  box12112_5_gram37_run0_eq

private def box12112_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram37_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram37_left : Option (Grid 12) := box12112_5_gram37_leftRows.map Grid.ofRows
private theorem box12112_5_gram37_left_eq : splitChild? row12112Orientation.signs box12112_5_gram37_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram37_left := by decide +kernel

private def box12112_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram37_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram37_right : Option (Grid 12) := box12112_5_gram37_rightRows.map Grid.ofRows
private theorem box12112_5_gram37_right_eq : splitChild? row12112Orientation.signs box12112_5_gram37_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram37_right := by decide +kernel

private def box12112_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram37_left.bind (run row12112Orientation.signs 11 0x92869276928576837283956286329271829672838632))).map Grid.toRows)
private def box12112_5_gram38_run0 : Option (Grid 12) := box12112_5_gram38_run0Rows.map Grid.ofRows
private theorem box12112_5_gram38_run0_eq : (box12112_5_gram37_left.bind (run row12112Orientation.signs 11 0x92869276928576837283956286329271829672838632)) = box12112_5_gram38_run0 := by decide +kernel

private theorem box12112_5_gram38_run : box12112_5_gram37_left.bind (run row12112Orientation.signs 11 0x92869276928576837283956286329271829672838632) = box12112_5_gram38_run0 :=
  box12112_5_gram38_run0_eq

def box12112_5_gram38 : Tree 12 := .close 11 0x92869276928576837283956286329271829672838632
private theorem box12112_5_gram38_checked : box12112_5_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram38_run (by decide +kernel)

private theorem box12112_5_gram39_run : box12112_5_gram37_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram37_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram37_right

private def box12112_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram37_right 0 0 2 3 (80165400658140) false).map Grid.toRows)
private def box12112_5_gram39_left : Option (Grid 12) := box12112_5_gram39_leftRows.map Grid.ofRows
private theorem box12112_5_gram39_left_eq : splitChild? row12112Orientation.signs box12112_5_gram37_right 0 0 2 3 (80165400658140) false = box12112_5_gram39_left := by decide +kernel

private def box12112_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram37_right 0 0 2 3 (80165400658140) true).map Grid.toRows)
private def box12112_5_gram39_right : Option (Grid 12) := box12112_5_gram39_rightRows.map Grid.ofRows
private theorem box12112_5_gram39_right_eq : splitChild? row12112Orientation.signs box12112_5_gram37_right 0 0 2 3 (80165400658140) true = box12112_5_gram39_right := by decide +kernel

private def box12112_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram39_left.bind (run row12112Orientation.signs 16 0x9286927692857683728386928632829692869562927172837183918281322130))).map Grid.toRows)
private def box12112_5_gram40_run0 : Option (Grid 12) := box12112_5_gram40_run0Rows.map Grid.ofRows
private theorem box12112_5_gram40_run0_eq : (box12112_5_gram39_left.bind (run row12112Orientation.signs 16 0x9286927692857683728386928632829692869562927172837183918281322130)) = box12112_5_gram40_run0 := by decide +kernel

private theorem box12112_5_gram40_run : box12112_5_gram39_left.bind (run row12112Orientation.signs 16 0x9286927692857683728386928632829692869562927172837183918281322130) = box12112_5_gram40_run0 :=
  box12112_5_gram40_run0_eq

def box12112_5_gram40 : Tree 12 := .close 16 0x9286927692857683728386928632829692869562927172837183918281322130
private theorem box12112_5_gram40_checked : box12112_5_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram40_run (by decide +kernel)

private def box12112_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram39_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130))).map Grid.toRows)
private def box12112_5_gram41_run0 : Option (Grid 12) := box12112_5_gram41_run0Rows.map Grid.ofRows
private theorem box12112_5_gram41_run0_eq : (box12112_5_gram39_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130)) = box12112_5_gram41_run0 := by decide +kernel

private theorem box12112_5_gram41_run : box12112_5_gram39_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130) = box12112_5_gram41_run0 :=
  box12112_5_gram41_run0_eq

def box12112_5_gram41 : Tree 12 := .close 10 0x9286927692857683728395628632653292712130
private theorem box12112_5_gram41_checked : box12112_5_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram41_run (by decide +kernel)

def box12112_5_gram39 : Tree 12 := .split 0 0x0 2 3 (80165400658140) box12112_5_gram40 box12112_5_gram41
private theorem box12112_5_gram39_checked : box12112_5_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram39_run box12112_5_gram39_left_eq box12112_5_gram39_right_eq box12112_5_gram40_checked box12112_5_gram41_checked

def box12112_5_gram37 : Tree 12 := .split 11 0x92712130728365323260603232607263863260326320 2 8 (-87017731008460) box12112_5_gram38 box12112_5_gram39
private theorem box12112_5_gram37_checked : box12112_5_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram37_run box12112_5_gram37_left_eq box12112_5_gram37_right_eq box12112_5_gram38_checked box12112_5_gram39_checked

def box12112_5_gram21 : Tree 12 := .split 0 0x0 2 3 (60475106196515) box12112_5_gram22 box12112_5_gram37
private theorem box12112_5_gram21_checked : box12112_5_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram21_run box12112_5_gram21_left_eq box12112_5_gram21_right_eq box12112_5_gram22_checked box12112_5_gram37_checked

private def box12112_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram20_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_5_gram42_run0 : Option (Grid 12) := box12112_5_gram42_run0Rows.map Grid.ofRows
private theorem box12112_5_gram42_run0_eq : (box12112_5_gram20_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_5_gram42_run0 := by decide +kernel

private theorem box12112_5_gram42_run : box12112_5_gram20_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_5_gram42_run0 :=
  box12112_5_gram42_run0_eq

private def box12112_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram42_run0 0 0 2 3 (60475106196515) false).map Grid.toRows)
private def box12112_5_gram42_left : Option (Grid 12) := box12112_5_gram42_leftRows.map Grid.ofRows
private theorem box12112_5_gram42_left_eq : splitChild? row12112Orientation.signs box12112_5_gram42_run0 0 0 2 3 (60475106196515) false = box12112_5_gram42_left := by decide +kernel

private def box12112_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram42_run0 0 0 2 3 (60475106196515) true).map Grid.toRows)
private def box12112_5_gram42_right : Option (Grid 12) := box12112_5_gram42_rightRows.map Grid.ofRows
private theorem box12112_5_gram42_right_eq : splitChild? row12112Orientation.signs box12112_5_gram42_run0 0 0 2 3 (60475106196515) true = box12112_5_gram42_right := by decide +kernel

private def box12112_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram42_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_5_gram43_run0 : Option (Grid 12) := box12112_5_gram43_run0Rows.map Grid.ofRows
private theorem box12112_5_gram43_run0_eq : (box12112_5_gram42_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_5_gram43_run0 := by decide +kernel

private theorem box12112_5_gram43_run : box12112_5_gram42_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_5_gram43_run0 :=
  box12112_5_gram43_run0_eq

private def box12112_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram43_run0 0 0 3 6 (-109444566532360) false).map Grid.toRows)
private def box12112_5_gram43_left : Option (Grid 12) := box12112_5_gram43_leftRows.map Grid.ofRows
private theorem box12112_5_gram43_left_eq : splitChild? row12112Orientation.signs box12112_5_gram43_run0 0 0 3 6 (-109444566532360) false = box12112_5_gram43_left := by decide +kernel

private def box12112_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram43_run0 0 0 3 6 (-109444566532360) true).map Grid.toRows)
private def box12112_5_gram43_right : Option (Grid 12) := box12112_5_gram43_rightRows.map Grid.ofRows
private theorem box12112_5_gram43_right_eq : splitChild? row12112Orientation.signs box12112_5_gram43_run0 0 0 3 6 (-109444566532360) true = box12112_5_gram43_right := by decide +kernel

private theorem box12112_5_gram44_run : box12112_5_gram43_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram43_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram43_left

private def box12112_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram43_left 0 0 2 8 (-39866347068119) false).map Grid.toRows)
private def box12112_5_gram44_left : Option (Grid 12) := box12112_5_gram44_leftRows.map Grid.ofRows
private theorem box12112_5_gram44_left_eq : splitChild? row12112Orientation.signs box12112_5_gram43_left 0 0 2 8 (-39866347068119) false = box12112_5_gram44_left := by decide +kernel

private def box12112_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram43_left 0 0 2 8 (-39866347068119) true).map Grid.toRows)
private def box12112_5_gram44_right : Option (Grid 12) := box12112_5_gram44_rightRows.map Grid.ofRows
private theorem box12112_5_gram44_right_eq : splitChild? row12112Orientation.signs box12112_5_gram43_left 0 0 2 8 (-39866347068119) true = box12112_5_gram44_right := by decide +kernel

private theorem box12112_5_gram45_run : box12112_5_gram44_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram44_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram44_left

private def box12112_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram44_left 0 0 2 3 (38382880647231) false).map Grid.toRows)
private def box12112_5_gram45_left : Option (Grid 12) := box12112_5_gram45_leftRows.map Grid.ofRows
private theorem box12112_5_gram45_left_eq : splitChild? row12112Orientation.signs box12112_5_gram44_left 0 0 2 3 (38382880647231) false = box12112_5_gram45_left := by decide +kernel

private def box12112_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram44_left 0 0 2 3 (38382880647231) true).map Grid.toRows)
private def box12112_5_gram45_right : Option (Grid 12) := box12112_5_gram45_rightRows.map Grid.ofRows
private theorem box12112_5_gram45_right_eq : splitChild? row12112Orientation.signs box12112_5_gram44_left 0 0 2 3 (38382880647231) true = box12112_5_gram45_right := by decide +kernel

private def box12112_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram45_left.bind (run row12112Orientation.signs 11 0x84318421432142989283936292712180813272302130))).map Grid.toRows)
private def box12112_5_gram46_run0 : Option (Grid 12) := box12112_5_gram46_run0Rows.map Grid.ofRows
private theorem box12112_5_gram46_run0_eq : (box12112_5_gram45_left.bind (run row12112Orientation.signs 11 0x84318421432142989283936292712180813272302130)) = box12112_5_gram46_run0 := by decide +kernel

private theorem box12112_5_gram46_run : box12112_5_gram45_left.bind (run row12112Orientation.signs 11 0x84318421432142989283936292712180813272302130) = box12112_5_gram46_run0 :=
  box12112_5_gram46_run0_eq

def box12112_5_gram46 : Tree 12 := .close 11 0x84318421432142989283936292712180813272302130
private theorem box12112_5_gram46_checked : box12112_5_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram46_run (by decide +kernel)

private def box12112_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram45_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130))).map Grid.toRows)
private def box12112_5_gram47_run0 : Option (Grid 12) := box12112_5_gram47_run0Rows.map Grid.ofRows
private theorem box12112_5_gram47_run0_eq : (box12112_5_gram45_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130)) = box12112_5_gram47_run0 := by decide +kernel

private theorem box12112_5_gram47_run : box12112_5_gram45_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130) = box12112_5_gram47_run0 :=
  box12112_5_gram47_run0_eq

def box12112_5_gram47 : Tree 12 := .close 8 0x81949182842142109286863281322130
private theorem box12112_5_gram47_checked : box12112_5_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram47_run (by decide +kernel)

def box12112_5_gram45 : Tree 12 := .split 0 0x0 2 3 (38382880647231) box12112_5_gram46 box12112_5_gram47
private theorem box12112_5_gram45_checked : box12112_5_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram44_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram45_run box12112_5_gram45_left_eq box12112_5_gram45_right_eq box12112_5_gram46_checked box12112_5_gram47_checked

private def box12112_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram44_right.bind (run row12112Orientation.signs 12 0x843184214321218042989283428593757583758253828132))).map Grid.toRows)
private def box12112_5_gram48_run0 : Option (Grid 12) := box12112_5_gram48_run0Rows.map Grid.ofRows
private theorem box12112_5_gram48_run0_eq : (box12112_5_gram44_right.bind (run row12112Orientation.signs 12 0x843184214321218042989283428593757583758253828132)) = box12112_5_gram48_run0 := by decide +kernel

private theorem box12112_5_gram48_run : box12112_5_gram44_right.bind (run row12112Orientation.signs 12 0x843184214321218042989283428593757583758253828132) = box12112_5_gram48_run0 :=
  box12112_5_gram48_run0_eq

def box12112_5_gram48 : Tree 12 := .close 12 0x843184214321218042989283428593757583758253828132
private theorem box12112_5_gram48_checked : box12112_5_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram48_run (by decide +kernel)

def box12112_5_gram44 : Tree 12 := .split 0 0x0 2 8 (-39866347068119) box12112_5_gram45 box12112_5_gram48
private theorem box12112_5_gram44_checked : box12112_5_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram44_run box12112_5_gram44_left_eq box12112_5_gram44_right_eq box12112_5_gram45_checked box12112_5_gram48_checked

private def box12112_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram43_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_5_gram49_run0 : Option (Grid 12) := box12112_5_gram49_run0Rows.map Grid.ofRows
private theorem box12112_5_gram49_run0_eq : (box12112_5_gram43_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_5_gram49_run0 := by decide +kernel

private theorem box12112_5_gram49_run : box12112_5_gram43_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_5_gram49_run0 :=
  box12112_5_gram49_run0_eq

private def box12112_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram49_run0 0 0 2 8 (-39866347068119) false).map Grid.toRows)
private def box12112_5_gram49_left : Option (Grid 12) := box12112_5_gram49_leftRows.map Grid.ofRows
private theorem box12112_5_gram49_left_eq : splitChild? row12112Orientation.signs box12112_5_gram49_run0 0 0 2 8 (-39866347068119) false = box12112_5_gram49_left := by decide +kernel

private def box12112_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram49_run0 0 0 2 8 (-39866347068119) true).map Grid.toRows)
private def box12112_5_gram49_right : Option (Grid 12) := box12112_5_gram49_rightRows.map Grid.ofRows
private theorem box12112_5_gram49_right_eq : splitChild? row12112Orientation.signs box12112_5_gram49_run0 0 0 2 8 (-39866347068119) true = box12112_5_gram49_right := by decide +kernel

private def box12112_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram49_left.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_5_gram50_run0 : Option (Grid 12) := box12112_5_gram50_run0Rows.map Grid.ofRows
private theorem box12112_5_gram50_run0_eq : (box12112_5_gram49_left.bind (run row12112Orientation.signs 1 0x9286)) = box12112_5_gram50_run0 := by decide +kernel

private theorem box12112_5_gram50_run : box12112_5_gram49_left.bind (run row12112Orientation.signs 1 0x9286) = box12112_5_gram50_run0 :=
  box12112_5_gram50_run0_eq

private def box12112_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram50_run0 0 0 2 3 (38382880647231) false).map Grid.toRows)
private def box12112_5_gram50_left : Option (Grid 12) := box12112_5_gram50_leftRows.map Grid.ofRows
private theorem box12112_5_gram50_left_eq : splitChild? row12112Orientation.signs box12112_5_gram50_run0 0 0 2 3 (38382880647231) false = box12112_5_gram50_left := by decide +kernel

private def box12112_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram50_run0 0 0 2 3 (38382880647231) true).map Grid.toRows)
private def box12112_5_gram50_right : Option (Grid 12) := box12112_5_gram50_rightRows.map Grid.ofRows
private theorem box12112_5_gram50_right_eq : splitChild? row12112Orientation.signs box12112_5_gram50_run0 0 0 2 3 (38382880647231) true = box12112_5_gram50_right := by decide +kernel

private def box12112_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram50_left.bind (run row12112Orientation.signs 14 0x61949184918261828132842164802180429892866082863281322130))).map Grid.toRows)
private def box12112_5_gram51_run0 : Option (Grid 12) := box12112_5_gram51_run0Rows.map Grid.ofRows
private theorem box12112_5_gram51_run0_eq : (box12112_5_gram50_left.bind (run row12112Orientation.signs 14 0x61949184918261828132842164802180429892866082863281322130)) = box12112_5_gram51_run0 := by decide +kernel

private theorem box12112_5_gram51_run : box12112_5_gram50_left.bind (run row12112Orientation.signs 14 0x61949184918261828132842164802180429892866082863281322130) = box12112_5_gram51_run0 :=
  box12112_5_gram51_run0_eq

def box12112_5_gram51 : Tree 12 := .close 14 0x61949184918261828132842164802180429892866082863281322130
private theorem box12112_5_gram51_checked : box12112_5_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram51_run (by decide +kernel)

private def box12112_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram50_right.bind (run row12112Orientation.signs 9 0x819484214298928391829362813292712130))).map Grid.toRows)
private def box12112_5_gram52_run0 : Option (Grid 12) := box12112_5_gram52_run0Rows.map Grid.ofRows
private theorem box12112_5_gram52_run0_eq : (box12112_5_gram50_right.bind (run row12112Orientation.signs 9 0x819484214298928391829362813292712130)) = box12112_5_gram52_run0 := by decide +kernel

private theorem box12112_5_gram52_run : box12112_5_gram50_right.bind (run row12112Orientation.signs 9 0x819484214298928391829362813292712130) = box12112_5_gram52_run0 :=
  box12112_5_gram52_run0_eq

def box12112_5_gram52 : Tree 12 := .close 9 0x819484214298928391829362813292712130
private theorem box12112_5_gram52_checked : box12112_5_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram52_run (by decide +kernel)

def box12112_5_gram50 : Tree 12 := .split 1 0x9286 2 3 (38382880647231) box12112_5_gram51 box12112_5_gram52
private theorem box12112_5_gram50_checked : box12112_5_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram50_run box12112_5_gram50_left_eq box12112_5_gram50_right_eq box12112_5_gram51_checked box12112_5_gram52_checked

private def box12112_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram49_right.bind (run row12112Orientation.signs 23 0x43213210429821866194928391839182618281324381648021809286428532859375758375825382608286328132))).map Grid.toRows)
private def box12112_5_gram53_run0 : Option (Grid 12) := box12112_5_gram53_run0Rows.map Grid.ofRows
private theorem box12112_5_gram53_run0_eq : (box12112_5_gram49_right.bind (run row12112Orientation.signs 23 0x43213210429821866194928391839182618281324381648021809286428532859375758375825382608286328132)) = box12112_5_gram53_run0 := by decide +kernel

private theorem box12112_5_gram53_run : box12112_5_gram49_right.bind (run row12112Orientation.signs 23 0x43213210429821866194928391839182618281324381648021809286428532859375758375825382608286328132) = box12112_5_gram53_run0 :=
  box12112_5_gram53_run0_eq

def box12112_5_gram53 : Tree 12 := .close 23 0x43213210429821866194928391839182618281324381648021809286428532859375758375825382608286328132
private theorem box12112_5_gram53_checked : box12112_5_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram53_run (by decide +kernel)

def box12112_5_gram49 : Tree 12 := .split 2 0x86526532 2 8 (-39866347068119) box12112_5_gram50 box12112_5_gram53
private theorem box12112_5_gram49_checked : box12112_5_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram49_run box12112_5_gram49_left_eq box12112_5_gram49_right_eq box12112_5_gram50_checked box12112_5_gram53_checked

def box12112_5_gram43 : Tree 12 := .split 2 0x72832130 3 6 (-109444566532360) box12112_5_gram44 box12112_5_gram49
private theorem box12112_5_gram43_checked : box12112_5_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram43_run box12112_5_gram43_left_eq box12112_5_gram43_right_eq box12112_5_gram44_checked box12112_5_gram49_checked

private def box12112_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram42_right.bind (run row12112Orientation.signs 16 0x2041423140314321402121304285438184213260213042103210813260322130))).map Grid.toRows)
private def box12112_5_gram54_run0 : Option (Grid 12) := box12112_5_gram54_run0Rows.map Grid.ofRows
private theorem box12112_5_gram54_run0_eq : (box12112_5_gram42_right.bind (run row12112Orientation.signs 16 0x2041423140314321402121304285438184213260213042103210813260322130)) = box12112_5_gram54_run0 := by decide +kernel

private theorem box12112_5_gram54_run : box12112_5_gram42_right.bind (run row12112Orientation.signs 16 0x2041423140314321402121304285438184213260213042103210813260322130) = box12112_5_gram54_run0 :=
  box12112_5_gram54_run0_eq

def box12112_5_gram54 : Tree 12 := .close 16 0x2041423140314321402121304285438184213260213042103210813260322130
private theorem box12112_5_gram54_checked : box12112_5_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram54_run (by decide +kernel)

def box12112_5_gram42 : Tree 12 := .split 1 0x4285 2 3 (60475106196515) box12112_5_gram43 box12112_5_gram54
private theorem box12112_5_gram42_checked : box12112_5_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram42_run box12112_5_gram42_left_eq box12112_5_gram42_right_eq box12112_5_gram43_checked box12112_5_gram54_checked

def box12112_5_gram20 : Tree 12 := .split 1 0x7263 2 8 (-63442039038289) box12112_5_gram21 box12112_5_gram42
private theorem box12112_5_gram20_checked : box12112_5_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram20_run box12112_5_gram20_left_eq box12112_5_gram20_right_eq box12112_5_gram21_checked box12112_5_gram42_checked

def box12112_5_gram18 : Tree 12 := .split 0 0x0 3 6 (-133624624793258) box12112_5_gram19 box12112_5_gram20
private theorem box12112_5_gram18_checked : box12112_5_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram18_run box12112_5_gram18_left_eq box12112_5_gram18_right_eq box12112_5_gram19_checked box12112_5_gram20_checked

def box12112_5_gram2 : Tree 12 := .split 8 0x32606032326060323260b26360326130 2 8 (-110593422978630) box12112_5_gram3 box12112_5_gram18
theorem box12112_5_gram2_checked : box12112_5_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram2_run box12112_5_gram2_left_eq box12112_5_gram2_right_eq box12112_5_gram3_checked box12112_5_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
