module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12269_0_start : Option (Grid 12) := box12269_0_startRows.map Grid.ofRows
private theorem box12269_0_start_eq : (some (angleStart row12269Pattern row12269Cuts (203787883138514, 204157319045446))) = box12269_0_start := by decide +kernel

private def box12269_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_start.bind (run row12269Orientation.signs 4 0x3210213032102130))).map Grid.toRows)
private def box12269_0_gram0_run0 : Option (Grid 12) := box12269_0_gram0_run0Rows.map Grid.ofRows
private theorem box12269_0_gram0_run0_eq : (box12269_0_start.bind (run row12269Orientation.signs 4 0x3210213032102130)) = box12269_0_gram0_run0 := by decide +kernel

private theorem box12269_0_gram0_run : box12269_0_start.bind (run row12269Orientation.signs 4 0x3210213032102130) = box12269_0_gram0_run0 :=
  box12269_0_gram0_run0_eq

private def box12269_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram0_run0 0 0 3 6 (108883598559678) false).map Grid.toRows)
private def box12269_0_gram0_left : Option (Grid 12) := box12269_0_gram0_leftRows.map Grid.ofRows
private theorem box12269_0_gram0_left_eq : splitChild? row12269Orientation.signs box12269_0_gram0_run0 0 0 3 6 (108883598559678) false = box12269_0_gram0_left := by decide +kernel

private def box12269_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram0_run0 0 0 3 6 (108883598559678) true).map Grid.toRows)
private def box12269_0_gram0_right : Option (Grid 12) := box12269_0_gram0_rightRows.map Grid.ofRows
private theorem box12269_0_gram0_right_eq : splitChild? row12269Orientation.signs box12269_0_gram0_run0 0 0 3 6 (108883598559678) true = box12269_0_gram0_right := by decide +kernel

private theorem box12269_0_gram1_run : box12269_0_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_0_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_0_gram0_left

private def box12269_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram0_left 0 0 2 8 (-81041265027343) false).map Grid.toRows)
private def box12269_0_gram1_left : Option (Grid 12) := box12269_0_gram1_leftRows.map Grid.ofRows
private theorem box12269_0_gram1_left_eq : splitChild? row12269Orientation.signs box12269_0_gram0_left 0 0 2 8 (-81041265027343) false = box12269_0_gram1_left := by decide +kernel

private def box12269_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram0_left 0 0 2 8 (-81041265027343) true).map Grid.toRows)
private def box12269_0_gram1_right : Option (Grid 12) := box12269_0_gram1_rightRows.map Grid.ofRows
private theorem box12269_0_gram1_right_eq : splitChild? row12269Orientation.signs box12269_0_gram0_left 0 0 2 8 (-81041265027343) true = box12269_0_gram1_right := by decide +kernel

private def box12269_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram1_left.bind (run row12269Orientation.signs 9 0xb65282b5b28582b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_0_gram2_run0 : Option (Grid 12) := box12269_0_gram2_run0Rows.map Grid.ofRows
private theorem box12269_0_gram2_run0_eq : (box12269_0_gram1_left.bind (run row12269Orientation.signs 9 0xb65282b5b28582b5b28582b5b28582b5b285)) = box12269_0_gram2_run0 := by decide +kernel

private theorem box12269_0_gram2_run : box12269_0_gram1_left.bind (run row12269Orientation.signs 9 0xb65282b5b28582b5b28582b5b28582b5b285) = box12269_0_gram2_run0 :=
  box12269_0_gram2_run0_eq

private def box12269_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram2_run0 0 0 2 3 (80956178438483) false).map Grid.toRows)
private def box12269_0_gram2_left : Option (Grid 12) := box12269_0_gram2_leftRows.map Grid.ofRows
private theorem box12269_0_gram2_left_eq : splitChild? row12269Orientation.signs box12269_0_gram2_run0 0 0 2 3 (80956178438483) false = box12269_0_gram2_left := by decide +kernel

private def box12269_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram2_run0 0 0 2 3 (80956178438483) true).map Grid.toRows)
private def box12269_0_gram2_right : Option (Grid 12) := box12269_0_gram2_rightRows.map Grid.ofRows
private theorem box12269_0_gram2_right_eq : splitChild? row12269Orientation.signs box12269_0_gram2_run0 0 0 2 3 (80956178438483) true = box12269_0_gram2_right := by decide +kernel

private def box12269_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram2_left.bind (run row12269Orientation.signs 16 0xb1322180b38681b2b63263206082b132b12086b2b082b632b083b38260322130))).map Grid.toRows)
private def box12269_0_gram3_run0 : Option (Grid 12) := box12269_0_gram3_run0Rows.map Grid.ofRows
private theorem box12269_0_gram3_run0_eq : (box12269_0_gram2_left.bind (run row12269Orientation.signs 16 0xb1322180b38681b2b63263206082b132b12086b2b082b632b083b38260322130)) = box12269_0_gram3_run0 := by decide +kernel

private theorem box12269_0_gram3_run : box12269_0_gram2_left.bind (run row12269Orientation.signs 16 0xb1322180b38681b2b63263206082b132b12086b2b082b632b083b38260322130) = box12269_0_gram3_run0 :=
  box12269_0_gram3_run0_eq

private def box12269_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram3_run0 0 0 3 6 (59169337806506) false).map Grid.toRows)
private def box12269_0_gram3_left : Option (Grid 12) := box12269_0_gram3_leftRows.map Grid.ofRows
private theorem box12269_0_gram3_left_eq : splitChild? row12269Orientation.signs box12269_0_gram3_run0 0 0 3 6 (59169337806506) false = box12269_0_gram3_left := by decide +kernel

private def box12269_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram3_run0 0 0 3 6 (59169337806506) true).map Grid.toRows)
private def box12269_0_gram3_right : Option (Grid 12) := box12269_0_gram3_rightRows.map Grid.ofRows
private theorem box12269_0_gram3_right_eq : splitChild? row12269Orientation.signs box12269_0_gram3_run0 0 0 3 6 (59169337806506) true = box12269_0_gram3_right := by decide +kernel

private def box12269_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram3_left.bind (run row12269Orientation.signs 22 0xb3a7a3b6b382b632a6716180b6a7328681638063b382638286328132b7212130328686b2b632a67172616130))).map Grid.toRows)
private def box12269_0_gram4_run0 : Option (Grid 12) := box12269_0_gram4_run0Rows.map Grid.ofRows
private theorem box12269_0_gram4_run0_eq : (box12269_0_gram3_left.bind (run row12269Orientation.signs 22 0xb3a7a3b6b382b632a6716180b6a7328681638063b382638286328132b7212130328686b2b632a67172616130)) = box12269_0_gram4_run0 := by decide +kernel

private theorem box12269_0_gram4_run : box12269_0_gram3_left.bind (run row12269Orientation.signs 22 0xb3a7a3b6b382b632a6716180b6a7328681638063b382638286328132b7212130328686b2b632a67172616130) = box12269_0_gram4_run0 :=
  box12269_0_gram4_run0_eq

def box12269_0_gram4 : Tree 12 := .close 22 0xb3a7a3b6b382b632a6716180b6a7328681638063b382638286328132b7212130328686b2b632a67172616130
private theorem box12269_0_gram4_checked : box12269_0_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box12269_0_gram4_run (by decide +kernel)

private def box12269_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram3_right.bind (run row12269Orientation.signs 3 0x63b2b6828632))).map Grid.toRows)
private def box12269_0_gram5_run0 : Option (Grid 12) := box12269_0_gram5_run0Rows.map Grid.ofRows
private theorem box12269_0_gram5_run0_eq : (box12269_0_gram3_right.bind (run row12269Orientation.signs 3 0x63b2b6828632)) = box12269_0_gram5_run0 := by decide +kernel

private theorem box12269_0_gram5_run : box12269_0_gram3_right.bind (run row12269Orientation.signs 3 0x63b2b6828632) = box12269_0_gram5_run0 :=
  box12269_0_gram5_run0_eq

def box12269_0_gram5 : Tree 12 := .close 3 0x63b2b6828632
private theorem box12269_0_gram5_checked : box12269_0_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_0_gram5_run (by decide +kernel)

def box12269_0_gram3 : Tree 12 := .split 16 0xb1322180b38681b2b63263206082b132b12086b2b082b632b083b38260322130 3 6 (59169337806506) box12269_0_gram4 box12269_0_gram5
private theorem box12269_0_gram3_checked : box12269_0_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_0_gram3_run box12269_0_gram3_left_eq box12269_0_gram3_right_eq box12269_0_gram4_checked box12269_0_gram5_checked

private def box12269_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram2_right.bind (run row12269Orientation.signs 32 0xb6a7a6b3a65363b2b6326532a5b153b8a3b7b6a7a19491b2b382b18281325132a671b7212130321051b2b18281326132613021303210b183b382813260322130))).map Grid.toRows)
private def box12269_0_gram6_run0 : Option (Grid 12) := box12269_0_gram6_run0Rows.map Grid.ofRows
private theorem box12269_0_gram6_run0_eq : (box12269_0_gram2_right.bind (run row12269Orientation.signs 32 0xb6a7a6b3a65363b2b6326532a5b153b8a3b7b6a7a19491b2b382b18281325132a671b7212130321051b2b18281326132613021303210b183b382813260322130)) = box12269_0_gram6_run0 := by decide +kernel

private theorem box12269_0_gram6_run : box12269_0_gram2_right.bind (run row12269Orientation.signs 32 0xb6a7a6b3a65363b2b6326532a5b153b8a3b7b6a7a19491b2b382b18281325132a671b7212130321051b2b18281326132613021303210b183b382813260322130) = box12269_0_gram6_run0 :=
  box12269_0_gram6_run0_eq

def box12269_0_gram6 : Tree 12 := .close 32 0xb6a7a6b3a65363b2b6326532a5b153b8a3b7b6a7a19491b2b382b18281325132a671b7212130321051b2b18281326132613021303210b183b382813260322130
private theorem box12269_0_gram6_checked : box12269_0_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box12269_0_gram6_run (by decide +kernel)

def box12269_0_gram2 : Tree 12 := .split 9 0xb65282b5b28582b5b28582b5b28582b5b285 2 3 (80956178438483) box12269_0_gram3 box12269_0_gram6
private theorem box12269_0_gram2_checked : box12269_0_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_0_gram2_run box12269_0_gram2_left_eq box12269_0_gram2_right_eq box12269_0_gram3_checked box12269_0_gram6_checked

private def box12269_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_0_gram7_run0 : Option (Grid 12) := box12269_0_gram7_run0Rows.map Grid.ofRows
private theorem box12269_0_gram7_run0_eq : (box12269_0_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_0_gram7_run0 := by decide +kernel

private theorem box12269_0_gram7_run : box12269_0_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_0_gram7_run0 :=
  box12269_0_gram7_run0_eq

private def box12269_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram7_run0 0 0 2 3 (81041264451234) false).map Grid.toRows)
private def box12269_0_gram7_left : Option (Grid 12) := box12269_0_gram7_leftRows.map Grid.ofRows
private theorem box12269_0_gram7_left_eq : splitChild? row12269Orientation.signs box12269_0_gram7_run0 0 0 2 3 (81041264451234) false = box12269_0_gram7_left := by decide +kernel

private def box12269_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram7_run0 0 0 2 3 (81041264451234) true).map Grid.toRows)
private def box12269_0_gram7_right : Option (Grid 12) := box12269_0_gram7_rightRows.map Grid.ofRows
private theorem box12269_0_gram7_right_eq : splitChild? row12269Orientation.signs box12269_0_gram7_run0 0 0 2 3 (81041264451234) true = box12269_0_gram7_right := by decide +kernel

private def box12269_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram7_left.bind (run row12269Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12269_0_gram8_run0 : Option (Grid 12) := box12269_0_gram8_run0Rows.map Grid.ofRows
private theorem box12269_0_gram8_run0_eq : (box12269_0_gram7_left.bind (run row12269Orientation.signs 1 0x2130)) = box12269_0_gram8_run0 := by decide +kernel

private theorem box12269_0_gram8_run : box12269_0_gram7_left.bind (run row12269Orientation.signs 1 0x2130) = box12269_0_gram8_run0 :=
  box12269_0_gram8_run0_eq

private def box12269_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram8_run0 0 0 3 6 (61246738316794) false).map Grid.toRows)
private def box12269_0_gram8_left : Option (Grid 12) := box12269_0_gram8_leftRows.map Grid.ofRows
private theorem box12269_0_gram8_left_eq : splitChild? row12269Orientation.signs box12269_0_gram8_run0 0 0 3 6 (61246738316794) false = box12269_0_gram8_left := by decide +kernel

private def box12269_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram8_run0 0 0 3 6 (61246738316794) true).map Grid.toRows)
private def box12269_0_gram8_right : Option (Grid 12) := box12269_0_gram8_rightRows.map Grid.ofRows
private theorem box12269_0_gram8_right_eq : splitChild? row12269Orientation.signs box12269_0_gram8_run0 0 0 3 6 (61246738316794) true = box12269_0_gram8_right := by decide +kernel

private def box12269_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram8_left.bind (run row12269Orientation.signs 10 0x9286927682637263638286323286826386526532))).map Grid.toRows)
private def box12269_0_gram9_run0 : Option (Grid 12) := box12269_0_gram9_run0Rows.map Grid.ofRows
private theorem box12269_0_gram9_run0_eq : (box12269_0_gram8_left.bind (run row12269Orientation.signs 10 0x9286927682637263638286323286826386526532)) = box12269_0_gram9_run0 := by decide +kernel

private theorem box12269_0_gram9_run : box12269_0_gram8_left.bind (run row12269Orientation.signs 10 0x9286927682637263638286323286826386526532) = box12269_0_gram9_run0 :=
  box12269_0_gram9_run0_eq

def box12269_0_gram9 : Tree 12 := .close 10 0x9286927682637263638286323286826386526532
private theorem box12269_0_gram9_checked : box12269_0_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box12269_0_gram9_run (by decide +kernel)

private def box12269_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram8_right.bind (run row12269Orientation.signs 2 0x72636032))).map Grid.toRows)
private def box12269_0_gram10_run0 : Option (Grid 12) := box12269_0_gram10_run0Rows.map Grid.ofRows
private theorem box12269_0_gram10_run0_eq : (box12269_0_gram8_right.bind (run row12269Orientation.signs 2 0x72636032)) = box12269_0_gram10_run0 := by decide +kernel

private theorem box12269_0_gram10_run : box12269_0_gram8_right.bind (run row12269Orientation.signs 2 0x72636032) = box12269_0_gram10_run0 :=
  box12269_0_gram10_run0_eq

private def box12269_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram10_run0 0 0 2 8 (-47325571550627) false).map Grid.toRows)
private def box12269_0_gram10_left : Option (Grid 12) := box12269_0_gram10_leftRows.map Grid.ofRows
private theorem box12269_0_gram10_left_eq : splitChild? row12269Orientation.signs box12269_0_gram10_run0 0 0 2 8 (-47325571550627) false = box12269_0_gram10_left := by decide +kernel

private def box12269_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram10_run0 0 0 2 8 (-47325571550627) true).map Grid.toRows)
private def box12269_0_gram10_right : Option (Grid 12) := box12269_0_gram10_rightRows.map Grid.ofRows
private theorem box12269_0_gram10_right_eq : splitChild? row12269Orientation.signs box12269_0_gram10_run0 0 0 2 8 (-47325571550627) true = box12269_0_gram10_right := by decide +kernel

private def box12269_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram10_left.bind (run row12269Orientation.signs 8 0xb362b620b082b683b083b382b2858632))).map Grid.toRows)
private def box12269_0_gram11_run0 : Option (Grid 12) := box12269_0_gram11_run0Rows.map Grid.ofRows
private theorem box12269_0_gram11_run0_eq : (box12269_0_gram10_left.bind (run row12269Orientation.signs 8 0xb362b620b082b683b083b382b2858632)) = box12269_0_gram11_run0 := by decide +kernel

private theorem box12269_0_gram11_run : box12269_0_gram10_left.bind (run row12269Orientation.signs 8 0xb362b620b082b683b083b382b2858632) = box12269_0_gram11_run0 :=
  box12269_0_gram11_run0_eq

def box12269_0_gram11 : Tree 12 := .close 8 0xb362b620b082b683b083b382b2858632
private theorem box12269_0_gram11_checked : box12269_0_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_0_gram11_run (by decide +kernel)

private def box12269_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram10_right.bind (run row12269Orientation.signs 5 0x31202183817287628620))).map Grid.toRows)
private def box12269_0_gram12_run0 : Option (Grid 12) := box12269_0_gram12_run0Rows.map Grid.ofRows
private theorem box12269_0_gram12_run0_eq : (box12269_0_gram10_right.bind (run row12269Orientation.signs 5 0x31202183817287628620)) = box12269_0_gram12_run0 := by decide +kernel

private theorem box12269_0_gram12_run : box12269_0_gram10_right.bind (run row12269Orientation.signs 5 0x31202183817287628620) = box12269_0_gram12_run0 :=
  box12269_0_gram12_run0_eq

def box12269_0_gram12 : Tree 12 := .close 5 0x31202183817287628620
private theorem box12269_0_gram12_checked : box12269_0_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_0_gram12_run (by decide +kernel)

def box12269_0_gram10 : Tree 12 := .split 2 0x72636032 2 8 (-47325571550627) box12269_0_gram11 box12269_0_gram12
private theorem box12269_0_gram10_checked : box12269_0_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box12269_0_gram10_run box12269_0_gram10_left_eq box12269_0_gram10_right_eq box12269_0_gram11_checked box12269_0_gram12_checked

def box12269_0_gram8 : Tree 12 := .split 1 0x2130 3 6 (61246738316794) box12269_0_gram9 box12269_0_gram10
private theorem box12269_0_gram8_checked : box12269_0_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box12269_0_gram8_run box12269_0_gram8_left_eq box12269_0_gram8_right_eq box12269_0_gram9_checked box12269_0_gram10_checked

private def box12269_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram7_right.bind (run row12269Orientation.signs 19 0xb3213210b182b25386526532b32121303210b182b132813221303210b1838132213032102130))).map Grid.toRows)
private def box12269_0_gram13_run0 : Option (Grid 12) := box12269_0_gram13_run0Rows.map Grid.ofRows
private theorem box12269_0_gram13_run0_eq : (box12269_0_gram7_right.bind (run row12269Orientation.signs 19 0xb3213210b182b25386526532b32121303210b182b132813221303210b1838132213032102130)) = box12269_0_gram13_run0 := by decide +kernel

private theorem box12269_0_gram13_run : box12269_0_gram7_right.bind (run row12269Orientation.signs 19 0xb3213210b182b25386526532b32121303210b182b132813221303210b1838132213032102130) = box12269_0_gram13_run0 :=
  box12269_0_gram13_run0_eq

private def box12269_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram13_run0 0 0 3 6 (56454451514745) false).map Grid.toRows)
private def box12269_0_gram13_left : Option (Grid 12) := box12269_0_gram13_leftRows.map Grid.ofRows
private theorem box12269_0_gram13_left_eq : splitChild? row12269Orientation.signs box12269_0_gram13_run0 0 0 3 6 (56454451514745) false = box12269_0_gram13_left := by decide +kernel

private def box12269_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram13_run0 0 0 3 6 (56454451514745) true).map Grid.toRows)
private def box12269_0_gram13_right : Option (Grid 12) := box12269_0_gram13_rightRows.map Grid.ofRows
private theorem box12269_0_gram13_right_eq : splitChild? row12269Orientation.signs box12269_0_gram13_run0 0 0 3 6 (56454451514745) true = box12269_0_gram13_right := by decide +kernel

private def box12269_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram13_left.bind (run row12269Orientation.signs 6 0xb253b3828263b25365326132))).map Grid.toRows)
private def box12269_0_gram14_run0 : Option (Grid 12) := box12269_0_gram14_run0Rows.map Grid.ofRows
private theorem box12269_0_gram14_run0_eq : (box12269_0_gram13_left.bind (run row12269Orientation.signs 6 0xb253b3828263b25365326132)) = box12269_0_gram14_run0 := by decide +kernel

private theorem box12269_0_gram14_run : box12269_0_gram13_left.bind (run row12269Orientation.signs 6 0xb253b3828263b25365326132) = box12269_0_gram14_run0 :=
  box12269_0_gram14_run0_eq

private def box12269_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram14_run0 0 0 2 8 (-49959665282931) false).map Grid.toRows)
private def box12269_0_gram14_left : Option (Grid 12) := box12269_0_gram14_leftRows.map Grid.ofRows
private theorem box12269_0_gram14_left_eq : splitChild? row12269Orientation.signs box12269_0_gram14_run0 0 0 2 8 (-49959665282931) false = box12269_0_gram14_left := by decide +kernel

private def box12269_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram14_run0 0 0 2 8 (-49959665282931) true).map Grid.toRows)
private def box12269_0_gram14_right : Option (Grid 12) := box12269_0_gram14_rightRows.map Grid.ofRows
private theorem box12269_0_gram14_right_eq : splitChild? row12269Orientation.signs box12269_0_gram14_run0 0 0 2 8 (-49959665282931) true = box12269_0_gram14_right := by decide +kernel

private def box12269_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram14_left.bind (run row12269Orientation.signs 20 0x63baa3b7b6a7b386b382b732b632a6717296b3869286b685b28582636582b3826382618286328132))).map Grid.toRows)
private def box12269_0_gram15_run0 : Option (Grid 12) := box12269_0_gram15_run0Rows.map Grid.ofRows
private theorem box12269_0_gram15_run0_eq : (box12269_0_gram14_left.bind (run row12269Orientation.signs 20 0x63baa3b7b6a7b386b382b732b632a6717296b3869286b685b28582636582b3826382618286328132)) = box12269_0_gram15_run0 := by decide +kernel

private theorem box12269_0_gram15_run : box12269_0_gram14_left.bind (run row12269Orientation.signs 20 0x63baa3b7b6a7b386b382b732b632a6717296b3869286b685b28582636582b3826382618286328132) = box12269_0_gram15_run0 :=
  box12269_0_gram15_run0_eq

def box12269_0_gram15 : Tree 12 := .close 20 0x63baa3b7b6a7b386b382b732b632a6717296b3869286b685b28582636582b3826382618286328132
private theorem box12269_0_gram15_checked : box12269_0_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box12269_0_gram15_run (by decide +kernel)

private def box12269_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram14_right.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_0_gram16_run0 : Option (Grid 12) := box12269_0_gram16_run0Rows.map Grid.ofRows
private theorem box12269_0_gram16_run0_eq : (box12269_0_gram14_right.bind (run row12269Orientation.signs 1 0x8632)) = box12269_0_gram16_run0 := by decide +kernel

private theorem box12269_0_gram16_run : box12269_0_gram14_right.bind (run row12269Orientation.signs 1 0x8632) = box12269_0_gram16_run0 :=
  box12269_0_gram16_run0_eq

def box12269_0_gram16 : Tree 12 := .close 1 0x8632
private theorem box12269_0_gram16_checked : box12269_0_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box12269_0_gram16_run (by decide +kernel)

def box12269_0_gram14 : Tree 12 := .split 6 0xb253b3828263b25365326132 2 8 (-49959665282931) box12269_0_gram15 box12269_0_gram16
private theorem box12269_0_gram14_checked : box12269_0_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box12269_0_gram14_run box12269_0_gram14_left_eq box12269_0_gram14_right_eq box12269_0_gram15_checked box12269_0_gram16_checked

private def box12269_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram13_right.bind (run row12269Orientation.signs 6 0x816286528632653261326130))).map Grid.toRows)
private def box12269_0_gram17_run0 : Option (Grid 12) := box12269_0_gram17_run0Rows.map Grid.ofRows
private theorem box12269_0_gram17_run0_eq : (box12269_0_gram13_right.bind (run row12269Orientation.signs 6 0x816286528632653261326130)) = box12269_0_gram17_run0 := by decide +kernel

private theorem box12269_0_gram17_run : box12269_0_gram13_right.bind (run row12269Orientation.signs 6 0x816286528632653261326130) = box12269_0_gram17_run0 :=
  box12269_0_gram17_run0_eq

def box12269_0_gram17 : Tree 12 := .close 6 0x816286528632653261326130
private theorem box12269_0_gram17_checked : box12269_0_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box12269_0_gram17_run (by decide +kernel)

def box12269_0_gram13 : Tree 12 := .split 19 0xb3213210b182b25386526532b32121303210b182b132813221303210b1838132213032102130 3 6 (56454451514745) box12269_0_gram14 box12269_0_gram17
private theorem box12269_0_gram13_checked : box12269_0_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box12269_0_gram13_run box12269_0_gram13_left_eq box12269_0_gram13_right_eq box12269_0_gram14_checked box12269_0_gram17_checked

def box12269_0_gram7 : Tree 12 := .split 1 0xb285 2 3 (81041264451234) box12269_0_gram8 box12269_0_gram13
private theorem box12269_0_gram7_checked : box12269_0_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_0_gram7_run box12269_0_gram7_left_eq box12269_0_gram7_right_eq box12269_0_gram8_checked box12269_0_gram13_checked

def box12269_0_gram1 : Tree 12 := .split 0 0x0 2 8 (-81041265027343) box12269_0_gram2 box12269_0_gram7
private theorem box12269_0_gram1_checked : box12269_0_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_0_gram1_run box12269_0_gram1_left_eq box12269_0_gram1_right_eq box12269_0_gram2_checked box12269_0_gram7_checked

private def box12269_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_0_gram18_run0 : Option (Grid 12) := box12269_0_gram18_run0Rows.map Grid.ofRows
private theorem box12269_0_gram18_run0_eq : (box12269_0_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_0_gram18_run0 := by decide +kernel

private theorem box12269_0_gram18_run : box12269_0_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_0_gram18_run0 :=
  box12269_0_gram18_run0_eq

private def box12269_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram18_run0 0 0 2 8 (-81041265027343) false).map Grid.toRows)
private def box12269_0_gram18_left : Option (Grid 12) := box12269_0_gram18_leftRows.map Grid.ofRows
private theorem box12269_0_gram18_left_eq : splitChild? row12269Orientation.signs box12269_0_gram18_run0 0 0 2 8 (-81041265027343) false = box12269_0_gram18_left := by decide +kernel

private def box12269_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram18_run0 0 0 2 8 (-81041265027343) true).map Grid.toRows)
private def box12269_0_gram18_right : Option (Grid 12) := box12269_0_gram18_rightRows.map Grid.ofRows
private theorem box12269_0_gram18_right_eq : splitChild? row12269Orientation.signs box12269_0_gram18_run0 0 0 2 8 (-81041265027343) true = box12269_0_gram18_right := by decide +kernel

private def box12269_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram18_left.bind (run row12269Orientation.signs 14 0x32b8b28582b5b28582b5b28582b5b285b65282b5b285658282b5b285))).map Grid.toRows)
private def box12269_0_gram19_run0 : Option (Grid 12) := box12269_0_gram19_run0Rows.map Grid.ofRows
private theorem box12269_0_gram19_run0_eq : (box12269_0_gram18_left.bind (run row12269Orientation.signs 14 0x32b8b28582b5b28582b5b28582b5b285b65282b5b285658282b5b285)) = box12269_0_gram19_run0 := by decide +kernel

private theorem box12269_0_gram19_run : box12269_0_gram18_left.bind (run row12269Orientation.signs 14 0x32b8b28582b5b28582b5b28582b5b285b65282b5b285658282b5b285) = box12269_0_gram19_run0 :=
  box12269_0_gram19_run0_eq

private def box12269_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram19_run0 0 0 2 3 (80956178438483) false).map Grid.toRows)
private def box12269_0_gram19_left : Option (Grid 12) := box12269_0_gram19_leftRows.map Grid.ofRows
private theorem box12269_0_gram19_left_eq : splitChild? row12269Orientation.signs box12269_0_gram19_run0 0 0 2 3 (80956178438483) false = box12269_0_gram19_left := by decide +kernel

private def box12269_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram19_run0 0 0 2 3 (80956178438483) true).map Grid.toRows)
private def box12269_0_gram19_right : Option (Grid 12) := box12269_0_gram19_rightRows.map Grid.ofRows
private theorem box12269_0_gram19_right_eq : splitChild? row12269Orientation.signs box12269_0_gram19_run0 0 0 2 3 (80956178438483) true = box12269_0_gram19_right := by decide +kernel

private def box12269_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram19_left.bind (run row12269Orientation.signs 12 0x906363b2b63263b8329892b3b68393b2b682b38293628632))).map Grid.toRows)
private def box12269_0_gram20_run0 : Option (Grid 12) := box12269_0_gram20_run0Rows.map Grid.ofRows
private theorem box12269_0_gram20_run0_eq : (box12269_0_gram19_left.bind (run row12269Orientation.signs 12 0x906363b2b63263b8329892b3b68393b2b682b38293628632)) = box12269_0_gram20_run0 := by decide +kernel

private theorem box12269_0_gram20_run : box12269_0_gram19_left.bind (run row12269Orientation.signs 12 0x906363b2b63263b8329892b3b68393b2b682b38293628632) = box12269_0_gram20_run0 :=
  box12269_0_gram20_run0_eq

def box12269_0_gram20 : Tree 12 := .close 12 0x906363b2b63263b8329892b3b68393b2b682b38293628632
private theorem box12269_0_gram20_checked : box12269_0_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box12269_0_gram20_run (by decide +kernel)

private def box12269_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram19_right.bind (run row12269Orientation.signs 18 0xb27172616130213061203210b18260828162863261326032213061203210b183b3822130))).map Grid.toRows)
private def box12269_0_gram21_run0 : Option (Grid 12) := box12269_0_gram21_run0Rows.map Grid.ofRows
private theorem box12269_0_gram21_run0_eq : (box12269_0_gram19_right.bind (run row12269Orientation.signs 18 0xb27172616130213061203210b18260828162863261326032213061203210b183b3822130)) = box12269_0_gram21_run0 := by decide +kernel

private theorem box12269_0_gram21_run : box12269_0_gram19_right.bind (run row12269Orientation.signs 18 0xb27172616130213061203210b18260828162863261326032213061203210b183b3822130) = box12269_0_gram21_run0 :=
  box12269_0_gram21_run0_eq

def box12269_0_gram21 : Tree 12 := .close 18 0xb27172616130213061203210b18260828162863261326032213061203210b183b3822130
private theorem box12269_0_gram21_checked : box12269_0_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box12269_0_gram21_run (by decide +kernel)

def box12269_0_gram19 : Tree 12 := .split 14 0x32b8b28582b5b28582b5b28582b5b285b65282b5b285658282b5b285 2 3 (80956178438483) box12269_0_gram20 box12269_0_gram21
private theorem box12269_0_gram19_checked : box12269_0_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box12269_0_gram19_run box12269_0_gram19_left_eq box12269_0_gram19_right_eq box12269_0_gram20_checked box12269_0_gram21_checked

private def box12269_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram18_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_0_gram22_run0 : Option (Grid 12) := box12269_0_gram22_run0Rows.map Grid.ofRows
private theorem box12269_0_gram22_run0_eq : (box12269_0_gram18_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_0_gram22_run0 := by decide +kernel

private theorem box12269_0_gram22_run : box12269_0_gram18_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_0_gram22_run0 :=
  box12269_0_gram22_run0_eq

private def box12269_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram22_run0 0 0 2 3 (81041264451234) false).map Grid.toRows)
private def box12269_0_gram22_left : Option (Grid 12) := box12269_0_gram22_leftRows.map Grid.ofRows
private theorem box12269_0_gram22_left_eq : splitChild? row12269Orientation.signs box12269_0_gram22_run0 0 0 2 3 (81041264451234) false = box12269_0_gram22_left := by decide +kernel

private def box12269_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_0_gram22_run0 0 0 2 3 (81041264451234) true).map Grid.toRows)
private def box12269_0_gram22_right : Option (Grid 12) := box12269_0_gram22_rightRows.map Grid.ofRows
private theorem box12269_0_gram22_right_eq : splitChild? row12269Orientation.signs box12269_0_gram22_run0 0 0 2 3 (81041264451234) true = box12269_0_gram22_right := by decide +kernel

private def box12269_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram22_left.bind (run row12269Orientation.signs 18 0x605265326380862032b86083b39293625062605286209286658360836382862086326032))).map Grid.toRows)
private def box12269_0_gram23_run0 : Option (Grid 12) := box12269_0_gram23_run0Rows.map Grid.ofRows
private theorem box12269_0_gram23_run0_eq : (box12269_0_gram22_left.bind (run row12269Orientation.signs 18 0x605265326380862032b86083b39293625062605286209286658360836382862086326032)) = box12269_0_gram23_run0 := by decide +kernel

private theorem box12269_0_gram23_run : box12269_0_gram22_left.bind (run row12269Orientation.signs 18 0x605265326380862032b86083b39293625062605286209286658360836382862086326032) = box12269_0_gram23_run0 :=
  box12269_0_gram23_run0_eq

def box12269_0_gram23 : Tree 12 := .close 18 0x605265326380862032b86083b39293625062605286209286658360836382862086326032
private theorem box12269_0_gram23_checked : box12269_0_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box12269_0_gram23_run (by decide +kernel)

private def box12269_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_0_gram22_right.bind (run row12269Orientation.signs 12 0x827187617261862121306120321061838132213032102130))).map Grid.toRows)
private def box12269_0_gram24_run0 : Option (Grid 12) := box12269_0_gram24_run0Rows.map Grid.ofRows
private theorem box12269_0_gram24_run0_eq : (box12269_0_gram22_right.bind (run row12269Orientation.signs 12 0x827187617261862121306120321061838132213032102130)) = box12269_0_gram24_run0 := by decide +kernel

private theorem box12269_0_gram24_run : box12269_0_gram22_right.bind (run row12269Orientation.signs 12 0x827187617261862121306120321061838132213032102130) = box12269_0_gram24_run0 :=
  box12269_0_gram24_run0_eq

def box12269_0_gram24 : Tree 12 := .close 12 0x827187617261862121306120321061838132213032102130
private theorem box12269_0_gram24_checked : box12269_0_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box12269_0_gram24_run (by decide +kernel)

def box12269_0_gram22 : Tree 12 := .split 1 0xb285 2 3 (81041264451234) box12269_0_gram23 box12269_0_gram24
private theorem box12269_0_gram22_checked : box12269_0_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box12269_0_gram22_run box12269_0_gram22_left_eq box12269_0_gram22_right_eq box12269_0_gram23_checked box12269_0_gram24_checked

def box12269_0_gram18 : Tree 12 := .split 1 0x8673 2 8 (-81041265027343) box12269_0_gram19 box12269_0_gram22
private theorem box12269_0_gram18_checked : box12269_0_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_0_gram18_run box12269_0_gram18_left_eq box12269_0_gram18_right_eq box12269_0_gram19_checked box12269_0_gram22_checked

def box12269_0_gram0 : Tree 12 := .split 4 0x3210213032102130 3 6 (108883598559678) box12269_0_gram1 box12269_0_gram18
private theorem box12269_0_gram0_checked : box12269_0_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_0_start = true :=
  Tree.checkToFrom_split_eq box12269_0_gram0_run box12269_0_gram0_left_eq box12269_0_gram0_right_eq box12269_0_gram1_checked box12269_0_gram18_checked

def box12269_0 : CoherenceTree 12 := .box box12269_0_gram0

theorem box12269_0_checked : box12269_0.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12269_0_gram0)
    box12269_0_start_eq box12269_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
