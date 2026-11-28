module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_27_gram416_run : box12112_27_gram376_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram376_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram376_right

private def box12112_27_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram376_right 0 0 3 6 (-50130100256815) false).map Grid.toRows)
private def box12112_27_gram416_left : Option (Grid 12) := box12112_27_gram416_leftRows.map Grid.ofRows
private theorem box12112_27_gram416_left_eq : splitChild? row12112Orientation.signs box12112_27_gram376_right 0 0 3 6 (-50130100256815) false = box12112_27_gram416_left := by decide +kernel

private def box12112_27_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram376_right 0 0 3 6 (-50130100256815) true).map Grid.toRows)
private def box12112_27_gram416_right : Option (Grid 12) := box12112_27_gram416_rightRows.map Grid.ofRows
private theorem box12112_27_gram416_right_eq : splitChild? row12112Orientation.signs box12112_27_gram376_right 0 0 3 6 (-50130100256815) true = box12112_27_gram416_right := by decide +kernel

private def box12112_27_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram416_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_27_gram417_run0 : Option (Grid 12) := box12112_27_gram417_run0Rows.map Grid.ofRows
private theorem box12112_27_gram417_run0_eq : (box12112_27_gram416_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_27_gram417_run0 := by decide +kernel

private theorem box12112_27_gram417_run : box12112_27_gram416_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_27_gram417_run0 :=
  box12112_27_gram417_run0_eq

private def box12112_27_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram417_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram417_left : Option (Grid 12) := box12112_27_gram417_leftRows.map Grid.ofRows
private theorem box12112_27_gram417_left_eq : splitChild? row12112Orientation.signs box12112_27_gram417_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram417_left := by decide +kernel

private def box12112_27_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram417_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram417_right : Option (Grid 12) := box12112_27_gram417_rightRows.map Grid.ofRows
private theorem box12112_27_gram417_right_eq : splitChild? row12112Orientation.signs box12112_27_gram417_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram417_right := by decide +kernel

private def box12112_27_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram417_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_27_gram418_run0 : Option (Grid 12) := box12112_27_gram418_run0Rows.map Grid.ofRows
private theorem box12112_27_gram418_run0_eq : (box12112_27_gram417_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_27_gram418_run0 := by decide +kernel

private theorem box12112_27_gram418_run : box12112_27_gram417_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_27_gram418_run0 :=
  box12112_27_gram418_run0_eq

private def box12112_27_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram418_run0 0 0 2 3 (75764852448665) false).map Grid.toRows)
private def box12112_27_gram418_left : Option (Grid 12) := box12112_27_gram418_leftRows.map Grid.ofRows
private theorem box12112_27_gram418_left_eq : splitChild? row12112Orientation.signs box12112_27_gram418_run0 0 0 2 3 (75764852448665) false = box12112_27_gram418_left := by decide +kernel

private def box12112_27_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram418_run0 0 0 2 3 (75764852448665) true).map Grid.toRows)
private def box12112_27_gram418_right : Option (Grid 12) := box12112_27_gram418_rightRows.map Grid.ofRows
private theorem box12112_27_gram418_right_eq : splitChild? row12112Orientation.signs box12112_27_gram418_run0 0 0 2 3 (75764852448665) true = box12112_27_gram418_right := by decide +kernel

private def box12112_27_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram418_left.bind (run row12112Orientation.signs 9 0x927191839362927171327283813260322130))).map Grid.toRows)
private def box12112_27_gram419_run0 : Option (Grid 12) := box12112_27_gram419_run0Rows.map Grid.ofRows
private theorem box12112_27_gram419_run0_eq : (box12112_27_gram418_left.bind (run row12112Orientation.signs 9 0x927191839362927171327283813260322130)) = box12112_27_gram419_run0 := by decide +kernel

private theorem box12112_27_gram419_run : box12112_27_gram418_left.bind (run row12112Orientation.signs 9 0x927191839362927171327283813260322130) = box12112_27_gram419_run0 :=
  box12112_27_gram419_run0_eq

private def box12112_27_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram419_run0 0 0 3 6 (-61906922351924) false).map Grid.toRows)
private def box12112_27_gram419_left : Option (Grid 12) := box12112_27_gram419_leftRows.map Grid.ofRows
private theorem box12112_27_gram419_left_eq : splitChild? row12112Orientation.signs box12112_27_gram419_run0 0 0 3 6 (-61906922351924) false = box12112_27_gram419_left := by decide +kernel

private def box12112_27_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram419_run0 0 0 3 6 (-61906922351924) true).map Grid.toRows)
private def box12112_27_gram419_right : Option (Grid 12) := box12112_27_gram419_rightRows.map Grid.ofRows
private theorem box12112_27_gram419_right_eq : splitChild? row12112Orientation.signs box12112_27_gram419_run0 0 0 3 6 (-61906922351924) true = box12112_27_gram419_right := by decide +kernel

private def box12112_27_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram419_left.bind (run row12112Orientation.signs 14 0x96838673869293627632927182967296928676839183867393628632))).map Grid.toRows)
private def box12112_27_gram420_run0 : Option (Grid 12) := box12112_27_gram420_run0Rows.map Grid.ofRows
private theorem box12112_27_gram420_run0_eq : (box12112_27_gram419_left.bind (run row12112Orientation.signs 14 0x96838673869293627632927182967296928676839183867393628632)) = box12112_27_gram420_run0 := by decide +kernel

private theorem box12112_27_gram420_run : box12112_27_gram419_left.bind (run row12112Orientation.signs 14 0x96838673869293627632927182967296928676839183867393628632) = box12112_27_gram420_run0 :=
  box12112_27_gram420_run0_eq

def box12112_27_gram420 : Tree 12 := .close 14 0x96838673869293627632927182967296928676839183867393628632
private theorem box12112_27_gram420_checked : box12112_27_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram419_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram420_run (by decide +kernel)

private def box12112_27_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram419_right.bind (run row12112Orientation.signs 10 0x9562927191828132928681638632867365326130))).map Grid.toRows)
private def box12112_27_gram421_run0 : Option (Grid 12) := box12112_27_gram421_run0Rows.map Grid.ofRows
private theorem box12112_27_gram421_run0_eq : (box12112_27_gram419_right.bind (run row12112Orientation.signs 10 0x9562927191828132928681638632867365326130)) = box12112_27_gram421_run0 := by decide +kernel

private theorem box12112_27_gram421_run : box12112_27_gram419_right.bind (run row12112Orientation.signs 10 0x9562927191828132928681638632867365326130) = box12112_27_gram421_run0 :=
  box12112_27_gram421_run0_eq

private def box12112_27_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram421_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram421_left : Option (Grid 12) := box12112_27_gram421_leftRows.map Grid.ofRows
private theorem box12112_27_gram421_left_eq : splitChild? row12112Orientation.signs box12112_27_gram421_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram421_left := by decide +kernel

private def box12112_27_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram421_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram421_right : Option (Grid 12) := box12112_27_gram421_rightRows.map Grid.ofRows
private theorem box12112_27_gram421_right_eq : splitChild? row12112Orientation.signs box12112_27_gram421_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram421_right := by decide +kernel

private def box12112_27_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram421_left.bind (run row12112Orientation.signs 10 0x9582956292716598829672969286768391828632))).map Grid.toRows)
private def box12112_27_gram422_run0 : Option (Grid 12) := box12112_27_gram422_run0Rows.map Grid.ofRows
private theorem box12112_27_gram422_run0_eq : (box12112_27_gram421_left.bind (run row12112Orientation.signs 10 0x9582956292716598829672969286768391828632)) = box12112_27_gram422_run0 := by decide +kernel

private theorem box12112_27_gram422_run : box12112_27_gram421_left.bind (run row12112Orientation.signs 10 0x9582956292716598829672969286768391828632) = box12112_27_gram422_run0 :=
  box12112_27_gram422_run0_eq

def box12112_27_gram422 : Tree 12 := .close 10 0x9582956292716598829672969286768391828632
private theorem box12112_27_gram422_checked : box12112_27_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram422_run (by decide +kernel)

private def box12112_27_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram421_right.bind (run row12112Orientation.signs 6 0x829692859563658253828632))).map Grid.toRows)
private def box12112_27_gram423_run0 : Option (Grid 12) := box12112_27_gram423_run0Rows.map Grid.ofRows
private theorem box12112_27_gram423_run0_eq : (box12112_27_gram421_right.bind (run row12112Orientation.signs 6 0x829692859563658253828632)) = box12112_27_gram423_run0 := by decide +kernel

private theorem box12112_27_gram423_run : box12112_27_gram421_right.bind (run row12112Orientation.signs 6 0x829692859563658253828632) = box12112_27_gram423_run0 :=
  box12112_27_gram423_run0_eq

def box12112_27_gram423 : Tree 12 := .close 6 0x829692859563658253828632
private theorem box12112_27_gram423_checked : box12112_27_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram423_run (by decide +kernel)

def box12112_27_gram421 : Tree 12 := .split 10 0x9562927191828132928681638632867365326130 2 8 (-107299416468304) box12112_27_gram422 box12112_27_gram423
private theorem box12112_27_gram421_checked : box12112_27_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram419_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram421_run box12112_27_gram421_left_eq box12112_27_gram421_right_eq box12112_27_gram422_checked box12112_27_gram423_checked

def box12112_27_gram419 : Tree 12 := .split 9 0x927191839362927171327283813260322130 3 6 (-61906922351924) box12112_27_gram420 box12112_27_gram421
private theorem box12112_27_gram419_checked : box12112_27_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram418_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram419_run box12112_27_gram419_left_eq box12112_27_gram419_right_eq box12112_27_gram420_checked box12112_27_gram421_checked

private def box12112_27_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram418_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_27_gram424_run0 : Option (Grid 12) := box12112_27_gram424_run0Rows.map Grid.ofRows
private theorem box12112_27_gram424_run0_eq : (box12112_27_gram418_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_27_gram424_run0 := by decide +kernel

private theorem box12112_27_gram424_run : box12112_27_gram418_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_27_gram424_run0 :=
  box12112_27_gram424_run0_eq

def box12112_27_gram424 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_27_gram424_checked : box12112_27_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram418_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram424_run (by decide +kernel)

def box12112_27_gram418 : Tree 12 := .split 1 0x7283 2 3 (75764852448665) box12112_27_gram419 box12112_27_gram424
private theorem box12112_27_gram418_checked : box12112_27_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram418_run box12112_27_gram418_left_eq box12112_27_gram418_right_eq box12112_27_gram419_checked box12112_27_gram424_checked

private def box12112_27_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram417_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram425_run0 : Option (Grid 12) := box12112_27_gram425_run0Rows.map Grid.ofRows
private theorem box12112_27_gram425_run0_eq : (box12112_27_gram417_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram425_run0 := by decide +kernel

private theorem box12112_27_gram425_run : box12112_27_gram417_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram425_run0 :=
  box12112_27_gram425_run0_eq

private def box12112_27_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram425_run0 0 0 2 3 (75764852448665) false).map Grid.toRows)
private def box12112_27_gram425_left : Option (Grid 12) := box12112_27_gram425_leftRows.map Grid.ofRows
private theorem box12112_27_gram425_left_eq : splitChild? row12112Orientation.signs box12112_27_gram425_run0 0 0 2 3 (75764852448665) false = box12112_27_gram425_left := by decide +kernel

private def box12112_27_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram425_run0 0 0 2 3 (75764852448665) true).map Grid.toRows)
private def box12112_27_gram425_right : Option (Grid 12) := box12112_27_gram425_rightRows.map Grid.ofRows
private theorem box12112_27_gram425_right_eq : splitChild? row12112Orientation.signs box12112_27_gram425_run0 0 0 2 3 (75764852448665) true = box12112_27_gram425_right := by decide +kernel

private def box12112_27_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram425_left.bind (run row12112Orientation.signs 11 0x86526532927142107283518353828132513260322130))).map Grid.toRows)
private def box12112_27_gram426_run0 : Option (Grid 12) := box12112_27_gram426_run0Rows.map Grid.ofRows
private theorem box12112_27_gram426_run0_eq : (box12112_27_gram425_left.bind (run row12112Orientation.signs 11 0x86526532927142107283518353828132513260322130)) = box12112_27_gram426_run0 := by decide +kernel

private theorem box12112_27_gram426_run : box12112_27_gram425_left.bind (run row12112Orientation.signs 11 0x86526532927142107283518353828132513260322130) = box12112_27_gram426_run0 :=
  box12112_27_gram426_run0_eq

private def box12112_27_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram426_run0 0 0 3 6 (-61906922351924) false).map Grid.toRows)
private def box12112_27_gram426_left : Option (Grid 12) := box12112_27_gram426_leftRows.map Grid.ofRows
private theorem box12112_27_gram426_left_eq : splitChild? row12112Orientation.signs box12112_27_gram426_run0 0 0 3 6 (-61906922351924) false = box12112_27_gram426_left := by decide +kernel

private def box12112_27_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram426_run0 0 0 3 6 (-61906922351924) true).map Grid.toRows)
private def box12112_27_gram426_right : Option (Grid 12) := box12112_27_gram426_rightRows.map Grid.ofRows
private theorem box12112_27_gram426_right_eq : splitChild? row12112Orientation.signs box12112_27_gram426_run0 0 0 3 6 (-61906922351924) true = box12112_27_gram426_right := by decide +kernel

private def box12112_27_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram426_left.bind (run row12112Orientation.signs 4 0x9283936292868632))).map Grid.toRows)
private def box12112_27_gram427_run0 : Option (Grid 12) := box12112_27_gram427_run0Rows.map Grid.ofRows
private theorem box12112_27_gram427_run0_eq : (box12112_27_gram426_left.bind (run row12112Orientation.signs 4 0x9283936292868632)) = box12112_27_gram427_run0 := by decide +kernel

private theorem box12112_27_gram427_run : box12112_27_gram426_left.bind (run row12112Orientation.signs 4 0x9283936292868632) = box12112_27_gram427_run0 :=
  box12112_27_gram427_run0_eq

private def box12112_27_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram427_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram427_left : Option (Grid 12) := box12112_27_gram427_leftRows.map Grid.ofRows
private theorem box12112_27_gram427_left_eq : splitChild? row12112Orientation.signs box12112_27_gram427_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram427_left := by decide +kernel

private def box12112_27_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram427_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram427_right : Option (Grid 12) := box12112_27_gram427_rightRows.map Grid.ofRows
private theorem box12112_27_gram427_right_eq : splitChild? row12112Orientation.signs box12112_27_gram427_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram427_right := by decide +kernel

private def box12112_27_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram427_left.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632))).map Grid.toRows)
private def box12112_27_gram428_run0 : Option (Grid 12) := box12112_27_gram428_run0Rows.map Grid.ofRows
private theorem box12112_27_gram428_run0_eq : (box12112_27_gram427_left.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632)) = box12112_27_gram428_run0 := by decide +kernel

private theorem box12112_27_gram428_run : box12112_27_gram427_left.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632) = box12112_27_gram428_run0 :=
  box12112_27_gram428_run0_eq

def box12112_27_gram428 : Tree 12 := .close 10 0x9286927692857683728395639582658253828632
private theorem box12112_27_gram428_checked : box12112_27_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram427_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram428_run (by decide +kernel)

private def box12112_27_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram427_right.bind (run row12112Orientation.signs 10 0x9184849393829182438184219286428586328132))).map Grid.toRows)
private def box12112_27_gram429_run0 : Option (Grid 12) := box12112_27_gram429_run0Rows.map Grid.ofRows
private theorem box12112_27_gram429_run0_eq : (box12112_27_gram427_right.bind (run row12112Orientation.signs 10 0x9184849393829182438184219286428586328132)) = box12112_27_gram429_run0 := by decide +kernel

private theorem box12112_27_gram429_run : box12112_27_gram427_right.bind (run row12112Orientation.signs 10 0x9184849393829182438184219286428586328132) = box12112_27_gram429_run0 :=
  box12112_27_gram429_run0_eq

def box12112_27_gram429 : Tree 12 := .close 10 0x9184849393829182438184219286428586328132
private theorem box12112_27_gram429_checked : box12112_27_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram427_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram429_run (by decide +kernel)

def box12112_27_gram427 : Tree 12 := .split 4 0x9283936292868632 2 8 (-84708178831133) box12112_27_gram428 box12112_27_gram429
private theorem box12112_27_gram427_checked : box12112_27_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram426_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram427_run box12112_27_gram427_left_eq box12112_27_gram427_right_eq box12112_27_gram428_checked box12112_27_gram429_checked

private def box12112_27_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram426_right.bind (run row12112Orientation.signs 8 0x92839362928692839362863261326130))).map Grid.toRows)
private def box12112_27_gram430_run0 : Option (Grid 12) := box12112_27_gram430_run0Rows.map Grid.ofRows
private theorem box12112_27_gram430_run0_eq : (box12112_27_gram426_right.bind (run row12112Orientation.signs 8 0x92839362928692839362863261326130)) = box12112_27_gram430_run0 := by decide +kernel

private theorem box12112_27_gram430_run : box12112_27_gram426_right.bind (run row12112Orientation.signs 8 0x92839362928692839362863261326130) = box12112_27_gram430_run0 :=
  box12112_27_gram430_run0_eq

private def box12112_27_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram430_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram430_left : Option (Grid 12) := box12112_27_gram430_leftRows.map Grid.ofRows
private theorem box12112_27_gram430_left_eq : splitChild? row12112Orientation.signs box12112_27_gram430_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram430_left := by decide +kernel

private def box12112_27_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram430_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram430_right : Option (Grid 12) := box12112_27_gram430_rightRows.map Grid.ofRows
private theorem box12112_27_gram430_right_eq : splitChild? row12112Orientation.signs box12112_27_gram430_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram430_right := by decide +kernel

private def box12112_27_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram430_left.bind (run row12112Orientation.signs 16 0x6310619464828491425154969563958293829182928665825382518286328132))).map Grid.toRows)
private def box12112_27_gram431_run0 : Option (Grid 12) := box12112_27_gram431_run0Rows.map Grid.ofRows
private theorem box12112_27_gram431_run0_eq : (box12112_27_gram430_left.bind (run row12112Orientation.signs 16 0x6310619464828491425154969563958293829182928665825382518286328132)) = box12112_27_gram431_run0 := by decide +kernel

private theorem box12112_27_gram431_run : box12112_27_gram430_left.bind (run row12112Orientation.signs 16 0x6310619464828491425154969563958293829182928665825382518286328132) = box12112_27_gram431_run0 :=
  box12112_27_gram431_run0_eq

def box12112_27_gram431 : Tree 12 := .close 16 0x6310619464828491425154969563958293829182928665825382518286328132
private theorem box12112_27_gram431_checked : box12112_27_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram430_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram431_run (by decide +kernel)

private def box12112_27_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram430_right.bind (run row12112Orientation.signs 17 0x61949184645354829182438142518421549642859563958265825382518286328132))).map Grid.toRows)
private def box12112_27_gram432_run0 : Option (Grid 12) := box12112_27_gram432_run0Rows.map Grid.ofRows
private theorem box12112_27_gram432_run0_eq : (box12112_27_gram430_right.bind (run row12112Orientation.signs 17 0x61949184645354829182438142518421549642859563958265825382518286328132)) = box12112_27_gram432_run0 := by decide +kernel

private theorem box12112_27_gram432_run : box12112_27_gram430_right.bind (run row12112Orientation.signs 17 0x61949184645354829182438142518421549642859563958265825382518286328132) = box12112_27_gram432_run0 :=
  box12112_27_gram432_run0_eq

def box12112_27_gram432 : Tree 12 := .close 17 0x61949184645354829182438142518421549642859563958265825382518286328132
private theorem box12112_27_gram432_checked : box12112_27_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram430_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram432_run (by decide +kernel)

def box12112_27_gram430 : Tree 12 := .split 8 0x92839362928692839362863261326130 2 8 (-84708178831133) box12112_27_gram431 box12112_27_gram432
private theorem box12112_27_gram430_checked : box12112_27_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram426_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram430_run box12112_27_gram430_left_eq box12112_27_gram430_right_eq box12112_27_gram431_checked box12112_27_gram432_checked

def box12112_27_gram426 : Tree 12 := .split 11 0x86526532927142107283518353828132513260322130 3 6 (-61906922351924) box12112_27_gram427 box12112_27_gram430
private theorem box12112_27_gram426_checked : box12112_27_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram425_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram426_run box12112_27_gram426_left_eq box12112_27_gram426_right_eq box12112_27_gram427_checked box12112_27_gram430_checked

private def box12112_27_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram425_right.bind (run row12112Orientation.signs 18 0x927190219182813250329271817350636532713270329286728353828632803260322130))).map Grid.toRows)
private def box12112_27_gram433_run0 : Option (Grid 12) := box12112_27_gram433_run0Rows.map Grid.ofRows
private theorem box12112_27_gram433_run0_eq : (box12112_27_gram425_right.bind (run row12112Orientation.signs 18 0x927190219182813250329271817350636532713270329286728353828632803260322130)) = box12112_27_gram433_run0 := by decide +kernel

private theorem box12112_27_gram433_run : box12112_27_gram425_right.bind (run row12112Orientation.signs 18 0x927190219182813250329271817350636532713270329286728353828632803260322130) = box12112_27_gram433_run0 :=
  box12112_27_gram433_run0_eq

private def box12112_27_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram433_run0 0 0 3 6 (-61906922351924) false).map Grid.toRows)
private def box12112_27_gram433_left : Option (Grid 12) := box12112_27_gram433_leftRows.map Grid.ofRows
private theorem box12112_27_gram433_left_eq : splitChild? row12112Orientation.signs box12112_27_gram433_run0 0 0 3 6 (-61906922351924) false = box12112_27_gram433_left := by decide +kernel

private def box12112_27_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram433_run0 0 0 3 6 (-61906922351924) true).map Grid.toRows)
private def box12112_27_gram433_right : Option (Grid 12) := box12112_27_gram433_rightRows.map Grid.ofRows
private theorem box12112_27_gram433_right_eq : splitChild? row12112Orientation.signs box12112_27_gram433_run0 0 0 3 6 (-61906922351924) true = box12112_27_gram433_right := by decide +kernel

private def box12112_27_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram433_left.bind (run row12112Orientation.signs 14 0x92859265956395826582538293626598829692868673956286326532))).map Grid.toRows)
private def box12112_27_gram434_run0 : Option (Grid 12) := box12112_27_gram434_run0Rows.map Grid.ofRows
private theorem box12112_27_gram434_run0_eq : (box12112_27_gram433_left.bind (run row12112Orientation.signs 14 0x92859265956395826582538293626598829692868673956286326532)) = box12112_27_gram434_run0 := by decide +kernel

private theorem box12112_27_gram434_run : box12112_27_gram433_left.bind (run row12112Orientation.signs 14 0x92859265956395826582538293626598829692868673956286326532) = box12112_27_gram434_run0 :=
  box12112_27_gram434_run0_eq

def box12112_27_gram434 : Tree 12 := .close 14 0x92859265956395826582538293626598829692868673956286326532
private theorem box12112_27_gram434_checked : box12112_27_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram433_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram434_run (by decide +kernel)

private def box12112_27_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram433_right.bind (run row12112Orientation.signs 32 0x986286528690659882969286908692859563958265829362907186909286908692638063918290829362905286909286927190718690958291829562906292719071928691828632928686736032))).map Grid.toRows)
private def box12112_27_gram435_run0 : Option (Grid 12) := box12112_27_gram435_run0Rows.map Grid.ofRows
private theorem box12112_27_gram435_run0_eq : (box12112_27_gram433_right.bind (run row12112Orientation.signs 32 0x986286528690659882969286908692859563958265829362907186909286908692638063918290829362905286909286927190718690958291829562906292719071928691828632928686736032)) = box12112_27_gram435_run0 := by decide +kernel

private def box12112_27_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram435_run0.bind (run row12112Orientation.signs 7 0x9862865286906598829692869086))).map Grid.toRows)
private def box12112_27_gram435_run32 : Option (Grid 12) := box12112_27_gram435_run32Rows.map Grid.ofRows
private theorem box12112_27_gram435_run32_eq : (box12112_27_gram435_run0.bind (run row12112Orientation.signs 7 0x9862865286906598829692869086)) = box12112_27_gram435_run32 := by decide +kernel

private theorem box12112_27_gram435_run : box12112_27_gram433_right.bind (run row12112Orientation.signs 39 0x986286528690659882969286908692859563958265829362907186909286908692638063918290829362905286909286927190718690958291829562906292719071928691828632928686736032) = box12112_27_gram435_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x986286528690659882969286908692859563958265829362907186909286908692638063918290829362905286909286927190718690958291829562906292719071928691828632928686736032 box12112_27_gram435_run0_eq (box12112_27_gram435_run32_eq)

def box12112_27_gram435 : Tree 12 := .close 39 0x986286528690659882969286908692859563958265829362907186909286908692638063918290829362905286909286927190718690958291829562906292719071928691828632928686736032
private theorem box12112_27_gram435_checked : box12112_27_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram433_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram435_run (by decide +kernel)

def box12112_27_gram433 : Tree 12 := .split 18 0x927190219182813250329271817350636532713270329286728353828632803260322130 3 6 (-61906922351924) box12112_27_gram434 box12112_27_gram435
private theorem box12112_27_gram433_checked : box12112_27_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram425_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram433_run box12112_27_gram433_left_eq box12112_27_gram433_right_eq box12112_27_gram434_checked box12112_27_gram435_checked

def box12112_27_gram425 : Tree 12 := .split 1 0x4285 2 3 (75764852448665) box12112_27_gram426 box12112_27_gram433
private theorem box12112_27_gram425_checked : box12112_27_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram425_run box12112_27_gram425_left_eq box12112_27_gram425_right_eq box12112_27_gram426_checked box12112_27_gram433_checked

def box12112_27_gram417 : Tree 12 := .split 1 0x7263 2 8 (-96003797649718) box12112_27_gram418 box12112_27_gram425
private theorem box12112_27_gram417_checked : box12112_27_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram417_run box12112_27_gram417_left_eq box12112_27_gram417_right_eq box12112_27_gram418_checked box12112_27_gram425_checked

private def box12112_27_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram416_right.bind (run row12112Orientation.signs 4 0x6130867372636032))).map Grid.toRows)
private def box12112_27_gram436_run0 : Option (Grid 12) := box12112_27_gram436_run0Rows.map Grid.ofRows
private theorem box12112_27_gram436_run0_eq : (box12112_27_gram416_right.bind (run row12112Orientation.signs 4 0x6130867372636032)) = box12112_27_gram436_run0 := by decide +kernel

private theorem box12112_27_gram436_run : box12112_27_gram416_right.bind (run row12112Orientation.signs 4 0x6130867372636032) = box12112_27_gram436_run0 :=
  box12112_27_gram436_run0_eq

private def box12112_27_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram436_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram436_left : Option (Grid 12) := box12112_27_gram436_leftRows.map Grid.ofRows
private theorem box12112_27_gram436_left_eq : splitChild? row12112Orientation.signs box12112_27_gram436_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram436_left := by decide +kernel

private def box12112_27_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram436_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram436_right : Option (Grid 12) := box12112_27_gram436_rightRows.map Grid.ofRows
private theorem box12112_27_gram436_right_eq : splitChild? row12112Orientation.signs box12112_27_gram436_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram436_right := by decide +kernel

private def box12112_27_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram436_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_27_gram437_run0 : Option (Grid 12) := box12112_27_gram437_run0Rows.map Grid.ofRows
private theorem box12112_27_gram437_run0_eq : (box12112_27_gram436_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_27_gram437_run0 := by decide +kernel

private theorem box12112_27_gram437_run : box12112_27_gram436_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_27_gram437_run0 :=
  box12112_27_gram437_run0_eq

private def box12112_27_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram437_run0 0 0 2 3 (75764852448665) false).map Grid.toRows)
private def box12112_27_gram437_left : Option (Grid 12) := box12112_27_gram437_leftRows.map Grid.ofRows
private theorem box12112_27_gram437_left_eq : splitChild? row12112Orientation.signs box12112_27_gram437_run0 0 0 2 3 (75764852448665) false = box12112_27_gram437_left := by decide +kernel

private def box12112_27_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram437_run0 0 0 2 3 (75764852448665) true).map Grid.toRows)
private def box12112_27_gram437_right : Option (Grid 12) := box12112_27_gram437_rightRows.map Grid.ofRows
private theorem box12112_27_gram437_right_eq : splitChild? row12112Orientation.signs box12112_27_gram437_run0 0 0 2 3 (75764852448665) true = box12112_27_gram437_right := by decide +kernel

private def box12112_27_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram437_left.bind (run row12112Orientation.signs 9 0x817371325132421072835162653261322130))).map Grid.toRows)
private def box12112_27_gram438_run0 : Option (Grid 12) := box12112_27_gram438_run0Rows.map Grid.ofRows
private theorem box12112_27_gram438_run0_eq : (box12112_27_gram437_left.bind (run row12112Orientation.signs 9 0x817371325132421072835162653261322130)) = box12112_27_gram438_run0 := by decide +kernel

private theorem box12112_27_gram438_run : box12112_27_gram437_left.bind (run row12112Orientation.signs 9 0x817371325132421072835162653261322130) = box12112_27_gram438_run0 :=
  box12112_27_gram438_run0_eq

private def box12112_27_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram438_run0 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram438_left : Option (Grid 12) := box12112_27_gram438_leftRows.map Grid.ofRows
private theorem box12112_27_gram438_left_eq : splitChild? row12112Orientation.signs box12112_27_gram438_run0 0 0 3 6 (-38353278161707) false = box12112_27_gram438_left := by decide +kernel

private def box12112_27_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram438_run0 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram438_right : Option (Grid 12) := box12112_27_gram438_rightRows.map Grid.ofRows
private theorem box12112_27_gram438_right_eq : splitChild? row12112Orientation.signs box12112_27_gram438_run0 0 0 3 6 (-38353278161707) true = box12112_27_gram438_right := by decide +kernel

private def box12112_27_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram438_left.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_27_gram439_run0 : Option (Grid 12) := box12112_27_gram439_run0Rows.map Grid.ofRows
private theorem box12112_27_gram439_run0_eq : (box12112_27_gram438_left.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_27_gram439_run0 := by decide +kernel

private theorem box12112_27_gram439_run : box12112_27_gram438_left.bind (run row12112Orientation.signs 2 0x86736532) = box12112_27_gram439_run0 :=
  box12112_27_gram439_run0_eq

private def box12112_27_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram439_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram439_left : Option (Grid 12) := box12112_27_gram439_leftRows.map Grid.ofRows
private theorem box12112_27_gram439_left_eq : splitChild? row12112Orientation.signs box12112_27_gram439_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram439_left := by decide +kernel

private def box12112_27_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram439_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram439_right : Option (Grid 12) := box12112_27_gram439_rightRows.map Grid.ofRows
private theorem box12112_27_gram439_right_eq : splitChild? row12112Orientation.signs box12112_27_gram439_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram439_right := by decide +kernel

private def box12112_27_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram439_left.bind (run row12112Orientation.signs 16 0x8296928595636592958295629362927192868692917292719286728353828632))).map Grid.toRows)
private def box12112_27_gram440_run0 : Option (Grid 12) := box12112_27_gram440_run0Rows.map Grid.ofRows
private theorem box12112_27_gram440_run0_eq : (box12112_27_gram439_left.bind (run row12112Orientation.signs 16 0x8296928595636592958295629362927192868692917292719286728353828632)) = box12112_27_gram440_run0 := by decide +kernel

private theorem box12112_27_gram440_run : box12112_27_gram439_left.bind (run row12112Orientation.signs 16 0x8296928595636592958295629362927192868692917292719286728353828632) = box12112_27_gram440_run0 :=
  box12112_27_gram440_run0_eq

def box12112_27_gram440 : Tree 12 := .close 16 0x8296928595636592958295629362927192868692917292719286728353828632
private theorem box12112_27_gram440_checked : box12112_27_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram440_run (by decide +kernel)

private def box12112_27_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram439_right.bind (run row12112Orientation.signs 12 0x619464834321849143919182936292719286428586328132))).map Grid.toRows)
private def box12112_27_gram441_run0 : Option (Grid 12) := box12112_27_gram441_run0Rows.map Grid.ofRows
private theorem box12112_27_gram441_run0_eq : (box12112_27_gram439_right.bind (run row12112Orientation.signs 12 0x619464834321849143919182936292719286428586328132)) = box12112_27_gram441_run0 := by decide +kernel

private theorem box12112_27_gram441_run : box12112_27_gram439_right.bind (run row12112Orientation.signs 12 0x619464834321849143919182936292719286428586328132) = box12112_27_gram441_run0 :=
  box12112_27_gram441_run0_eq

def box12112_27_gram441 : Tree 12 := .close 12 0x619464834321849143919182936292719286428586328132
private theorem box12112_27_gram441_checked : box12112_27_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram441_run (by decide +kernel)

def box12112_27_gram439 : Tree 12 := .split 2 0x86736532 2 8 (-107299416468304) box12112_27_gram440 box12112_27_gram441
private theorem box12112_27_gram439_checked : box12112_27_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram438_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram439_run box12112_27_gram439_left_eq box12112_27_gram439_right_eq box12112_27_gram440_checked box12112_27_gram441_checked

private def box12112_27_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram438_right.bind (run row12112Orientation.signs 6 0x867350627632653261326032))).map Grid.toRows)
private def box12112_27_gram442_run0 : Option (Grid 12) := box12112_27_gram442_run0Rows.map Grid.ofRows
private theorem box12112_27_gram442_run0_eq : (box12112_27_gram438_right.bind (run row12112Orientation.signs 6 0x867350627632653261326032)) = box12112_27_gram442_run0 := by decide +kernel

private theorem box12112_27_gram442_run : box12112_27_gram438_right.bind (run row12112Orientation.signs 6 0x867350627632653261326032) = box12112_27_gram442_run0 :=
  box12112_27_gram442_run0_eq

private def box12112_27_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram442_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram442_left : Option (Grid 12) := box12112_27_gram442_leftRows.map Grid.ofRows
private theorem box12112_27_gram442_left_eq : splitChild? row12112Orientation.signs box12112_27_gram442_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram442_left := by decide +kernel

private def box12112_27_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram442_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram442_right : Option (Grid 12) := box12112_27_gram442_rightRows.map Grid.ofRows
private theorem box12112_27_gram442_right_eq : splitChild? row12112Orientation.signs box12112_27_gram442_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram442_right := by decide +kernel

private def box12112_27_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram442_left.bind (run row12112Orientation.signs 32 0x8641869084906490648081969086806384914081403161989172849143918690928690869182936290528690928680638692905292719071903195829182813271327032503292719286728381638632))).map Grid.toRows)
private def box12112_27_gram443_run0 : Option (Grid 12) := box12112_27_gram443_run0Rows.map Grid.ofRows
private theorem box12112_27_gram443_run0_eq : (box12112_27_gram442_left.bind (run row12112Orientation.signs 32 0x8641869084906490648081969086806384914081403161989172849143918690928690869182936290528690928680638692905292719071903195829182813271327032503292719286728381638632)) = box12112_27_gram443_run0 := by decide +kernel

private def box12112_27_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram443_run0.bind (run row12112Orientation.signs 8 0x86418690849064906480819690868063))).map Grid.toRows)
private def box12112_27_gram443_run32 : Option (Grid 12) := box12112_27_gram443_run32Rows.map Grid.ofRows
private theorem box12112_27_gram443_run32_eq : (box12112_27_gram443_run0.bind (run row12112Orientation.signs 8 0x86418690849064906480819690868063)) = box12112_27_gram443_run32 := by decide +kernel

private theorem box12112_27_gram443_run : box12112_27_gram442_left.bind (run row12112Orientation.signs 40 0x8641869084906490648081969086806384914081403161989172849143918690928690869182936290528690928680638692905292719071903195829182813271327032503292719286728381638632) = box12112_27_gram443_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x8641869084906490648081969086806384914081403161989172849143918690928690869182936290528690928680638692905292719071903195829182813271327032503292719286728381638632 box12112_27_gram443_run0_eq (box12112_27_gram443_run32_eq)

def box12112_27_gram443 : Tree 12 := .close 40 0x8641869084906490648081969086806384914081403161989172849143918690928690869182936290528690928680638692905292719071903195829182813271327032503292719286728381638632
private theorem box12112_27_gram443_checked : box12112_27_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram442_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram443_run (by decide +kernel)

private def box12112_27_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram442_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372a251a194b26391829286b376b16576837283518286328132))).map Grid.toRows)
private def box12112_27_gram444_run0 : Option (Grid 12) := box12112_27_gram444_run0Rows.map Grid.ofRows
private theorem box12112_27_gram444_run0_eq : (box12112_27_gram442_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372a251a194b26391829286b376b16576837283518286328132)) = box12112_27_gram444_run0 := by decide +kernel

private theorem box12112_27_gram444_run : box12112_27_gram442_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372a251a194b26391829286b376b16576837283518286328132) = box12112_27_gram444_run0 :=
  box12112_27_gram444_run0_eq

private def box12112_27_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram444_run0 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram444_left : Option (Grid 12) := box12112_27_gram444_leftRows.map Grid.ofRows
private theorem box12112_27_gram444_left_eq : splitChild? row12112Orientation.signs box12112_27_gram444_run0 0 0 2 3 (67842391163588) false = box12112_27_gram444_left := by decide +kernel

private def box12112_27_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram444_run0 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram444_right : Option (Grid 12) := box12112_27_gram444_rightRows.map Grid.ofRows
private theorem box12112_27_gram444_right_eq : splitChild? row12112Orientation.signs box12112_27_gram444_run0 0 0 2 3 (67842391163588) true = box12112_27_gram444_right := by decide +kernel

private def box12112_27_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram444_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472837183b563b263a9826582538291825182b3728632653281325132a8212130))).map Grid.toRows)
private def box12112_27_gram445_run0 : Option (Grid 12) := box12112_27_gram445_run0Rows.map Grid.ofRows
private theorem box12112_27_gram445_run0_eq : (box12112_27_gram444_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472837183b563b263a9826582538291825182b3728632653281325132a8212130)) = box12112_27_gram445_run0 := by decide +kernel

private theorem box12112_27_gram445_run : box12112_27_gram444_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472837183b563b263a9826582538291825182b3728632653281325132a8212130) = box12112_27_gram445_run0 :=
  box12112_27_gram445_run0_eq

def box12112_27_gram445 : Tree 12 := .close 19 0x21b7b1a5a19472837183b563b263a9826582538291825182b3728632653281325132a8212130
private theorem box12112_27_gram445_checked : box12112_27_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram444_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram445_run (by decide +kernel)

private def box12112_27_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram444_right.bind (run row12112Orientation.signs 31 0xb1a5a194b5a3b563a9539182b372b17295629362653271329271a321a3b79286a1947283b263a982538291825182b372a352863281325132a251a8212130))).map Grid.toRows)
private def box12112_27_gram446_run0 : Option (Grid 12) := box12112_27_gram446_run0Rows.map Grid.ofRows
private theorem box12112_27_gram446_run0_eq : (box12112_27_gram444_right.bind (run row12112Orientation.signs 31 0xb1a5a194b5a3b563a9539182b372b17295629362653271329271a321a3b79286a1947283b263a982538291825182b372a352863281325132a251a8212130)) = box12112_27_gram446_run0 := by decide +kernel

private theorem box12112_27_gram446_run : box12112_27_gram444_right.bind (run row12112Orientation.signs 31 0xb1a5a194b5a3b563a9539182b372b17295629362653271329271a321a3b79286a1947283b263a982538291825182b372a352863281325132a251a8212130) = box12112_27_gram446_run0 :=
  box12112_27_gram446_run0_eq

def box12112_27_gram446 : Tree 12 := .close 31 0xb1a5a194b5a3b563a9539182b372b17295629362653271329271a321a3b79286a1947283b263a982538291825182b372a352863281325132a251a8212130
private theorem box12112_27_gram446_checked : box12112_27_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram444_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram446_run (by decide +kernel)

def box12112_27_gram444 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372a251a194b26391829286b376b16576837283518286328132 2 3 (67842391163588) box12112_27_gram445 box12112_27_gram446
private theorem box12112_27_gram444_checked : box12112_27_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram442_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram444_run box12112_27_gram444_left_eq box12112_27_gram444_right_eq box12112_27_gram445_checked box12112_27_gram446_checked

def box12112_27_gram442 : Tree 12 := .split 6 0x867350627632653261326032 2 8 (-107299416468304) box12112_27_gram443 box12112_27_gram444
private theorem box12112_27_gram442_checked : box12112_27_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram442_run box12112_27_gram442_left_eq box12112_27_gram442_right_eq box12112_27_gram443_checked box12112_27_gram444_checked

def box12112_27_gram438 : Tree 12 := .split 9 0x817371325132421072835162653261322130 3 6 (-38353278161707) box12112_27_gram439 box12112_27_gram442
private theorem box12112_27_gram438_checked : box12112_27_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram437_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram438_run box12112_27_gram438_left_eq box12112_27_gram438_right_eq box12112_27_gram439_checked box12112_27_gram442_checked

private def box12112_27_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram437_right.bind (run row12112Orientation.signs 23 0x82968632927182967283863282968632829692719183936271329271928672839183726393628632813292712130))).map Grid.toRows)
private def box12112_27_gram447_run0 : Option (Grid 12) := box12112_27_gram447_run0Rows.map Grid.ofRows
private theorem box12112_27_gram447_run0_eq : (box12112_27_gram437_right.bind (run row12112Orientation.signs 23 0x82968632927182967283863282968632829692719183936271329271928672839183726393628632813292712130)) = box12112_27_gram447_run0 := by decide +kernel

private theorem box12112_27_gram447_run : box12112_27_gram437_right.bind (run row12112Orientation.signs 23 0x82968632927182967283863282968632829692719183936271329271928672839183726393628632813292712130) = box12112_27_gram447_run0 :=
  box12112_27_gram447_run0_eq

def box12112_27_gram447 : Tree 12 := .close 23 0x82968632927182967283863282968632829692719183936271329271928672839183726393628632813292712130
private theorem box12112_27_gram447_checked : box12112_27_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram437_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram447_run (by decide +kernel)

def box12112_27_gram437 : Tree 12 := .split 1 0x7283 2 3 (75764852448665) box12112_27_gram438 box12112_27_gram447
private theorem box12112_27_gram437_checked : box12112_27_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram436_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram437_run box12112_27_gram437_left_eq box12112_27_gram437_right_eq box12112_27_gram438_checked box12112_27_gram447_checked

private def box12112_27_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram436_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram448_run0 : Option (Grid 12) := box12112_27_gram448_run0Rows.map Grid.ofRows
private theorem box12112_27_gram448_run0_eq : (box12112_27_gram436_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram448_run0 := by decide +kernel

private theorem box12112_27_gram448_run : box12112_27_gram436_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram448_run0 :=
  box12112_27_gram448_run0_eq

private def box12112_27_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram448_run0 0 0 2 3 (75764852448665) false).map Grid.toRows)
private def box12112_27_gram448_left : Option (Grid 12) := box12112_27_gram448_leftRows.map Grid.ofRows
private theorem box12112_27_gram448_left_eq : splitChild? row12112Orientation.signs box12112_27_gram448_run0 0 0 2 3 (75764852448665) false = box12112_27_gram448_left := by decide +kernel

private def box12112_27_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram448_run0 0 0 2 3 (75764852448665) true).map Grid.toRows)
private def box12112_27_gram448_right : Option (Grid 12) := box12112_27_gram448_rightRows.map Grid.ofRows
private theorem box12112_27_gram448_right_eq : splitChild? row12112Orientation.signs box12112_27_gram448_run0 0 0 2 3 (75764852448665) true = box12112_27_gram448_right := by decide +kernel

private def box12112_27_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram448_left.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_27_gram449_run0 : Option (Grid 12) := box12112_27_gram449_run0Rows.map Grid.ofRows
private theorem box12112_27_gram449_run0_eq : (box12112_27_gram448_left.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_27_gram449_run0 := by decide +kernel

private theorem box12112_27_gram449_run : box12112_27_gram448_left.bind (run row12112Orientation.signs 2 0x42102130) = box12112_27_gram449_run0 :=
  box12112_27_gram449_run0_eq

private def box12112_27_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram449_run0 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram449_left : Option (Grid 12) := box12112_27_gram449_leftRows.map Grid.ofRows
private theorem box12112_27_gram449_left_eq : splitChild? row12112Orientation.signs box12112_27_gram449_run0 0 0 3 6 (-38353278161707) false = box12112_27_gram449_left := by decide +kernel

private def box12112_27_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram449_run0 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram449_right : Option (Grid 12) := box12112_27_gram449_rightRows.map Grid.ofRows
private theorem box12112_27_gram449_right_eq : splitChild? row12112Orientation.signs box12112_27_gram449_run0 0 0 3 6 (-38353278161707) true = box12112_27_gram449_right := by decide +kernel

private theorem box12112_27_gram450_run : box12112_27_gram449_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram449_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram449_left

private def box12112_27_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram449_left 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram450_left : Option (Grid 12) := box12112_27_gram450_leftRows.map Grid.ofRows
private theorem box12112_27_gram450_left_eq : splitChild? row12112Orientation.signs box12112_27_gram449_left 0 0 2 8 (-84708178831133) false = box12112_27_gram450_left := by decide +kernel

private def box12112_27_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram449_left 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram450_right : Option (Grid 12) := box12112_27_gram450_rightRows.map Grid.ofRows
private theorem box12112_27_gram450_right_eq : splitChild? row12112Orientation.signs box12112_27_gram449_left 0 0 2 8 (-84708178831133) true = box12112_27_gram450_right := by decide +kernel

private def box12112_27_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram450_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132))).map Grid.toRows)
private def box12112_27_gram451_run0 : Option (Grid 12) := box12112_27_gram451_run0Rows.map Grid.ofRows
private theorem box12112_27_gram451_run0_eq : (box12112_27_gram450_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132)) = box12112_27_gram451_run0 := by decide +kernel

private theorem box12112_27_gram451_run : box12112_27_gram450_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132) = box12112_27_gram451_run0 :=
  box12112_27_gram451_run0_eq

def box12112_27_gram451 : Tree 12 := .close 12 0x864242818431432143104210408184919182928686328132
private theorem box12112_27_gram451_checked : box12112_27_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram450_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram451_run (by decide +kernel)

private def box12112_27_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram450_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_27_gram452_run0 : Option (Grid 12) := box12112_27_gram452_run0Rows.map Grid.ofRows
private theorem box12112_27_gram452_run0_eq : (box12112_27_gram450_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_27_gram452_run0 := by decide +kernel

private theorem box12112_27_gram452_run : box12112_27_gram450_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_27_gram452_run0 :=
  box12112_27_gram452_run0_eq

def box12112_27_gram452 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_27_gram452_checked : box12112_27_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram450_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram452_run (by decide +kernel)

def box12112_27_gram450 : Tree 12 := .split 0 0x0 2 8 (-84708178831133) box12112_27_gram451 box12112_27_gram452
private theorem box12112_27_gram450_checked : box12112_27_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram449_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram450_run box12112_27_gram450_left_eq box12112_27_gram450_right_eq box12112_27_gram451_checked box12112_27_gram452_checked

private theorem box12112_27_gram453_run : box12112_27_gram449_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram449_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram449_right

private def box12112_27_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram449_right 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram453_left : Option (Grid 12) := box12112_27_gram453_leftRows.map Grid.ofRows
private theorem box12112_27_gram453_left_eq : splitChild? row12112Orientation.signs box12112_27_gram449_right 0 0 2 8 (-84708178831133) false = box12112_27_gram453_left := by decide +kernel

private def box12112_27_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram449_right 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram453_right : Option (Grid 12) := box12112_27_gram453_rightRows.map Grid.ofRows
private theorem box12112_27_gram453_right_eq : splitChild? row12112Orientation.signs box12112_27_gram449_right 0 0 2 8 (-84708178831133) true = box12112_27_gram453_right := by decide +kernel

private theorem box12112_27_gram454_run : box12112_27_gram453_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram453_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram453_left

private def box12112_27_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram453_left 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram454_left : Option (Grid 12) := box12112_27_gram454_leftRows.map Grid.ofRows
private theorem box12112_27_gram454_left_eq : splitChild? row12112Orientation.signs box12112_27_gram453_left 0 0 2 3 (67842391163588) false = box12112_27_gram454_left := by decide +kernel

private def box12112_27_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram453_left 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram454_right : Option (Grid 12) := box12112_27_gram454_rightRows.map Grid.ofRows
private theorem box12112_27_gram454_right_eq : splitChild? row12112Orientation.signs box12112_27_gram453_left 0 0 2 3 (67842391163588) true = box12112_27_gram454_right := by decide +kernel

private def box12112_27_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram454_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130))).map Grid.toRows)
private def box12112_27_gram455_run0 : Option (Grid 12) := box12112_27_gram455_run0Rows.map Grid.ofRows
private theorem box12112_27_gram455_run0_eq : (box12112_27_gram454_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130)) = box12112_27_gram455_run0 := by decide +kernel

private theorem box12112_27_gram455_run : box12112_27_gram454_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130) = box12112_27_gram455_run0 :=
  box12112_27_gram455_run0_eq

def box12112_27_gram455 : Tree 12 := .close 12 0x619491846483845343818461538291828632813261322130
private theorem box12112_27_gram455_checked : box12112_27_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram454_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram455_run (by decide +kernel)

private def box12112_27_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram454_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_27_gram456_run0 : Option (Grid 12) := box12112_27_gram456_run0Rows.map Grid.ofRows
private theorem box12112_27_gram456_run0_eq : (box12112_27_gram454_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_27_gram456_run0 := by decide +kernel

private theorem box12112_27_gram456_run : box12112_27_gram454_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_27_gram456_run0 :=
  box12112_27_gram456_run0_eq

def box12112_27_gram456 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_27_gram456_checked : box12112_27_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram456_run (by decide +kernel)

def box12112_27_gram454 : Tree 12 := .split 0 0x0 2 3 (67842391163588) box12112_27_gram455 box12112_27_gram456
private theorem box12112_27_gram454_checked : box12112_27_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram453_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram454_run box12112_27_gram454_left_eq box12112_27_gram454_right_eq box12112_27_gram455_checked box12112_27_gram456_checked

private def box12112_27_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram453_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_27_gram457_run0 : Option (Grid 12) := box12112_27_gram457_run0Rows.map Grid.ofRows
private theorem box12112_27_gram457_run0_eq : (box12112_27_gram453_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_27_gram457_run0 := by decide +kernel

private theorem box12112_27_gram457_run : box12112_27_gram453_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_27_gram457_run0 :=
  box12112_27_gram457_run0_eq

def box12112_27_gram457 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_27_gram457_checked : box12112_27_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram453_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram457_run (by decide +kernel)

def box12112_27_gram453 : Tree 12 := .split 0 0x0 2 8 (-84708178831133) box12112_27_gram454 box12112_27_gram457
private theorem box12112_27_gram453_checked : box12112_27_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram449_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram453_run box12112_27_gram453_left_eq box12112_27_gram453_right_eq box12112_27_gram454_checked box12112_27_gram457_checked

def box12112_27_gram449 : Tree 12 := .split 2 0x42102130 3 6 (-38353278161707) box12112_27_gram450 box12112_27_gram453
private theorem box12112_27_gram449_checked : box12112_27_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram448_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram449_run box12112_27_gram449_left_eq box12112_27_gram449_right_eq box12112_27_gram450_checked box12112_27_gram453_checked

private def box12112_27_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram448_right.bind (run row12112Orientation.signs 10 0x8152513270325120421072835063538265322130))).map Grid.toRows)
private def box12112_27_gram458_run0 : Option (Grid 12) := box12112_27_gram458_run0Rows.map Grid.ofRows
private theorem box12112_27_gram458_run0_eq : (box12112_27_gram448_right.bind (run row12112Orientation.signs 10 0x8152513270325120421072835063538265322130)) = box12112_27_gram458_run0 := by decide +kernel

private theorem box12112_27_gram458_run : box12112_27_gram448_right.bind (run row12112Orientation.signs 10 0x8152513270325120421072835063538265322130) = box12112_27_gram458_run0 :=
  box12112_27_gram458_run0_eq

private def box12112_27_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram458_run0 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram458_left : Option (Grid 12) := box12112_27_gram458_leftRows.map Grid.ofRows
private theorem box12112_27_gram458_left_eq : splitChild? row12112Orientation.signs box12112_27_gram458_run0 0 0 3 6 (-38353278161707) false = box12112_27_gram458_left := by decide +kernel

private def box12112_27_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram458_run0 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram458_right : Option (Grid 12) := box12112_27_gram458_rightRows.map Grid.ofRows
private theorem box12112_27_gram458_right_eq : splitChild? row12112Orientation.signs box12112_27_gram458_run0 0 0 3 6 (-38353278161707) true = box12112_27_gram458_right := by decide +kernel

private def box12112_27_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram458_left.bind (run row12112Orientation.signs 3 0x928686326132))).map Grid.toRows)
private def box12112_27_gram459_run0 : Option (Grid 12) := box12112_27_gram459_run0Rows.map Grid.ofRows
private theorem box12112_27_gram459_run0_eq : (box12112_27_gram458_left.bind (run row12112Orientation.signs 3 0x928686326132)) = box12112_27_gram459_run0 := by decide +kernel

private theorem box12112_27_gram459_run : box12112_27_gram458_left.bind (run row12112Orientation.signs 3 0x928686326132) = box12112_27_gram459_run0 :=
  box12112_27_gram459_run0_eq

private def box12112_27_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram459_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram459_left : Option (Grid 12) := box12112_27_gram459_leftRows.map Grid.ofRows
private theorem box12112_27_gram459_left_eq : splitChild? row12112Orientation.signs box12112_27_gram459_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram459_left := by decide +kernel

private def box12112_27_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram459_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram459_right : Option (Grid 12) := box12112_27_gram459_rightRows.map Grid.ofRows
private theorem box12112_27_gram459_right_eq : splitChild? row12112Orientation.signs box12112_27_gram459_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram459_right := by decide +kernel

private def box12112_27_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram459_left.bind (run row12112Orientation.signs 12 0x632161988196869291829271619892867283918286328132))).map Grid.toRows)
private def box12112_27_gram460_run0 : Option (Grid 12) := box12112_27_gram460_run0Rows.map Grid.ofRows
private theorem box12112_27_gram460_run0_eq : (box12112_27_gram459_left.bind (run row12112Orientation.signs 12 0x632161988196869291829271619892867283918286328132)) = box12112_27_gram460_run0 := by decide +kernel

private theorem box12112_27_gram460_run : box12112_27_gram459_left.bind (run row12112Orientation.signs 12 0x632161988196869291829271619892867283918286328132) = box12112_27_gram460_run0 :=
  box12112_27_gram460_run0_eq

def box12112_27_gram460 : Tree 12 := .close 12 0x632161988196869291829271619892867283918286328132
private theorem box12112_27_gram460_checked : box12112_27_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram459_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram460_run (by decide +kernel)

private def box12112_27_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram459_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_27_gram461_run0 : Option (Grid 12) := box12112_27_gram461_run0Rows.map Grid.ofRows
private theorem box12112_27_gram461_run0_eq : (box12112_27_gram459_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_27_gram461_run0 := by decide +kernel

private theorem box12112_27_gram461_run : box12112_27_gram459_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_27_gram461_run0 :=
  box12112_27_gram461_run0_eq

def box12112_27_gram461 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_27_gram461_checked : box12112_27_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram459_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram461_run (by decide +kernel)

def box12112_27_gram459 : Tree 12 := .split 3 0x928686326132 2 8 (-84708178831133) box12112_27_gram460 box12112_27_gram461
private theorem box12112_27_gram459_checked : box12112_27_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram458_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram459_run box12112_27_gram459_left_eq box12112_27_gram459_right_eq box12112_27_gram460_checked box12112_27_gram461_checked

private def box12112_27_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram458_right.bind (run row12112Orientation.signs 6 0x928686329271867376326032))).map Grid.toRows)
private def box12112_27_gram462_run0 : Option (Grid 12) := box12112_27_gram462_run0Rows.map Grid.ofRows
private theorem box12112_27_gram462_run0_eq : (box12112_27_gram458_right.bind (run row12112Orientation.signs 6 0x928686329271867376326032)) = box12112_27_gram462_run0 := by decide +kernel

private theorem box12112_27_gram462_run : box12112_27_gram458_right.bind (run row12112Orientation.signs 6 0x928686329271867376326032) = box12112_27_gram462_run0 :=
  box12112_27_gram462_run0_eq

private def box12112_27_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram462_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram462_left : Option (Grid 12) := box12112_27_gram462_leftRows.map Grid.ofRows
private theorem box12112_27_gram462_left_eq : splitChild? row12112Orientation.signs box12112_27_gram462_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram462_left := by decide +kernel

private def box12112_27_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram462_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram462_right : Option (Grid 12) := box12112_27_gram462_rightRows.map Grid.ofRows
private theorem box12112_27_gram462_right_eq : splitChild? row12112Orientation.signs box12112_27_gram462_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram462_right := by decide +kernel

private def box12112_27_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram462_left.bind (run row12112Orientation.signs 25 0x8492846242814251648054966582956284919271869091829082906292719071902192867283718391825182863281328032))).map Grid.toRows)
private def box12112_27_gram463_run0 : Option (Grid 12) := box12112_27_gram463_run0Rows.map Grid.ofRows
private theorem box12112_27_gram463_run0_eq : (box12112_27_gram462_left.bind (run row12112Orientation.signs 25 0x8492846242814251648054966582956284919271869091829082906292719071902192867283718391825182863281328032)) = box12112_27_gram463_run0 := by decide +kernel

private theorem box12112_27_gram463_run : box12112_27_gram462_left.bind (run row12112Orientation.signs 25 0x8492846242814251648054966582956284919271869091829082906292719071902192867283718391825182863281328032) = box12112_27_gram463_run0 :=
  box12112_27_gram463_run0_eq

def box12112_27_gram463 : Tree 12 := .close 25 0x8492846242814251648054966582956284919271869091829082906292719071902192867283718391825182863281328032
private theorem box12112_27_gram463_checked : box12112_27_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram462_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram463_run (by decide +kernel)

private def box12112_27_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram462_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_27_gram464_run0 : Option (Grid 12) := box12112_27_gram464_run0Rows.map Grid.ofRows
private theorem box12112_27_gram464_run0_eq : (box12112_27_gram462_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_27_gram464_run0 := by decide +kernel

private theorem box12112_27_gram464_run : box12112_27_gram462_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_27_gram464_run0 :=
  box12112_27_gram464_run0_eq

def box12112_27_gram464 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_27_gram464_checked : box12112_27_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram462_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram464_run (by decide +kernel)

def box12112_27_gram462 : Tree 12 := .split 6 0x928686329271867376326032 2 8 (-84708178831133) box12112_27_gram463 box12112_27_gram464
private theorem box12112_27_gram462_checked : box12112_27_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram458_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram462_run box12112_27_gram462_left_eq box12112_27_gram462_right_eq box12112_27_gram463_checked box12112_27_gram464_checked

def box12112_27_gram458 : Tree 12 := .split 10 0x8152513270325120421072835063538265322130 3 6 (-38353278161707) box12112_27_gram459 box12112_27_gram462
private theorem box12112_27_gram458_checked : box12112_27_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram448_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram458_run box12112_27_gram458_left_eq box12112_27_gram458_right_eq box12112_27_gram459_checked box12112_27_gram462_checked

def box12112_27_gram448 : Tree 12 := .split 1 0x4285 2 3 (75764852448665) box12112_27_gram449 box12112_27_gram458
private theorem box12112_27_gram448_checked : box12112_27_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram436_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram448_run box12112_27_gram448_left_eq box12112_27_gram448_right_eq box12112_27_gram449_checked box12112_27_gram458_checked

def box12112_27_gram436 : Tree 12 := .split 4 0x6130867372636032 2 8 (-96003797649718) box12112_27_gram437 box12112_27_gram448
private theorem box12112_27_gram436_checked : box12112_27_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram436_run box12112_27_gram436_left_eq box12112_27_gram436_right_eq box12112_27_gram437_checked box12112_27_gram448_checked

def box12112_27_gram416 : Tree 12 := .split 0 0x0 3 6 (-50130100256815) box12112_27_gram417 box12112_27_gram436
theorem box12112_27_gram416_checked : box12112_27_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram376_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram416_run box12112_27_gram416_left_eq box12112_27_gram416_right_eq box12112_27_gram417_checked box12112_27_gram436_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
