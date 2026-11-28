module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram415_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_22_gram416_run0 : Option (Grid 12) := box27686_22_gram416_run0Rows.map Grid.ofRows
private theorem box27686_22_gram416_run0_eq : (box27686_22_gram415_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_22_gram416_run0 := by decide +kernel

private theorem box27686_22_gram416_run : box27686_22_gram415_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_22_gram416_run0 :=
  box27686_22_gram416_run0_eq

private def box27686_22_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram416_run0 0 0 1 10 (158729346612001) false).map Grid.toRows)
private def box27686_22_gram416_left : Option (Grid 12) := box27686_22_gram416_leftRows.map Grid.ofRows
private theorem box27686_22_gram416_left_eq : splitChild? row27686Orientation.signs box27686_22_gram416_run0 0 0 1 10 (158729346612001) false = box27686_22_gram416_left := by decide +kernel

private def box27686_22_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram416_run0 0 0 1 10 (158729346612001) true).map Grid.toRows)
private def box27686_22_gram416_right : Option (Grid 12) := box27686_22_gram416_rightRows.map Grid.ofRows
private theorem box27686_22_gram416_right_eq : splitChild? row27686Orientation.signs box27686_22_gram416_run0 0 0 1 10 (158729346612001) true = box27686_22_gram416_right := by decide +kernel

private theorem box27686_22_gram417_run : box27686_22_gram416_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram416_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram416_left

private def box27686_22_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram416_left 0 0 1 7 (-77061011944896) false).map Grid.toRows)
private def box27686_22_gram417_left : Option (Grid 12) := box27686_22_gram417_leftRows.map Grid.ofRows
private theorem box27686_22_gram417_left_eq : splitChild? row27686Orientation.signs box27686_22_gram416_left 0 0 1 7 (-77061011944896) false = box27686_22_gram417_left := by decide +kernel

private def box27686_22_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram416_left 0 0 1 7 (-77061011944896) true).map Grid.toRows)
private def box27686_22_gram417_right : Option (Grid 12) := box27686_22_gram417_rightRows.map Grid.ofRows
private theorem box27686_22_gram417_right_eq : splitChild? row27686Orientation.signs box27686_22_gram416_left 0 0 1 7 (-77061011944896) true = box27686_22_gram417_right := by decide +kernel

private def box27686_22_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram417_left.bind (run row27686Orientation.signs 7 0x914343717341437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram418_run0 : Option (Grid 12) := box27686_22_gram418_run0Rows.map Grid.ofRows
private theorem box27686_22_gram418_run0_eq : (box27686_22_gram417_left.bind (run row27686Orientation.signs 7 0x914343717341437575a154a1a471)) = box27686_22_gram418_run0 := by decide +kernel

private theorem box27686_22_gram418_run : box27686_22_gram417_left.bind (run row27686Orientation.signs 7 0x914343717341437575a154a1a471) = box27686_22_gram418_run0 :=
  box27686_22_gram418_run0_eq

private def box27686_22_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram418_run0 0 0 1 10 (137747764924335) false).map Grid.toRows)
private def box27686_22_gram418_left : Option (Grid 12) := box27686_22_gram418_leftRows.map Grid.ofRows
private theorem box27686_22_gram418_left_eq : splitChild? row27686Orientation.signs box27686_22_gram418_run0 0 0 1 10 (137747764924335) false = box27686_22_gram418_left := by decide +kernel

private def box27686_22_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram418_run0 0 0 1 10 (137747764924335) true).map Grid.toRows)
private def box27686_22_gram418_right : Option (Grid 12) := box27686_22_gram418_rightRows.map Grid.ofRows
private theorem box27686_22_gram418_right_eq : splitChild? row27686Orientation.signs box27686_22_gram418_run0 0 0 1 10 (137747764924335) true = box27686_22_gram418_right := by decide +kernel

private theorem box27686_22_gram419_run : box27686_22_gram418_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram418_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram418_left

private def box27686_22_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram418_left 0 0 1 7 (-96913597590783) false).map Grid.toRows)
private def box27686_22_gram419_left : Option (Grid 12) := box27686_22_gram419_leftRows.map Grid.ofRows
private theorem box27686_22_gram419_left_eq : splitChild? row27686Orientation.signs box27686_22_gram418_left 0 0 1 7 (-96913597590783) false = box27686_22_gram419_left := by decide +kernel

private def box27686_22_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram418_left 0 0 1 7 (-96913597590783) true).map Grid.toRows)
private def box27686_22_gram419_right : Option (Grid 12) := box27686_22_gram419_rightRows.map Grid.ofRows
private theorem box27686_22_gram419_right_eq : splitChild? row27686Orientation.signs box27686_22_gram418_left 0 0 1 7 (-96913597590783) true = box27686_22_gram419_right := by decide +kernel

private def box27686_22_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram419_left.bind (run row27686Orientation.signs 11 0x917397409140904370314031a471a371437197417341))).map Grid.toRows)
private def box27686_22_gram420_run0 : Option (Grid 12) := box27686_22_gram420_run0Rows.map Grid.ofRows
private theorem box27686_22_gram420_run0_eq : (box27686_22_gram419_left.bind (run row27686Orientation.signs 11 0x917397409140904370314031a471a371437197417341)) = box27686_22_gram420_run0 := by decide +kernel

private theorem box27686_22_gram420_run : box27686_22_gram419_left.bind (run row27686Orientation.signs 11 0x917397409140904370314031a471a371437197417341) = box27686_22_gram420_run0 :=
  box27686_22_gram420_run0_eq

private def box27686_22_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram420_run0 0 0 1 10 (127256974080502) false).map Grid.toRows)
private def box27686_22_gram420_left : Option (Grid 12) := box27686_22_gram420_leftRows.map Grid.ofRows
private theorem box27686_22_gram420_left_eq : splitChild? row27686Orientation.signs box27686_22_gram420_run0 0 0 1 10 (127256974080502) false = box27686_22_gram420_left := by decide +kernel

private def box27686_22_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram420_run0 0 0 1 10 (127256974080502) true).map Grid.toRows)
private def box27686_22_gram420_right : Option (Grid 12) := box27686_22_gram420_rightRows.map Grid.ofRows
private theorem box27686_22_gram420_right_eq : splitChild? row27686Orientation.signs box27686_22_gram420_run0 0 0 1 10 (127256974080502) true = box27686_22_gram420_right := by decide +kernel

private def box27686_22_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram420_left.bind (run row27686Orientation.signs 15 0x73a88793974073a887939873703173a887a387939871a34187a3a471a341))).map Grid.toRows)
private def box27686_22_gram421_run0 : Option (Grid 12) := box27686_22_gram421_run0Rows.map Grid.ofRows
private theorem box27686_22_gram421_run0_eq : (box27686_22_gram420_left.bind (run row27686Orientation.signs 15 0x73a88793974073a887939873703173a887a387939871a34187a3a471a341)) = box27686_22_gram421_run0 := by decide +kernel

private theorem box27686_22_gram421_run : box27686_22_gram420_left.bind (run row27686Orientation.signs 15 0x73a88793974073a887939873703173a887a387939871a34187a3a471a341) = box27686_22_gram421_run0 :=
  box27686_22_gram421_run0_eq

def box27686_22_gram421 : Tree 12 := .close 15 0x73a88793974073a887939873703173a887a387939871a34187a3a471a341
private theorem box27686_22_gram421_checked : box27686_22_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram420_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram421_run (by decide +kernel)

private theorem box27686_22_gram422_run : box27686_22_gram420_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram420_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram420_right

private def box27686_22_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram420_right 0 0 1 7 (-106839890413726) false).map Grid.toRows)
private def box27686_22_gram422_left : Option (Grid 12) := box27686_22_gram422_leftRows.map Grid.ofRows
private theorem box27686_22_gram422_left_eq : splitChild? row27686Orientation.signs box27686_22_gram420_right 0 0 1 7 (-106839890413726) false = box27686_22_gram422_left := by decide +kernel

private def box27686_22_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram420_right 0 0 1 7 (-106839890413726) true).map Grid.toRows)
private def box27686_22_gram422_right : Option (Grid 12) := box27686_22_gram422_rightRows.map Grid.ofRows
private theorem box27686_22_gram422_right_eq : splitChild? row27686Orientation.signs box27686_22_gram420_right 0 0 1 7 (-106839890413726) true = box27686_22_gram422_right := by decide +kernel

private def box27686_22_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram422_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_22_gram423_run0 : Option (Grid 12) := box27686_22_gram423_run0Rows.map Grid.ofRows
private theorem box27686_22_gram423_run0_eq : (box27686_22_gram422_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_22_gram423_run0 := by decide +kernel

private theorem box27686_22_gram423_run : box27686_22_gram422_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_22_gram423_run0 :=
  box27686_22_gram423_run0_eq

def box27686_22_gram423 : Tree 12 := .close 3 0x417371434371
private theorem box27686_22_gram423_checked : box27686_22_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram422_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram423_run (by decide +kernel)

private def box27686_22_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram422_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_22_gram424_run0 : Option (Grid 12) := box27686_22_gram424_run0Rows.map Grid.ofRows
private theorem box27686_22_gram424_run0_eq : (box27686_22_gram422_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_22_gram424_run0 := by decide +kernel

private theorem box27686_22_gram424_run : box27686_22_gram422_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_22_gram424_run0 :=
  box27686_22_gram424_run0_eq

def box27686_22_gram424 : Tree 12 := .close 2 0x71434371
private theorem box27686_22_gram424_checked : box27686_22_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram422_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram424_run (by decide +kernel)

def box27686_22_gram422 : Tree 12 := .split 0 0x0 1 7 (-106839890413726) box27686_22_gram423 box27686_22_gram424
private theorem box27686_22_gram422_checked : box27686_22_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram422_run box27686_22_gram422_left_eq box27686_22_gram422_right_eq box27686_22_gram423_checked box27686_22_gram424_checked

def box27686_22_gram420 : Tree 12 := .split 11 0x917397409140904370314031a471a371437197417341 1 10 (127256974080502) box27686_22_gram421 box27686_22_gram422
private theorem box27686_22_gram420_checked : box27686_22_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram419_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram420_run box27686_22_gram420_left_eq box27686_22_gram420_right_eq box27686_22_gram421_checked box27686_22_gram422_checked

private theorem box27686_22_gram425_run : box27686_22_gram419_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram419_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram419_right

private def box27686_22_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram419_right 0 0 1 10 (127256974080502) false).map Grid.toRows)
private def box27686_22_gram425_left : Option (Grid 12) := box27686_22_gram425_leftRows.map Grid.ofRows
private theorem box27686_22_gram425_left_eq : splitChild? row27686Orientation.signs box27686_22_gram419_right 0 0 1 10 (127256974080502) false = box27686_22_gram425_left := by decide +kernel

private def box27686_22_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram419_right 0 0 1 10 (127256974080502) true).map Grid.toRows)
private def box27686_22_gram425_right : Option (Grid 12) := box27686_22_gram425_rightRows.map Grid.ofRows
private theorem box27686_22_gram425_right_eq : splitChild? row27686Orientation.signs box27686_22_gram419_right 0 0 1 10 (127256974080502) true = box27686_22_gram425_right := by decide +kernel

private theorem box27686_22_gram426_run : box27686_22_gram425_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram425_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram425_left

private def box27686_22_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram425_left 0 0 1 7 (-86987304767840) false).map Grid.toRows)
private def box27686_22_gram426_left : Option (Grid 12) := box27686_22_gram426_leftRows.map Grid.ofRows
private theorem box27686_22_gram426_left_eq : splitChild? row27686Orientation.signs box27686_22_gram425_left 0 0 1 7 (-86987304767840) false = box27686_22_gram426_left := by decide +kernel

private def box27686_22_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram425_left 0 0 1 7 (-86987304767840) true).map Grid.toRows)
private def box27686_22_gram426_right : Option (Grid 12) := box27686_22_gram426_rightRows.map Grid.ofRows
private theorem box27686_22_gram426_right_eq : splitChild? row27686Orientation.signs box27686_22_gram425_left 0 0 1 7 (-86987304767840) true = box27686_22_gram426_right := by decide +kernel

private def box27686_22_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram426_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_22_gram427_run0 : Option (Grid 12) := box27686_22_gram427_run0Rows.map Grid.ofRows
private theorem box27686_22_gram427_run0_eq : (box27686_22_gram426_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_22_gram427_run0 := by decide +kernel

private theorem box27686_22_gram427_run : box27686_22_gram426_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_22_gram427_run0 :=
  box27686_22_gram427_run0_eq

def box27686_22_gram427 : Tree 12 := .close 2 0x31744371
private theorem box27686_22_gram427_checked : box27686_22_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram426_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram427_run (by decide +kernel)

private def box27686_22_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram426_right.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_22_gram428_run0 : Option (Grid 12) := box27686_22_gram428_run0Rows.map Grid.ofRows
private theorem box27686_22_gram428_run0_eq : (box27686_22_gram426_right.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_22_gram428_run0 := by decide +kernel

private theorem box27686_22_gram428_run : box27686_22_gram426_right.bind (run row27686Orientation.signs 2 0x31744371) = box27686_22_gram428_run0 :=
  box27686_22_gram428_run0_eq

def box27686_22_gram428 : Tree 12 := .close 2 0x31744371
private theorem box27686_22_gram428_checked : box27686_22_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram426_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram428_run (by decide +kernel)

def box27686_22_gram426 : Tree 12 := .split 0 0x0 1 7 (-86987304767840) box27686_22_gram427 box27686_22_gram428
private theorem box27686_22_gram426_checked : box27686_22_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram425_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram426_run box27686_22_gram426_left_eq box27686_22_gram426_right_eq box27686_22_gram427_checked box27686_22_gram428_checked

private theorem box27686_22_gram429_run : box27686_22_gram425_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram425_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram425_right

private def box27686_22_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram425_right 0 0 1 7 (-86987304767840) false).map Grid.toRows)
private def box27686_22_gram429_left : Option (Grid 12) := box27686_22_gram429_leftRows.map Grid.ofRows
private theorem box27686_22_gram429_left_eq : splitChild? row27686Orientation.signs box27686_22_gram425_right 0 0 1 7 (-86987304767840) false = box27686_22_gram429_left := by decide +kernel

private def box27686_22_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram425_right 0 0 1 7 (-86987304767840) true).map Grid.toRows)
private def box27686_22_gram429_right : Option (Grid 12) := box27686_22_gram429_rightRows.map Grid.ofRows
private theorem box27686_22_gram429_right_eq : splitChild? row27686Orientation.signs box27686_22_gram425_right 0 0 1 7 (-86987304767840) true = box27686_22_gram429_right := by decide +kernel

private def box27686_22_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram429_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_22_gram430_run0 : Option (Grid 12) := box27686_22_gram430_run0Rows.map Grid.ofRows
private theorem box27686_22_gram430_run0_eq : (box27686_22_gram429_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_22_gram430_run0 := by decide +kernel

private theorem box27686_22_gram430_run : box27686_22_gram429_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_22_gram430_run0 :=
  box27686_22_gram430_run0_eq

def box27686_22_gram430 : Tree 12 := .close 2 0x31744371
private theorem box27686_22_gram430_checked : box27686_22_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram429_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram430_run (by decide +kernel)

private def box27686_22_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram429_right.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_22_gram431_run0 : Option (Grid 12) := box27686_22_gram431_run0Rows.map Grid.ofRows
private theorem box27686_22_gram431_run0_eq : (box27686_22_gram429_right.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_22_gram431_run0 := by decide +kernel

private theorem box27686_22_gram431_run : box27686_22_gram429_right.bind (run row27686Orientation.signs 2 0x31744371) = box27686_22_gram431_run0 :=
  box27686_22_gram431_run0_eq

def box27686_22_gram431 : Tree 12 := .close 2 0x31744371
private theorem box27686_22_gram431_checked : box27686_22_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram429_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram431_run (by decide +kernel)

def box27686_22_gram429 : Tree 12 := .split 0 0x0 1 7 (-86987304767840) box27686_22_gram430 box27686_22_gram431
private theorem box27686_22_gram429_checked : box27686_22_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram425_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram429_run box27686_22_gram429_left_eq box27686_22_gram429_right_eq box27686_22_gram430_checked box27686_22_gram431_checked

def box27686_22_gram425 : Tree 12 := .split 0 0x0 1 10 (127256974080502) box27686_22_gram426 box27686_22_gram429
private theorem box27686_22_gram425_checked : box27686_22_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram419_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram425_run box27686_22_gram425_left_eq box27686_22_gram425_right_eq box27686_22_gram426_checked box27686_22_gram429_checked

def box27686_22_gram419 : Tree 12 := .split 0 0x0 1 7 (-96913597590783) box27686_22_gram420 box27686_22_gram425
private theorem box27686_22_gram419_checked : box27686_22_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram418_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram419_run box27686_22_gram419_left_eq box27686_22_gram419_right_eq box27686_22_gram420_checked box27686_22_gram425_checked

private theorem box27686_22_gram432_run : box27686_22_gram418_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram418_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram418_right

private def box27686_22_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram418_right 0 0 1 7 (-96913597590783) false).map Grid.toRows)
private def box27686_22_gram432_left : Option (Grid 12) := box27686_22_gram432_leftRows.map Grid.ofRows
private theorem box27686_22_gram432_left_eq : splitChild? row27686Orientation.signs box27686_22_gram418_right 0 0 1 7 (-96913597590783) false = box27686_22_gram432_left := by decide +kernel

private def box27686_22_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram418_right 0 0 1 7 (-96913597590783) true).map Grid.toRows)
private def box27686_22_gram432_right : Option (Grid 12) := box27686_22_gram432_rightRows.map Grid.ofRows
private theorem box27686_22_gram432_right_eq : splitChild? row27686Orientation.signs box27686_22_gram418_right 0 0 1 7 (-96913597590783) true = box27686_22_gram432_right := by decide +kernel

private theorem box27686_22_gram433_run : box27686_22_gram432_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram432_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram432_left

private def box27686_22_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram432_left 0 0 1 10 (148238555768168) false).map Grid.toRows)
private def box27686_22_gram433_left : Option (Grid 12) := box27686_22_gram433_leftRows.map Grid.ofRows
private theorem box27686_22_gram433_left_eq : splitChild? row27686Orientation.signs box27686_22_gram432_left 0 0 1 10 (148238555768168) false = box27686_22_gram433_left := by decide +kernel

private def box27686_22_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram432_left 0 0 1 10 (148238555768168) true).map Grid.toRows)
private def box27686_22_gram433_right : Option (Grid 12) := box27686_22_gram433_rightRows.map Grid.ofRows
private theorem box27686_22_gram433_right_eq : splitChild? row27686Orientation.signs box27686_22_gram432_left 0 0 1 10 (148238555768168) true = box27686_22_gram433_right := by decide +kernel

private theorem box27686_22_gram434_run : box27686_22_gram433_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram433_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram433_left

private def box27686_22_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram433_left 0 0 1 7 (-106839890413726) false).map Grid.toRows)
private def box27686_22_gram434_left : Option (Grid 12) := box27686_22_gram434_leftRows.map Grid.ofRows
private theorem box27686_22_gram434_left_eq : splitChild? row27686Orientation.signs box27686_22_gram433_left 0 0 1 7 (-106839890413726) false = box27686_22_gram434_left := by decide +kernel

private def box27686_22_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram433_left 0 0 1 7 (-106839890413726) true).map Grid.toRows)
private def box27686_22_gram434_right : Option (Grid 12) := box27686_22_gram434_rightRows.map Grid.ofRows
private theorem box27686_22_gram434_right_eq : splitChild? row27686Orientation.signs box27686_22_gram433_left 0 0 1 7 (-106839890413726) true = box27686_22_gram434_right := by decide +kernel

private def box27686_22_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram434_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_22_gram435_run0 : Option (Grid 12) := box27686_22_gram435_run0Rows.map Grid.ofRows
private theorem box27686_22_gram435_run0_eq : (box27686_22_gram434_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_22_gram435_run0 := by decide +kernel

private theorem box27686_22_gram435_run : box27686_22_gram434_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_22_gram435_run0 :=
  box27686_22_gram435_run0_eq

def box27686_22_gram435 : Tree 12 := .close 3 0x417343717341
private theorem box27686_22_gram435_checked : box27686_22_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram434_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram435_run (by decide +kernel)

private def box27686_22_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram434_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_22_gram436_run0 : Option (Grid 12) := box27686_22_gram436_run0Rows.map Grid.ofRows
private theorem box27686_22_gram436_run0_eq : (box27686_22_gram434_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_22_gram436_run0 := by decide +kernel

private theorem box27686_22_gram436_run : box27686_22_gram434_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_22_gram436_run0 :=
  box27686_22_gram436_run0_eq

def box27686_22_gram436 : Tree 12 := .close 3 0x714343717341
private theorem box27686_22_gram436_checked : box27686_22_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram434_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram436_run (by decide +kernel)

def box27686_22_gram434 : Tree 12 := .split 0 0x0 1 7 (-106839890413726) box27686_22_gram435 box27686_22_gram436
private theorem box27686_22_gram434_checked : box27686_22_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram433_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram434_run box27686_22_gram434_left_eq box27686_22_gram434_right_eq box27686_22_gram435_checked box27686_22_gram436_checked

private theorem box27686_22_gram437_run : box27686_22_gram433_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram433_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram433_right

private def box27686_22_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram433_right 0 0 1 7 (-106839890413726) false).map Grid.toRows)
private def box27686_22_gram437_left : Option (Grid 12) := box27686_22_gram437_leftRows.map Grid.ofRows
private theorem box27686_22_gram437_left_eq : splitChild? row27686Orientation.signs box27686_22_gram433_right 0 0 1 7 (-106839890413726) false = box27686_22_gram437_left := by decide +kernel

private def box27686_22_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram433_right 0 0 1 7 (-106839890413726) true).map Grid.toRows)
private def box27686_22_gram437_right : Option (Grid 12) := box27686_22_gram437_rightRows.map Grid.ofRows
private theorem box27686_22_gram437_right_eq : splitChild? row27686Orientation.signs box27686_22_gram433_right 0 0 1 7 (-106839890413726) true = box27686_22_gram437_right := by decide +kernel

private def box27686_22_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram437_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_22_gram438_run0 : Option (Grid 12) := box27686_22_gram438_run0Rows.map Grid.ofRows
private theorem box27686_22_gram438_run0_eq : (box27686_22_gram437_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_22_gram438_run0 := by decide +kernel

private theorem box27686_22_gram438_run : box27686_22_gram437_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_22_gram438_run0 :=
  box27686_22_gram438_run0_eq

def box27686_22_gram438 : Tree 12 := .close 3 0x417343717341
private theorem box27686_22_gram438_checked : box27686_22_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram437_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram438_run (by decide +kernel)

private def box27686_22_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram437_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_22_gram439_run0 : Option (Grid 12) := box27686_22_gram439_run0Rows.map Grid.ofRows
private theorem box27686_22_gram439_run0_eq : (box27686_22_gram437_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_22_gram439_run0 := by decide +kernel

private theorem box27686_22_gram439_run : box27686_22_gram437_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_22_gram439_run0 :=
  box27686_22_gram439_run0_eq

def box27686_22_gram439 : Tree 12 := .close 3 0x714343717341
private theorem box27686_22_gram439_checked : box27686_22_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram437_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram439_run (by decide +kernel)

def box27686_22_gram437 : Tree 12 := .split 0 0x0 1 7 (-106839890413726) box27686_22_gram438 box27686_22_gram439
private theorem box27686_22_gram437_checked : box27686_22_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram433_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram437_run box27686_22_gram437_left_eq box27686_22_gram437_right_eq box27686_22_gram438_checked box27686_22_gram439_checked

def box27686_22_gram433 : Tree 12 := .split 0 0x0 1 10 (148238555768168) box27686_22_gram434 box27686_22_gram437
private theorem box27686_22_gram433_checked : box27686_22_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram432_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram433_run box27686_22_gram433_left_eq box27686_22_gram433_right_eq box27686_22_gram434_checked box27686_22_gram437_checked

private def box27686_22_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram432_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_22_gram440_run0 : Option (Grid 12) := box27686_22_gram440_run0Rows.map Grid.ofRows
private theorem box27686_22_gram440_run0_eq : (box27686_22_gram432_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_22_gram440_run0 := by decide +kernel

private theorem box27686_22_gram440_run : box27686_22_gram432_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_22_gram440_run0 :=
  box27686_22_gram440_run0_eq

private def box27686_22_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram440_run0 0 0 1 10 (148238555768168) false).map Grid.toRows)
private def box27686_22_gram440_left : Option (Grid 12) := box27686_22_gram440_leftRows.map Grid.ofRows
private theorem box27686_22_gram440_left_eq : splitChild? row27686Orientation.signs box27686_22_gram440_run0 0 0 1 10 (148238555768168) false = box27686_22_gram440_left := by decide +kernel

private def box27686_22_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram440_run0 0 0 1 10 (148238555768168) true).map Grid.toRows)
private def box27686_22_gram440_right : Option (Grid 12) := box27686_22_gram440_rightRows.map Grid.ofRows
private theorem box27686_22_gram440_right_eq : splitChild? row27686Orientation.signs box27686_22_gram440_run0 0 0 1 10 (148238555768168) true = box27686_22_gram440_right := by decide +kernel

private theorem box27686_22_gram441_run : box27686_22_gram440_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram440_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram440_left

private def box27686_22_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram440_left 0 0 1 7 (-86987304767840) false).map Grid.toRows)
private def box27686_22_gram441_left : Option (Grid 12) := box27686_22_gram441_leftRows.map Grid.ofRows
private theorem box27686_22_gram441_left_eq : splitChild? row27686Orientation.signs box27686_22_gram440_left 0 0 1 7 (-86987304767840) false = box27686_22_gram441_left := by decide +kernel

private def box27686_22_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram440_left 0 0 1 7 (-86987304767840) true).map Grid.toRows)
private def box27686_22_gram441_right : Option (Grid 12) := box27686_22_gram441_rightRows.map Grid.ofRows
private theorem box27686_22_gram441_right_eq : splitChild? row27686Orientation.signs box27686_22_gram440_left 0 0 1 7 (-86987304767840) true = box27686_22_gram441_right := by decide +kernel

private def box27686_22_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram441_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_22_gram442_run0 : Option (Grid 12) := box27686_22_gram442_run0Rows.map Grid.ofRows
private theorem box27686_22_gram442_run0_eq : (box27686_22_gram441_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_22_gram442_run0 := by decide +kernel

private theorem box27686_22_gram442_run : box27686_22_gram441_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_22_gram442_run0 :=
  box27686_22_gram442_run0_eq

def box27686_22_gram442 : Tree 12 := .close 2 0x31744371
private theorem box27686_22_gram442_checked : box27686_22_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram441_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram442_run (by decide +kernel)

private def box27686_22_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram441_right.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_22_gram443_run0 : Option (Grid 12) := box27686_22_gram443_run0Rows.map Grid.ofRows
private theorem box27686_22_gram443_run0_eq : (box27686_22_gram441_right.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_22_gram443_run0 := by decide +kernel

private theorem box27686_22_gram443_run : box27686_22_gram441_right.bind (run row27686Orientation.signs 2 0x31744371) = box27686_22_gram443_run0 :=
  box27686_22_gram443_run0_eq

def box27686_22_gram443 : Tree 12 := .close 2 0x31744371
private theorem box27686_22_gram443_checked : box27686_22_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram441_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram443_run (by decide +kernel)

def box27686_22_gram441 : Tree 12 := .split 0 0x0 1 7 (-86987304767840) box27686_22_gram442 box27686_22_gram443
private theorem box27686_22_gram441_checked : box27686_22_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram440_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram441_run box27686_22_gram441_left_eq box27686_22_gram441_right_eq box27686_22_gram442_checked box27686_22_gram443_checked

private def box27686_22_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram440_right.bind (run row27686Orientation.signs 3 0x317471a373a1))).map Grid.toRows)
private def box27686_22_gram444_run0 : Option (Grid 12) := box27686_22_gram444_run0Rows.map Grid.ofRows
private theorem box27686_22_gram444_run0_eq : (box27686_22_gram440_right.bind (run row27686Orientation.signs 3 0x317471a373a1)) = box27686_22_gram444_run0 := by decide +kernel

private theorem box27686_22_gram444_run : box27686_22_gram440_right.bind (run row27686Orientation.signs 3 0x317471a373a1) = box27686_22_gram444_run0 :=
  box27686_22_gram444_run0_eq

def box27686_22_gram444 : Tree 12 := .close 3 0x317471a373a1
private theorem box27686_22_gram444_checked : box27686_22_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram440_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram444_run (by decide +kernel)

def box27686_22_gram440 : Tree 12 := .split 1 0x4371 1 10 (148238555768168) box27686_22_gram441 box27686_22_gram444
private theorem box27686_22_gram440_checked : box27686_22_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram432_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram440_run box27686_22_gram440_left_eq box27686_22_gram440_right_eq box27686_22_gram441_checked box27686_22_gram444_checked

def box27686_22_gram432 : Tree 12 := .split 0 0x0 1 7 (-96913597590783) box27686_22_gram433 box27686_22_gram440
private theorem box27686_22_gram432_checked : box27686_22_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram418_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram432_run box27686_22_gram432_left_eq box27686_22_gram432_right_eq box27686_22_gram433_checked box27686_22_gram440_checked

def box27686_22_gram418 : Tree 12 := .split 7 0x914343717341437575a154a1a471 1 10 (137747764924335) box27686_22_gram419 box27686_22_gram432
private theorem box27686_22_gram418_checked : box27686_22_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram417_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram418_run box27686_22_gram418_left_eq box27686_22_gram418_right_eq box27686_22_gram419_checked box27686_22_gram432_checked

private def box27686_22_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram417_right.bind (run row27686Orientation.signs 5 0x70323270a471a3717031))).map Grid.toRows)
private def box27686_22_gram445_run0 : Option (Grid 12) := box27686_22_gram445_run0Rows.map Grid.ofRows
private theorem box27686_22_gram445_run0_eq : (box27686_22_gram417_right.bind (run row27686Orientation.signs 5 0x70323270a471a3717031)) = box27686_22_gram445_run0 := by decide +kernel

private theorem box27686_22_gram445_run : box27686_22_gram417_right.bind (run row27686Orientation.signs 5 0x70323270a471a3717031) = box27686_22_gram445_run0 :=
  box27686_22_gram445_run0_eq

private def box27686_22_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram445_run0 0 0 3 7 (-52682235074837) false).map Grid.toRows)
private def box27686_22_gram445_left : Option (Grid 12) := box27686_22_gram445_leftRows.map Grid.ofRows
private theorem box27686_22_gram445_left_eq : splitChild? row27686Orientation.signs box27686_22_gram445_run0 0 0 3 7 (-52682235074837) false = box27686_22_gram445_left := by decide +kernel

private def box27686_22_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram445_run0 0 0 3 7 (-52682235074837) true).map Grid.toRows)
private def box27686_22_gram445_right : Option (Grid 12) := box27686_22_gram445_rightRows.map Grid.ofRows
private theorem box27686_22_gram445_right_eq : splitChild? row27686Orientation.signs box27686_22_gram445_run0 0 0 3 7 (-52682235074837) true = box27686_22_gram445_right := by decide +kernel

private def box27686_22_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram445_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_22_gram446_run0 : Option (Grid 12) := box27686_22_gram446_run0Rows.map Grid.ofRows
private theorem box27686_22_gram446_run0_eq : (box27686_22_gram445_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_22_gram446_run0 := by decide +kernel

private theorem box27686_22_gram446_run : box27686_22_gram445_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_22_gram446_run0 :=
  box27686_22_gram446_run0_eq

def box27686_22_gram446 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_22_gram446_checked : box27686_22_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram445_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram446_run (by decide +kernel)

private def box27686_22_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram445_right.bind (run row27686Orientation.signs 32 0x5273a17321739043635271327341403121303210957475a3527321739143637271325371437173412130321075a3217371325471a371537173212130321075a3217371327321632121303210217373212130321021737653a632a37153717321632121306320321075a32173537121303210217371322130321075a3a2732173213032109230213043a721733270))).map Grid.toRows)
private def box27686_22_gram447_run0 : Option (Grid 12) := box27686_22_gram447_run0Rows.map Grid.ofRows
private theorem box27686_22_gram447_run0_eq : (box27686_22_gram445_right.bind (run row27686Orientation.signs 32 0x5273a17321739043635271327341403121303210957475a3527321739143637271325371437173412130321075a3217371325471a371537173212130321075a3217371327321632121303210217373212130321021737653a632a37153717321632121306320321075a32173537121303210217371322130321075a3a2732173213032109230213043a721733270)) = box27686_22_gram447_run0 := by decide +kernel

private def box27686_22_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram447_run0.bind (run row27686Orientation.signs 32 0x5273a17321739043635271327341403121303210957475a3527321739143637271325371437173412130321075a3217371325471a371537173212130321075a32173713273216321213032102173))).map Grid.toRows)
private def box27686_22_gram447_run32 : Option (Grid 12) := box27686_22_gram447_run32Rows.map Grid.ofRows
private theorem box27686_22_gram447_run32_eq : (box27686_22_gram447_run0.bind (run row27686Orientation.signs 32 0x5273a17321739043635271327341403121303210957475a3527321739143637271325371437173412130321075a3217371325471a371537173212130321075a32173713273216321213032102173)) = box27686_22_gram447_run32 := by decide +kernel

private def box27686_22_gram447_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram447_run32.bind (run row27686Orientation.signs 7 0x5273a17321739043635271327341))).map Grid.toRows)
private def box27686_22_gram447_run64 : Option (Grid 12) := box27686_22_gram447_run64Rows.map Grid.ofRows
private theorem box27686_22_gram447_run64_eq : (box27686_22_gram447_run32.bind (run row27686Orientation.signs 7 0x5273a17321739043635271327341)) = box27686_22_gram447_run64 := by decide +kernel

private theorem box27686_22_gram447_run : box27686_22_gram445_right.bind (run row27686Orientation.signs 71 0x5273a17321739043635271327341403121303210957475a3527321739143637271325371437173412130321075a3217371325471a371537173212130321075a3217371327321632121303210217373212130321021737653a632a37153717321632121306320321075a32173537121303210217371322130321075a3a2732173213032109230213043a721733270) = box27686_22_gram447_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x5273a17321739043635271327341403121303210957475a3527321739143637271325371437173412130321075a3217371325471a371537173212130321075a3217371327321632121303210217373212130321021737653a632a37153717321632121306320321075a32173537121303210217371322130321075a3a2732173213032109230213043a721733270 box27686_22_gram447_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x5273a17321739043635271327341403121303210957475a3527321739143637271325371437173412130321075a3217371325471a371537173212130321075a32173713273216321213032102173 box27686_22_gram447_run32_eq (box27686_22_gram447_run64_eq))

private def box27686_22_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram447_run64 0 0 1 10 (133274349913769) false).map Grid.toRows)
private def box27686_22_gram447_left : Option (Grid 12) := box27686_22_gram447_leftRows.map Grid.ofRows
private theorem box27686_22_gram447_left_eq : splitChild? row27686Orientation.signs box27686_22_gram447_run64 0 0 1 10 (133274349913769) false = box27686_22_gram447_left := by decide +kernel

private def box27686_22_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram447_run64 0 0 1 10 (133274349913769) true).map Grid.toRows)
private def box27686_22_gram447_right : Option (Grid 12) := box27686_22_gram447_rightRows.map Grid.ofRows
private theorem box27686_22_gram447_right_eq : splitChild? row27686Orientation.signs box27686_22_gram447_run64 0 0 1 10 (133274349913769) true = box27686_22_gram447_right := by decide +kernel

private def box27686_22_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram447_left.bind (run row27686Orientation.signs 32 0xa974a07487a32173a0739143904376327132a471a37173417031403121303210217371327032437173412130321021737132734121303210a273217363526152713273412130321052732173713275a1734121303210217371327341213032102173713273412130321021737132734121303210217371327341213032102173713273417132213032102173734121303210))).map Grid.toRows)
private def box27686_22_gram448_run0 : Option (Grid 12) := box27686_22_gram448_run0Rows.map Grid.ofRows
private theorem box27686_22_gram448_run0_eq : (box27686_22_gram447_left.bind (run row27686Orientation.signs 32 0xa974a07487a32173a0739143904376327132a471a37173417031403121303210217371327032437173412130321021737132734121303210a273217363526152713273412130321052732173713275a1734121303210217371327341213032102173713273412130321021737132734121303210217371327341213032102173713273417132213032102173734121303210)) = box27686_22_gram448_run0 := by decide +kernel

private def box27686_22_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram448_run0.bind (run row27686Orientation.signs 32 0xa974a07487a32173a0739143904376327132a471a37173417031403121303210217371327032437173412130321021737132734121303210a273217363526152713273412130321052732173713275a17341))).map Grid.toRows)
private def box27686_22_gram448_run32 : Option (Grid 12) := box27686_22_gram448_run32Rows.map Grid.ofRows
private theorem box27686_22_gram448_run32_eq : (box27686_22_gram448_run0.bind (run row27686Orientation.signs 32 0xa974a07487a32173a0739143904376327132a471a37173417031403121303210217371327032437173412130321021737132734121303210a273217363526152713273412130321052732173713275a17341)) = box27686_22_gram448_run32 := by decide +kernel

private def box27686_22_gram448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram448_run32.bind (run row27686Orientation.signs 9 0xa974a07487a32173a0739143904376327132))).map Grid.toRows)
private def box27686_22_gram448_run64 : Option (Grid 12) := box27686_22_gram448_run64Rows.map Grid.ofRows
private theorem box27686_22_gram448_run64_eq : (box27686_22_gram448_run32.bind (run row27686Orientation.signs 9 0xa974a07487a32173a0739143904376327132)) = box27686_22_gram448_run64 := by decide +kernel

private theorem box27686_22_gram448_run : box27686_22_gram447_left.bind (run row27686Orientation.signs 73 0xa974a07487a32173a0739143904376327132a471a37173417031403121303210217371327032437173412130321021737132734121303210a273217363526152713273412130321052732173713275a1734121303210217371327341213032102173713273412130321021737132734121303210217371327341213032102173713273417132213032102173734121303210) = box27686_22_gram448_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xa974a07487a32173a0739143904376327132a471a37173417031403121303210217371327032437173412130321021737132734121303210a273217363526152713273412130321052732173713275a1734121303210217371327341213032102173713273412130321021737132734121303210217371327341213032102173713273417132213032102173734121303210 box27686_22_gram448_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xa974a07487a32173a0739143904376327132a471a37173417031403121303210217371327032437173412130321021737132734121303210a273217363526152713273412130321052732173713275a17341 box27686_22_gram448_run32_eq (box27686_22_gram448_run64_eq))

private def box27686_22_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram448_run64 0 0 1 10 (125020266575219) false).map Grid.toRows)
private def box27686_22_gram448_left : Option (Grid 12) := box27686_22_gram448_leftRows.map Grid.ofRows
private theorem box27686_22_gram448_left_eq : splitChild? row27686Orientation.signs box27686_22_gram448_run64 0 0 1 10 (125020266575219) false = box27686_22_gram448_left := by decide +kernel

private def box27686_22_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram448_run64 0 0 1 10 (125020266575219) true).map Grid.toRows)
private def box27686_22_gram448_right : Option (Grid 12) := box27686_22_gram448_rightRows.map Grid.ofRows
private theorem box27686_22_gram448_right_eq : splitChild? row27686Orientation.signs box27686_22_gram448_run64 0 0 1 10 (125020266575219) true = box27686_22_gram448_right := by decide +kernel

private def box27686_22_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram448_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953904395624031a621862163216021a94021309610321086b961a592a3a6939673a27352732173985395439143904363726072635260528571a471a371537143718271507197417341a04140317621a0215021a94096103210a974a07487a3a2738273527360727132703287a175a154a1a471a3715371437173419731a0219140))).map Grid.toRows)
private def box27686_22_gram449_run0 : Option (Grid 12) := box27686_22_gram449_run0Rows.map Grid.ofRows
private theorem box27686_22_gram449_run0_eq : (box27686_22_gram448_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953904395624031a621862163216021a94021309610321086b961a592a3a6939673a27352732173985395439143904363726072635260528571a471a371537143718271507197417341a04140317621a0215021a94096103210a974a07487a3a2738273527360727132703287a175a154a1a471a3715371437173419731a0219140)) = box27686_22_gram449_run0 := by decide +kernel

private def box27686_22_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram449_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953904395624031a621862163216021a94021309610321086b961a592a3a6939673a27352732173985395439143904363726072635260528571a471a37153714371))).map Grid.toRows)
private def box27686_22_gram449_run32 : Option (Grid 12) := box27686_22_gram449_run32Rows.map Grid.ofRows
private theorem box27686_22_gram449_run32_eq : (box27686_22_gram449_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953904395624031a621862163216021a94021309610321086b961a592a3a6939673a27352732173985395439143904363726072635260528571a471a37153714371)) = box27686_22_gram449_run32 := by decide +kernel

private def box27686_22_gram449_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram449_run32.bind (run row27686Orientation.signs 15 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953))).map Grid.toRows)
private def box27686_22_gram449_run64 : Option (Grid 12) := box27686_22_gram449_run64Rows.map Grid.ofRows
private theorem box27686_22_gram449_run64_eq : (box27686_22_gram449_run32.bind (run row27686Orientation.signs 15 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953)) = box27686_22_gram449_run64 := by decide +kernel

private theorem box27686_22_gram449_run : box27686_22_gram448_left.bind (run row27686Orientation.signs 79 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953904395624031a621862163216021a94021309610321086b961a592a3a6939673a27352732173985395439143904363726072635260528571a471a371537143718271507197417341a04140317621a0215021a94096103210a974a07487a3a2738273527360727132703287a175a154a1a471a3715371437173419731a0219140) = box27686_22_gram449_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953904395624031a621862163216021a94021309610321086b961a592a3a6939673a27352732173985395439143904363726072635260528571a471a371537143718271507197417341a04140317621a0215021a94096103210a974a07487a3a2738273527360727132703287a175a154a1a471a3715371437173419731a0219140 box27686_22_gram449_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953904395624031a621862163216021a94021309610321086b961a592a3a6939673a27352732173985395439143904363726072635260528571a471a37153714371 box27686_22_gram449_run32_eq (box27686_22_gram449_run64_eq))

def box27686_22_gram449 : Tree 12 := .close 79 0x63b996b8b39898b68621632121309610321086b998b661a5a6932173a953904395624031a621862163216021a94021309610321086b961a592a3a6939673a27352732173985395439143904363726072635260528571a471a371537143718271507197417341a04140317621a0215021a94096103210a974a07487a3a2738273527360727132703287a175a154a1a471a3715371437173419731a0219140
private theorem box27686_22_gram449_checked : box27686_22_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram448_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram449_run (by decide +kernel)

private def box27686_22_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram448_right.bind (run row27686Orientation.signs 32 0x906160416490961064a561a590a3a693a953a65391436492637260729562965263526052a3715371437150714231a0317621a94021309610321042a761a5957492a3a27352732173a6539543637260727132703275a154a1a971a4715471a37153714371974173419731a03176215021a940914021303210))).map Grid.toRows)
private def box27686_22_gram450_run0 : Option (Grid 12) := box27686_22_gram450_run0Rows.map Grid.ofRows
private theorem box27686_22_gram450_run0_eq : (box27686_22_gram448_right.bind (run row27686Orientation.signs 32 0x906160416490961064a561a590a3a693a953a65391436492637260729562965263526052a3715371437150714231a0317621a94021309610321042a761a5957492a3a27352732173a6539543637260727132703275a154a1a971a4715471a37153714371974173419731a03176215021a940914021303210)) = box27686_22_gram450_run0 := by decide +kernel

private def box27686_22_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram450_run0.bind (run row27686Orientation.signs 28 0x906160416490961064a561a590a3a693a953a65391436492637260729562965263526052a3715371437150714231a0317621a94021309610))).map Grid.toRows)
private def box27686_22_gram450_run32 : Option (Grid 12) := box27686_22_gram450_run32Rows.map Grid.ofRows
private theorem box27686_22_gram450_run32_eq : (box27686_22_gram450_run0.bind (run row27686Orientation.signs 28 0x906160416490961064a561a590a3a693a953a65391436492637260729562965263526052a3715371437150714231a0317621a94021309610)) = box27686_22_gram450_run32 := by decide +kernel

private theorem box27686_22_gram450_run : box27686_22_gram448_right.bind (run row27686Orientation.signs 60 0x906160416490961064a561a590a3a693a953a65391436492637260729562965263526052a3715371437150714231a0317621a94021309610321042a761a5957492a3a27352732173a6539543637260727132703275a154a1a971a4715471a37153714371974173419731a03176215021a940914021303210) = box27686_22_gram450_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x906160416490961064a561a590a3a693a953a65391436492637260729562965263526052a3715371437150714231a0317621a94021309610321042a761a5957492a3a27352732173a6539543637260727132703275a154a1a971a4715471a37153714371974173419731a03176215021a940914021303210 box27686_22_gram450_run0_eq (box27686_22_gram450_run32_eq)

def box27686_22_gram450 : Tree 12 := .close 60 0x906160416490961064a561a590a3a693a953a65391436492637260729562965263526052a3715371437150714231a0317621a94021309610321042a761a5957492a3a27352732173a6539543637260727132703275a154a1a971a4715471a37153714371974173419731a03176215021a940914021303210
private theorem box27686_22_gram450_checked : box27686_22_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram448_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram450_run (by decide +kernel)

def box27686_22_gram448 : Tree 12 := .split 73 0xa974a07487a32173a0739143904376327132a471a37173417031403121303210217371327032437173412130321021737132734121303210a273217363526152713273412130321052732173713275a1734121303210217371327341213032102173713273412130321021737132734121303210217371327341213032102173713273417132213032102173734121303210 1 10 (125020266575219) box27686_22_gram449 box27686_22_gram450
private theorem box27686_22_gram448_checked : box27686_22_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram447_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram448_run box27686_22_gram448_left_eq box27686_22_gram448_right_eq box27686_22_gram449_checked box27686_22_gram450_checked

private def box27686_22_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram447_right.bind (run row27686Orientation.signs 32 0x5296957496a3a9539753a6539562965263525471a37153716321a94021309610321061a5957475a392a352a390a3a273a073a65395439143607263527632713254a1a971a4715471a3715371437197417341a9319731a0317031a321914021303210))).map Grid.toRows)
private def box27686_22_gram451_run0 : Option (Grid 12) := box27686_22_gram451_run0Rows.map Grid.ofRows
private theorem box27686_22_gram451_run0_eq : (box27686_22_gram447_right.bind (run row27686Orientation.signs 32 0x5296957496a3a9539753a6539562965263525471a37153716321a94021309610321061a5957475a392a352a390a3a273a073a65395439143607263527632713254a1a971a4715471a3715371437197417341a9319731a0317031a321914021303210)) = box27686_22_gram451_run0 := by decide +kernel

private def box27686_22_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram451_run0.bind (run row27686Orientation.signs 17 0x5296957496a3a9539753a6539562965263525471a37153716321a940213096103210))).map Grid.toRows)
private def box27686_22_gram451_run32 : Option (Grid 12) := box27686_22_gram451_run32Rows.map Grid.ofRows
private theorem box27686_22_gram451_run32_eq : (box27686_22_gram451_run0.bind (run row27686Orientation.signs 17 0x5296957496a3a9539753a6539562965263525471a37153716321a940213096103210)) = box27686_22_gram451_run32 := by decide +kernel

private theorem box27686_22_gram451_run : box27686_22_gram447_right.bind (run row27686Orientation.signs 49 0x5296957496a3a9539753a6539562965263525471a37153716321a94021309610321061a5957475a392a352a390a3a273a073a65395439143607263527632713254a1a971a4715471a3715371437197417341a9319731a0317031a321914021303210) = box27686_22_gram451_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x5296957496a3a9539753a6539562965263525471a37153716321a94021309610321061a5957475a392a352a390a3a273a073a65395439143607263527632713254a1a971a4715471a3715371437197417341a9319731a0317031a321914021303210 box27686_22_gram451_run0_eq (box27686_22_gram451_run32_eq)

def box27686_22_gram451 : Tree 12 := .close 49 0x5296957496a3a9539753a6539562965263525471a37153716321a94021309610321061a5957475a392a352a390a3a273a073a65395439143607263527632713254a1a971a4715471a3715371437197417341a9319731a0317031a321914021303210
private theorem box27686_22_gram451_checked : box27686_22_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram447_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram451_run (by decide +kernel)

def box27686_22_gram447 : Tree 12 := .split 71 0x5273a17321739043635271327341403121303210957475a3527321739143637271325371437173412130321075a3217371325471a371537173212130321075a3217371327321632121303210217373212130321021737653a632a37153717321632121306320321075a32173537121303210217371322130321075a3a2732173213032109230213043a721733270 1 10 (133274349913769) box27686_22_gram448 box27686_22_gram451
private theorem box27686_22_gram447_checked : box27686_22_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram445_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram447_run box27686_22_gram447_left_eq box27686_22_gram447_right_eq box27686_22_gram448_checked box27686_22_gram451_checked

def box27686_22_gram445 : Tree 12 := .split 5 0x70323270a471a3717031 3 7 (-52682235074837) box27686_22_gram446 box27686_22_gram447
private theorem box27686_22_gram445_checked : box27686_22_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram417_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram445_run box27686_22_gram445_left_eq box27686_22_gram445_right_eq box27686_22_gram446_checked box27686_22_gram447_checked

def box27686_22_gram417 : Tree 12 := .split 0 0x0 1 7 (-77061011944896) box27686_22_gram418 box27686_22_gram445
private theorem box27686_22_gram417_checked : box27686_22_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram417_run box27686_22_gram417_left_eq box27686_22_gram417_right_eq box27686_22_gram418_checked box27686_22_gram445_checked

private def box27686_22_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram416_right.bind (run row27686Orientation.signs 9 0x714343717341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_22_gram452_run0 : Option (Grid 12) := box27686_22_gram452_run0Rows.map Grid.ofRows
private theorem box27686_22_gram452_run0_eq : (box27686_22_gram416_right.bind (run row27686Orientation.signs 9 0x714343717341437575a371a354a1a471a371)) = box27686_22_gram452_run0 := by decide +kernel

private theorem box27686_22_gram452_run : box27686_22_gram416_right.bind (run row27686Orientation.signs 9 0x714343717341437575a371a354a1a471a371) = box27686_22_gram452_run0 :=
  box27686_22_gram452_run0_eq

def box27686_22_gram452 : Tree 12 := .close 9 0x714343717341437575a371a354a1a471a371
private theorem box27686_22_gram452_checked : box27686_22_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram416_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram452_run (by decide +kernel)

def box27686_22_gram416 : Tree 12 := .split 1 0x75a3 1 10 (158729346612001) box27686_22_gram417 box27686_22_gram452
theorem box27686_22_gram416_checked : box27686_22_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram415_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram416_run box27686_22_gram416_left_eq box27686_22_gram416_right_eq box27686_22_gram417_checked box27686_22_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
