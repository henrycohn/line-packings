module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27873_12_start : Option (Grid 12) := box27873_12_startRows.map Grid.ofRows
private theorem box27873_12_start_eq : (some (angleStart row27873Pattern row27873Cuts (208221114021707, 208590549928640))) = box27873_12_start := by decide +kernel

private def box27873_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_start.bind (run row27873Orientation.signs 24 0x3210b3847184a87454b1435121303210b18484b12130321081b4b18484b154b121303210b18484b1b481a04121303210))).map Grid.toRows)
private def box27873_12_gram0_run0 : Option (Grid 12) := box27873_12_gram0_run0Rows.map Grid.ofRows
private theorem box27873_12_gram0_run0_eq : (box27873_12_start.bind (run row27873Orientation.signs 24 0x3210b3847184a87454b1435121303210b18484b12130321081b4b18484b154b121303210b18484b1b481a04121303210)) = box27873_12_gram0_run0 := by decide +kernel

private theorem box27873_12_gram0_run : box27873_12_start.bind (run row27873Orientation.signs 24 0x3210b3847184a87454b1435121303210b18484b12130321081b4b18484b154b121303210b18484b1b481a04121303210) = box27873_12_gram0_run0 :=
  box27873_12_gram0_run0_eq

private def box27873_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram0_run0 0 0 3 4 (136425735461950) false).map Grid.toRows)
private def box27873_12_gram0_left : Option (Grid 12) := box27873_12_gram0_leftRows.map Grid.ofRows
private theorem box27873_12_gram0_left_eq : splitChild? row27873Orientation.signs box27873_12_gram0_run0 0 0 3 4 (136425735461950) false = box27873_12_gram0_left := by decide +kernel

private def box27873_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram0_run0 0 0 3 4 (136425735461950) true).map Grid.toRows)
private def box27873_12_gram0_right : Option (Grid 12) := box27873_12_gram0_rightRows.map Grid.ofRows
private theorem box27873_12_gram0_right_eq : splitChild? row27873Orientation.signs box27873_12_gram0_run0 0 0 3 4 (136425735461950) true = box27873_12_gram0_right := by decide +kernel

private def box27873_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram0_left.bind (run row27873Orientation.signs 4 0x5043b341b0415431))).map Grid.toRows)
private def box27873_12_gram1_run0 : Option (Grid 12) := box27873_12_gram1_run0Rows.map Grid.ofRows
private theorem box27873_12_gram1_run0_eq : (box27873_12_gram0_left.bind (run row27873Orientation.signs 4 0x5043b341b0415431)) = box27873_12_gram1_run0 := by decide +kernel

private theorem box27873_12_gram1_run : box27873_12_gram0_left.bind (run row27873Orientation.signs 4 0x5043b341b0415431) = box27873_12_gram1_run0 :=
  box27873_12_gram1_run0_eq

private def box27873_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram1_run0 0 0 1 7 (-86448076633202) false).map Grid.toRows)
private def box27873_12_gram1_left : Option (Grid 12) := box27873_12_gram1_leftRows.map Grid.ofRows
private theorem box27873_12_gram1_left_eq : splitChild? row27873Orientation.signs box27873_12_gram1_run0 0 0 1 7 (-86448076633202) false = box27873_12_gram1_left := by decide +kernel

private def box27873_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram1_run0 0 0 1 7 (-86448076633202) true).map Grid.toRows)
private def box27873_12_gram1_right : Option (Grid 12) := box27873_12_gram1_rightRows.map Grid.ofRows
private theorem box27873_12_gram1_right_eq : splitChild? row27873Orientation.signs box27873_12_gram1_run0 0 0 1 7 (-86448076633202) true = box27873_12_gram1_right := by decide +kernel

private def box27873_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram1_left.bind (run row27873Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27873_12_gram2_run0 : Option (Grid 12) := box27873_12_gram2_run0Rows.map Grid.ofRows
private theorem box27873_12_gram2_run0_eq : (box27873_12_gram1_left.bind (run row27873Orientation.signs 1 0x8271)) = box27873_12_gram2_run0 := by decide +kernel

private theorem box27873_12_gram2_run : box27873_12_gram1_left.bind (run row27873Orientation.signs 1 0x8271) = box27873_12_gram2_run0 :=
  box27873_12_gram2_run0_eq

private def box27873_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram2_run0 0 0 3 4 (104596630691303) false).map Grid.toRows)
private def box27873_12_gram2_left : Option (Grid 12) := box27873_12_gram2_leftRows.map Grid.ofRows
private theorem box27873_12_gram2_left_eq : splitChild? row27873Orientation.signs box27873_12_gram2_run0 0 0 3 4 (104596630691303) false = box27873_12_gram2_left := by decide +kernel

private def box27873_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram2_run0 0 0 3 4 (104596630691303) true).map Grid.toRows)
private def box27873_12_gram2_right : Option (Grid 12) := box27873_12_gram2_rightRows.map Grid.ofRows
private theorem box27873_12_gram2_right_eq : splitChild? row27873Orientation.signs box27873_12_gram2_run0 0 0 3 4 (104596630691303) true = box27873_12_gram2_right := by decide +kernel

private def box27873_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram2_left.bind (run row27873Orientation.signs 20 0xa062a231a031213060b4a394a194b094b6544031328064b5439591539143b0438043534154314031))).map Grid.toRows)
private def box27873_12_gram3_run0 : Option (Grid 12) := box27873_12_gram3_run0Rows.map Grid.ofRows
private theorem box27873_12_gram3_run0_eq : (box27873_12_gram2_left.bind (run row27873Orientation.signs 20 0xa062a231a031213060b4a394a194b094b6544031328064b5439591539143b0438043534154314031)) = box27873_12_gram3_run0 := by decide +kernel

private theorem box27873_12_gram3_run : box27873_12_gram2_left.bind (run row27873Orientation.signs 20 0xa062a231a031213060b4a394a194b094b6544031328064b5439591539143b0438043534154314031) = box27873_12_gram3_run0 :=
  box27873_12_gram3_run0_eq

def box27873_12_gram3 : Tree 12 := .close 20 0xa062a231a031213060b4a394a194b094b6544031328064b5439591539143b0438043534154314031
private theorem box27873_12_gram3_checked : box27873_12_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram3_run (by decide +kernel)

private def box27873_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram2_right.bind (run row27873Orientation.signs 4 0xa394a194a0949143))).map Grid.toRows)
private def box27873_12_gram4_run0 : Option (Grid 12) := box27873_12_gram4_run0Rows.map Grid.ofRows
private theorem box27873_12_gram4_run0_eq : (box27873_12_gram2_right.bind (run row27873Orientation.signs 4 0xa394a194a0949143)) = box27873_12_gram4_run0 := by decide +kernel

private theorem box27873_12_gram4_run : box27873_12_gram2_right.bind (run row27873Orientation.signs 4 0xa394a194a0949143) = box27873_12_gram4_run0 :=
  box27873_12_gram4_run0_eq

private def box27873_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram4_run0 0 0 1 7 (-107547020059175) false).map Grid.toRows)
private def box27873_12_gram4_left : Option (Grid 12) := box27873_12_gram4_leftRows.map Grid.ofRows
private theorem box27873_12_gram4_left_eq : splitChild? row27873Orientation.signs box27873_12_gram4_run0 0 0 1 7 (-107547020059175) false = box27873_12_gram4_left := by decide +kernel

private def box27873_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram4_run0 0 0 1 7 (-107547020059175) true).map Grid.toRows)
private def box27873_12_gram4_right : Option (Grid 12) := box27873_12_gram4_rightRows.map Grid.ofRows
private theorem box27873_12_gram4_right_eq : splitChild? row27873Orientation.signs box27873_12_gram4_run0 0 0 1 7 (-107547020059175) true = box27873_12_gram4_right := by decide +kernel

private def box27873_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram4_left.bind (run row27873Orientation.signs 14 0xa062a03232a1a23160212130321032a12130321032a1213032717341))).map Grid.toRows)
private def box27873_12_gram5_run0 : Option (Grid 12) := box27873_12_gram5_run0Rows.map Grid.ofRows
private theorem box27873_12_gram5_run0_eq : (box27873_12_gram4_left.bind (run row27873Orientation.signs 14 0xa062a03232a1a23160212130321032a12130321032a1213032717341)) = box27873_12_gram5_run0 := by decide +kernel

private theorem box27873_12_gram5_run : box27873_12_gram4_left.bind (run row27873Orientation.signs 14 0xa062a03232a1a23160212130321032a12130321032a1213032717341) = box27873_12_gram5_run0 :=
  box27873_12_gram5_run0_eq

def box27873_12_gram5 : Tree 12 := .close 14 0xa062a03232a1a23160212130321032a12130321032a1213032717341
private theorem box27873_12_gram5_checked : box27873_12_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram5_run (by decide +kernel)

private theorem box27873_12_gram6_run : box27873_12_gram4_right.bind (run row27873Orientation.signs 0 0x0) = box27873_12_gram4_right :=
  run_from_zero row27873Orientation.signs 0 box27873_12_gram4_right

private def box27873_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram4_right 0 0 3 4 (120511183076626) false).map Grid.toRows)
private def box27873_12_gram6_left : Option (Grid 12) := box27873_12_gram6_leftRows.map Grid.ofRows
private theorem box27873_12_gram6_left_eq : splitChild? row27873Orientation.signs box27873_12_gram4_right 0 0 3 4 (120511183076626) false = box27873_12_gram6_left := by decide +kernel

private def box27873_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram4_right 0 0 3 4 (120511183076626) true).map Grid.toRows)
private def box27873_12_gram6_right : Option (Grid 12) := box27873_12_gram6_rightRows.map Grid.ofRows
private theorem box27873_12_gram6_right_eq : splitChild? row27873Orientation.signs box27873_12_gram4_right 0 0 3 4 (120511183076626) true = box27873_12_gram6_right := by decide +kernel

private def box27873_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram6_left.bind (run row27873Orientation.signs 15 0xa0626052a2312130321052a6a543a231a03150312130a394327173415341))).map Grid.toRows)
private def box27873_12_gram7_run0 : Option (Grid 12) := box27873_12_gram7_run0Rows.map Grid.ofRows
private theorem box27873_12_gram7_run0_eq : (box27873_12_gram6_left.bind (run row27873Orientation.signs 15 0xa0626052a2312130321052a6a543a231a03150312130a394327173415341)) = box27873_12_gram7_run0 := by decide +kernel

private theorem box27873_12_gram7_run : box27873_12_gram6_left.bind (run row27873Orientation.signs 15 0xa0626052a2312130321052a6a543a231a03150312130a394327173415341) = box27873_12_gram7_run0 :=
  box27873_12_gram7_run0_eq

def box27873_12_gram7 : Tree 12 := .close 15 0xa0626052a2312130321052a6a543a231a03150312130a394327173415341
private theorem box27873_12_gram7_checked : box27873_12_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram7_run (by decide +kernel)

private def box27873_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram6_right.bind (run row27873Orientation.signs 5 0xa394a194217391437341))).map Grid.toRows)
private def box27873_12_gram8_run0 : Option (Grid 12) := box27873_12_gram8_run0Rows.map Grid.ofRows
private theorem box27873_12_gram8_run0_eq : (box27873_12_gram6_right.bind (run row27873Orientation.signs 5 0xa394a194217391437341)) = box27873_12_gram8_run0 := by decide +kernel

private theorem box27873_12_gram8_run : box27873_12_gram6_right.bind (run row27873Orientation.signs 5 0xa394a194217391437341) = box27873_12_gram8_run0 :=
  box27873_12_gram8_run0_eq

private def box27873_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram8_run0 0 0 1 7 (-96997548346189) false).map Grid.toRows)
private def box27873_12_gram8_left : Option (Grid 12) := box27873_12_gram8_leftRows.map Grid.ofRows
private theorem box27873_12_gram8_left_eq : splitChild? row27873Orientation.signs box27873_12_gram8_run0 0 0 1 7 (-96997548346189) false = box27873_12_gram8_left := by decide +kernel

private def box27873_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram8_run0 0 0 1 7 (-96997548346189) true).map Grid.toRows)
private def box27873_12_gram8_right : Option (Grid 12) := box27873_12_gram8_rightRows.map Grid.ofRows
private theorem box27873_12_gram8_right_eq : splitChild? row27873Orientation.signs box27873_12_gram8_run0 0 0 1 7 (-96997548346189) true = box27873_12_gram8_right := by decide +kernel

private def box27873_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram8_left.bind (run row27873Orientation.signs 12 0xa7212130321032a1a2312130321021733271a74173413210))).map Grid.toRows)
private def box27873_12_gram9_run0 : Option (Grid 12) := box27873_12_gram9_run0Rows.map Grid.ofRows
private theorem box27873_12_gram9_run0_eq : (box27873_12_gram8_left.bind (run row27873Orientation.signs 12 0xa7212130321032a1a2312130321021733271a74173413210)) = box27873_12_gram9_run0 := by decide +kernel

private theorem box27873_12_gram9_run : box27873_12_gram8_left.bind (run row27873Orientation.signs 12 0xa7212130321032a1a2312130321021733271a74173413210) = box27873_12_gram9_run0 :=
  box27873_12_gram9_run0_eq

def box27873_12_gram9 : Tree 12 := .close 12 0xa7212130321032a1a2312130321021733271a74173413210
private theorem box27873_12_gram9_checked : box27873_12_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram9_run (by decide +kernel)

private def box27873_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram8_right.bind (run row27873Orientation.signs 11 0xa072a2312130321070312130321021733271a7417341))).map Grid.toRows)
private def box27873_12_gram10_run0 : Option (Grid 12) := box27873_12_gram10_run0Rows.map Grid.ofRows
private theorem box27873_12_gram10_run0_eq : (box27873_12_gram8_right.bind (run row27873Orientation.signs 11 0xa072a2312130321070312130321021733271a7417341)) = box27873_12_gram10_run0 := by decide +kernel

private theorem box27873_12_gram10_run : box27873_12_gram8_right.bind (run row27873Orientation.signs 11 0xa072a2312130321070312130321021733271a7417341) = box27873_12_gram10_run0 :=
  box27873_12_gram10_run0_eq

private def box27873_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram10_run0 0 0 3 4 (128468459269288) false).map Grid.toRows)
private def box27873_12_gram10_left : Option (Grid 12) := box27873_12_gram10_leftRows.map Grid.ofRows
private theorem box27873_12_gram10_left_eq : splitChild? row27873Orientation.signs box27873_12_gram10_run0 0 0 3 4 (128468459269288) false = box27873_12_gram10_left := by decide +kernel

private def box27873_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram10_run0 0 0 3 4 (128468459269288) true).map Grid.toRows)
private def box27873_12_gram10_right : Option (Grid 12) := box27873_12_gram10_rightRows.map Grid.ofRows
private theorem box27873_12_gram10_right_eq : splitChild? row27873Orientation.signs box27873_12_gram10_run0 0 0 3 4 (128468459269288) true = box27873_12_gram10_right := by decide +kernel

private def box27873_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram10_left.bind (run row27873Orientation.signs 18 0xa741a721a740a23021303210a394a194a094a27321739143904332a13271734170414031))).map Grid.toRows)
private def box27873_12_gram11_run0 : Option (Grid 12) := box27873_12_gram11_run0Rows.map Grid.ofRows
private theorem box27873_12_gram11_run0_eq : (box27873_12_gram10_left.bind (run row27873Orientation.signs 18 0xa741a721a740a23021303210a394a194a094a27321739143904332a13271734170414031)) = box27873_12_gram11_run0 := by decide +kernel

private theorem box27873_12_gram11_run : box27873_12_gram10_left.bind (run row27873Orientation.signs 18 0xa741a721a740a23021303210a394a194a094a27321739143904332a13271734170414031) = box27873_12_gram11_run0 :=
  box27873_12_gram11_run0_eq

def box27873_12_gram11 : Tree 12 := .close 18 0xa741a721a740a23021303210a394a194a094a27321739143904332a13271734170414031
private theorem box27873_12_gram11_checked : box27873_12_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram11_run (by decide +kernel)

private def box27873_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram10_right.bind (run row27873Orientation.signs 6 0xa06260a1a031a394a1949143))).map Grid.toRows)
private def box27873_12_gram12_run0 : Option (Grid 12) := box27873_12_gram12_run0Rows.map Grid.ofRows
private theorem box27873_12_gram12_run0_eq : (box27873_12_gram10_right.bind (run row27873Orientation.signs 6 0xa06260a1a031a394a1949143)) = box27873_12_gram12_run0 := by decide +kernel

private theorem box27873_12_gram12_run : box27873_12_gram10_right.bind (run row27873Orientation.signs 6 0xa06260a1a031a394a1949143) = box27873_12_gram12_run0 :=
  box27873_12_gram12_run0_eq

def box27873_12_gram12 : Tree 12 := .close 6 0xa06260a1a031a394a1949143
private theorem box27873_12_gram12_checked : box27873_12_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27873_12_gram12_run (by decide +kernel)

def box27873_12_gram10 : Tree 12 := .split 11 0xa072a2312130321070312130321021733271a7417341 3 4 (128468459269288) box27873_12_gram11 box27873_12_gram12
private theorem box27873_12_gram10_checked : box27873_12_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27873_12_gram10_run box27873_12_gram10_left_eq box27873_12_gram10_right_eq box27873_12_gram11_checked box27873_12_gram12_checked

def box27873_12_gram8 : Tree 12 := .split 5 0xa394a194217391437341 1 7 (-96997548346189) box27873_12_gram9 box27873_12_gram10
private theorem box27873_12_gram8_checked : box27873_12_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27873_12_gram8_run box27873_12_gram8_left_eq box27873_12_gram8_right_eq box27873_12_gram9_checked box27873_12_gram10_checked

def box27873_12_gram6 : Tree 12 := .split 0 0x0 3 4 (120511183076626) box27873_12_gram7 box27873_12_gram8
private theorem box27873_12_gram6_checked : box27873_12_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_12_gram6_run box27873_12_gram6_left_eq box27873_12_gram6_right_eq box27873_12_gram7_checked box27873_12_gram8_checked

def box27873_12_gram4 : Tree 12 := .split 4 0xa394a194a0949143 1 7 (-107547020059175) box27873_12_gram5 box27873_12_gram6
private theorem box27873_12_gram4_checked : box27873_12_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_12_gram4_run box27873_12_gram4_left_eq box27873_12_gram4_right_eq box27873_12_gram5_checked box27873_12_gram6_checked

def box27873_12_gram2 : Tree 12 := .split 1 0x8271 3 4 (104596630691303) box27873_12_gram3 box27873_12_gram4
private theorem box27873_12_gram2_checked : box27873_12_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_12_gram2_run box27873_12_gram2_left_eq box27873_12_gram2_right_eq box27873_12_gram3_checked box27873_12_gram4_checked

private def box27873_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram1_right.bind (run row27873Orientation.signs 1 0xb741))).map Grid.toRows)
private def box27873_12_gram13_run0 : Option (Grid 12) := box27873_12_gram13_run0Rows.map Grid.ofRows
private theorem box27873_12_gram13_run0_eq : (box27873_12_gram1_right.bind (run row27873Orientation.signs 1 0xb741)) = box27873_12_gram13_run0 := by decide +kernel

private theorem box27873_12_gram13_run : box27873_12_gram1_right.bind (run row27873Orientation.signs 1 0xb741) = box27873_12_gram13_run0 :=
  box27873_12_gram13_run0_eq

private def box27873_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram13_run0 0 0 3 4 (104596630691303) false).map Grid.toRows)
private def box27873_12_gram13_left : Option (Grid 12) := box27873_12_gram13_leftRows.map Grid.ofRows
private theorem box27873_12_gram13_left_eq : splitChild? row27873Orientation.signs box27873_12_gram13_run0 0 0 3 4 (104596630691303) false = box27873_12_gram13_left := by decide +kernel

private def box27873_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram13_run0 0 0 3 4 (104596630691303) true).map Grid.toRows)
private def box27873_12_gram13_right : Option (Grid 12) := box27873_12_gram13_rightRows.map Grid.ofRows
private theorem box27873_12_gram13_right_eq : splitChild? row27873Orientation.signs box27873_12_gram13_run0 0 0 3 4 (104596630691303) true = box27873_12_gram13_right := by decide +kernel

private def box27873_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram13_left.bind (run row27873Orientation.signs 32 0xa062a2312150521060ba52a6b06560848493ba43a543b043804398b184b1b341a231a03150314031b4a986b5b394a394a194b65485939153ba439843914364b5439585b49543b34153415431))).map Grid.toRows)
private def box27873_12_gram14_run0 : Option (Grid 12) := box27873_12_gram14_run0Rows.map Grid.ofRows
private theorem box27873_12_gram14_run0_eq : (box27873_12_gram13_left.bind (run row27873Orientation.signs 32 0xa062a2312150521060ba52a6b06560848493ba43a543b043804398b184b1b341a231a03150314031b4a986b5b394a394a194b65485939153ba439843914364b5439585b49543b34153415431)) = box27873_12_gram14_run0 := by decide +kernel

private def box27873_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram14_run0.bind (run row27873Orientation.signs 6 0xa062a2312150521060ba52a6))).map Grid.toRows)
private def box27873_12_gram14_run32 : Option (Grid 12) := box27873_12_gram14_run32Rows.map Grid.ofRows
private theorem box27873_12_gram14_run32_eq : (box27873_12_gram14_run0.bind (run row27873Orientation.signs 6 0xa062a2312150521060ba52a6)) = box27873_12_gram14_run32 := by decide +kernel

private theorem box27873_12_gram14_run : box27873_12_gram13_left.bind (run row27873Orientation.signs 38 0xa062a2312150521060ba52a6b06560848493ba43a543b043804398b184b1b341a231a03150314031b4a986b5b394a394a194b65485939153ba439843914364b5439585b49543b34153415431) = box27873_12_gram14_run32 :=
  run_from_eq row27873Orientation.signs 32 6 0xa062a2312150521060ba52a6b06560848493ba43a543b043804398b184b1b341a231a03150314031b4a986b5b394a394a194b65485939153ba439843914364b5439585b49543b34153415431 box27873_12_gram14_run0_eq (box27873_12_gram14_run32_eq)

def box27873_12_gram14 : Tree 12 := .close 38 0xa062a2312150521060ba52a6b06560848493ba43a543b043804398b184b1b341a231a03150314031b4a986b5b394a394a194b65485939153ba439843914364b5439585b49543b34153415431
private theorem box27873_12_gram14_checked : box27873_12_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram14_run (by decide +kernel)

private def box27873_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram13_right.bind (run row27873Orientation.signs 16 0x75b4b78171b470b4b78171b4b78171b4b781b481a231a394a1949143b0434031))).map Grid.toRows)
private def box27873_12_gram15_run0 : Option (Grid 12) := box27873_12_gram15_run0Rows.map Grid.ofRows
private theorem box27873_12_gram15_run0_eq : (box27873_12_gram13_right.bind (run row27873Orientation.signs 16 0x75b4b78171b470b4b78171b4b78171b4b781b481a231a394a1949143b0434031)) = box27873_12_gram15_run0 := by decide +kernel

private theorem box27873_12_gram15_run : box27873_12_gram13_right.bind (run row27873Orientation.signs 16 0x75b4b78171b470b4b78171b4b78171b4b781b481a231a394a1949143b0434031) = box27873_12_gram15_run0 :=
  box27873_12_gram15_run0_eq

private def box27873_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram15_run0 0 0 1 7 (-65382105493139) false).map Grid.toRows)
private def box27873_12_gram15_left : Option (Grid 12) := box27873_12_gram15_leftRows.map Grid.ofRows
private theorem box27873_12_gram15_left_eq : splitChild? row27873Orientation.signs box27873_12_gram15_run0 0 0 1 7 (-65382105493139) false = box27873_12_gram15_left := by decide +kernel

private def box27873_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram15_run0 0 0 1 7 (-65382105493139) true).map Grid.toRows)
private def box27873_12_gram15_right : Option (Grid 12) := box27873_12_gram15_rightRows.map Grid.ofRows
private theorem box27873_12_gram15_right_eq : splitChild? row27873Orientation.signs box27873_12_gram15_run0 0 0 1 7 (-65382105493139) true = box27873_12_gram15_right := by decide +kernel

private theorem box27873_12_gram16_run : box27873_12_gram15_left.bind (run row27873Orientation.signs 0 0x0) = box27873_12_gram15_left :=
  run_from_zero row27873Orientation.signs 0 box27873_12_gram15_left

private def box27873_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram15_left 0 0 3 4 (120511183076626) false).map Grid.toRows)
private def box27873_12_gram16_left : Option (Grid 12) := box27873_12_gram16_leftRows.map Grid.ofRows
private theorem box27873_12_gram16_left_eq : splitChild? row27873Orientation.signs box27873_12_gram15_left 0 0 3 4 (120511183076626) false = box27873_12_gram16_left := by decide +kernel

private def box27873_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram15_left 0 0 3 4 (120511183076626) true).map Grid.toRows)
private def box27873_12_gram16_right : Option (Grid 12) := box27873_12_gram16_rightRows.map Grid.ofRows
private theorem box27873_12_gram16_right_eq : splitChild? row27873Orientation.signs box27873_12_gram15_left 0 0 3 4 (120511183076626) true = box27873_12_gram16_right := by decide +kernel

private def box27873_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram16_left.bind (run row27873Orientation.signs 32 0xa0626052a23152a0213032a5a253a06252a6a25352a660b4a25352a664b5a253b043b48152a68193a54398b160a1a531a231a0315031a394a194b084b654984391438043b341534154314031))).map Grid.toRows)
private def box27873_12_gram17_run0 : Option (Grid 12) := box27873_12_gram17_run0Rows.map Grid.ofRows
private theorem box27873_12_gram17_run0_eq : (box27873_12_gram16_left.bind (run row27873Orientation.signs 32 0xa0626052a23152a0213032a5a253a06252a6a25352a660b4a25352a664b5a253b043b48152a68193a54398b160a1a531a231a0315031a394a194b084b654984391438043b341534154314031)) = box27873_12_gram17_run0 := by decide +kernel

private def box27873_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram17_run0.bind (run row27873Orientation.signs 6 0xa0626052a23152a0213032a5))).map Grid.toRows)
private def box27873_12_gram17_run32 : Option (Grid 12) := box27873_12_gram17_run32Rows.map Grid.ofRows
private theorem box27873_12_gram17_run32_eq : (box27873_12_gram17_run0.bind (run row27873Orientation.signs 6 0xa0626052a23152a0213032a5)) = box27873_12_gram17_run32 := by decide +kernel

private theorem box27873_12_gram17_run : box27873_12_gram16_left.bind (run row27873Orientation.signs 38 0xa0626052a23152a0213032a5a253a06252a6a25352a660b4a25352a664b5a253b043b48152a68193a54398b160a1a531a231a0315031a394a194b084b654984391438043b341534154314031) = box27873_12_gram17_run32 :=
  run_from_eq row27873Orientation.signs 32 6 0xa0626052a23152a0213032a5a253a06252a6a25352a660b4a25352a664b5a253b043b48152a68193a54398b160a1a531a231a0315031a394a194b084b654984391438043b341534154314031 box27873_12_gram17_run0_eq (box27873_12_gram17_run32_eq)

def box27873_12_gram17 : Tree 12 := .close 38 0xa0626052a23152a0213032a5a253a06252a6a25352a660b4a25352a664b5a253b043b48152a68193a54398b160a1a531a231a0315031a394a194b084b654984391438043b341534154314031
private theorem box27873_12_gram17_checked : box27873_12_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram17_run (by decide +kernel)

private def box27873_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram16_right.bind (run row27873Orientation.signs 10 0x10a3a0727091a741a231a394a194914370414031))).map Grid.toRows)
private def box27873_12_gram18_run0 : Option (Grid 12) := box27873_12_gram18_run0Rows.map Grid.ofRows
private theorem box27873_12_gram18_run0_eq : (box27873_12_gram16_right.bind (run row27873Orientation.signs 10 0x10a3a0727091a741a231a394a194914370414031)) = box27873_12_gram18_run0 := by decide +kernel

private theorem box27873_12_gram18_run : box27873_12_gram16_right.bind (run row27873Orientation.signs 10 0x10a3a0727091a741a231a394a194914370414031) = box27873_12_gram18_run0 :=
  box27873_12_gram18_run0_eq

def box27873_12_gram18 : Tree 12 := .close 10 0x10a3a0727091a741a231a394a194914370414031
private theorem box27873_12_gram18_checked : box27873_12_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box27873_12_gram18_run (by decide +kernel)

def box27873_12_gram16 : Tree 12 := .split 0 0x0 3 4 (120511183076626) box27873_12_gram17 box27873_12_gram18
private theorem box27873_12_gram16_checked : box27873_12_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box27873_12_gram16_run box27873_12_gram16_left_eq box27873_12_gram16_right_eq box27873_12_gram17_checked box27873_12_gram18_checked

private def box27873_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram15_right.bind (run row27873Orientation.signs 18 0x40a990a4a0727051a2319031913071b470b490a4a1949174a072b4717051b741a7417541))).map Grid.toRows)
private def box27873_12_gram19_run0 : Option (Grid 12) := box27873_12_gram19_run0Rows.map Grid.ofRows
private theorem box27873_12_gram19_run0_eq : (box27873_12_gram15_right.bind (run row27873Orientation.signs 18 0x40a990a4a0727051a2319031913071b470b490a4a1949174a072b4717051b741a7417541)) = box27873_12_gram19_run0 := by decide +kernel

private theorem box27873_12_gram19_run : box27873_12_gram15_right.bind (run row27873Orientation.signs 18 0x40a990a4a0727051a2319031913071b470b490a4a1949174a072b4717051b741a7417541) = box27873_12_gram19_run0 :=
  box27873_12_gram19_run0_eq

def box27873_12_gram19 : Tree 12 := .close 18 0x40a990a4a0727051a2319031913071b470b490a4a1949174a072b4717051b741a7417541
private theorem box27873_12_gram19_checked : box27873_12_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27873_12_gram19_run (by decide +kernel)

def box27873_12_gram15 : Tree 12 := .split 16 0x75b4b78171b470b4b78171b4b78171b4b781b481a231a394a1949143b0434031 1 7 (-65382105493139) box27873_12_gram16 box27873_12_gram19
private theorem box27873_12_gram15_checked : box27873_12_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27873_12_gram15_run box27873_12_gram15_left_eq box27873_12_gram15_right_eq box27873_12_gram16_checked box27873_12_gram19_checked

def box27873_12_gram13 : Tree 12 := .split 1 0xb741 3 4 (104596630691303) box27873_12_gram14 box27873_12_gram15
private theorem box27873_12_gram13_checked : box27873_12_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_12_gram13_run box27873_12_gram13_left_eq box27873_12_gram13_right_eq box27873_12_gram14_checked box27873_12_gram15_checked

def box27873_12_gram1 : Tree 12 := .split 4 0x5043b341b0415431 1 7 (-86448076633202) box27873_12_gram2 box27873_12_gram13
private theorem box27873_12_gram1_checked : box27873_12_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_12_gram1_run box27873_12_gram1_left_eq box27873_12_gram1_right_eq box27873_12_gram2_checked box27873_12_gram13_checked

private theorem box27873_12_gram20_run : box27873_12_gram0_right.bind (run row27873Orientation.signs 0 0x0) = box27873_12_gram0_right :=
  run_from_zero row27873Orientation.signs 0 box27873_12_gram0_right

private def box27873_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram0_right 0 0 1 7 (-86448076633202) false).map Grid.toRows)
private def box27873_12_gram20_left : Option (Grid 12) := box27873_12_gram20_leftRows.map Grid.ofRows
private theorem box27873_12_gram20_left_eq : splitChild? row27873Orientation.signs box27873_12_gram0_right 0 0 1 7 (-86448076633202) false = box27873_12_gram20_left := by decide +kernel

private def box27873_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram0_right 0 0 1 7 (-86448076633202) true).map Grid.toRows)
private def box27873_12_gram20_right : Option (Grid 12) := box27873_12_gram20_rightRows.map Grid.ofRows
private theorem box27873_12_gram20_right_eq : splitChild? row27873Orientation.signs box27873_12_gram0_right 0 0 1 7 (-86448076633202) true = box27873_12_gram20_right := by decide +kernel

private theorem box27873_12_gram21_run : box27873_12_gram20_left.bind (run row27873Orientation.signs 0 0x0) = box27873_12_gram20_left :=
  run_from_zero row27873Orientation.signs 0 box27873_12_gram20_left

private def box27873_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram20_left 0 0 3 4 (168254840232597) false).map Grid.toRows)
private def box27873_12_gram21_left : Option (Grid 12) := box27873_12_gram21_leftRows.map Grid.ofRows
private theorem box27873_12_gram21_left_eq : splitChild? row27873Orientation.signs box27873_12_gram20_left 0 0 3 4 (168254840232597) false = box27873_12_gram21_left := by decide +kernel

private def box27873_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram20_left 0 0 3 4 (168254840232597) true).map Grid.toRows)
private def box27873_12_gram21_right : Option (Grid 12) := box27873_12_gram21_rightRows.map Grid.ofRows
private theorem box27873_12_gram21_right_eq : splitChild? row27873Orientation.signs box27873_12_gram20_left 0 0 3 4 (168254840232597) true = box27873_12_gram21_right := by decide +kernel

private def box27873_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram21_left.bind (run row27873Orientation.signs 5 0xa1949140a39491434031))).map Grid.toRows)
private def box27873_12_gram22_run0 : Option (Grid 12) := box27873_12_gram22_run0Rows.map Grid.ofRows
private theorem box27873_12_gram22_run0_eq : (box27873_12_gram21_left.bind (run row27873Orientation.signs 5 0xa1949140a39491434031)) = box27873_12_gram22_run0 := by decide +kernel

private theorem box27873_12_gram22_run : box27873_12_gram21_left.bind (run row27873Orientation.signs 5 0xa1949140a39491434031) = box27873_12_gram22_run0 :=
  box27873_12_gram22_run0_eq

private def box27873_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram22_run0 0 0 1 7 (-107547020059175) false).map Grid.toRows)
private def box27873_12_gram22_left : Option (Grid 12) := box27873_12_gram22_leftRows.map Grid.ofRows
private theorem box27873_12_gram22_left_eq : splitChild? row27873Orientation.signs box27873_12_gram22_run0 0 0 1 7 (-107547020059175) false = box27873_12_gram22_left := by decide +kernel

private def box27873_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram22_run0 0 0 1 7 (-107547020059175) true).map Grid.toRows)
private def box27873_12_gram22_right : Option (Grid 12) := box27873_12_gram22_rightRows.map Grid.ofRows
private theorem box27873_12_gram22_right_eq : splitChild? row27873Orientation.signs box27873_12_gram22_run0 0 0 1 7 (-107547020059175) true = box27873_12_gram22_right := by decide +kernel

private def box27873_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram22_left.bind (run row27873Orientation.signs 12 0xa062a231a03160212130321032a12130321032a121303271))).map Grid.toRows)
private def box27873_12_gram23_run0 : Option (Grid 12) := box27873_12_gram23_run0Rows.map Grid.ofRows
private theorem box27873_12_gram23_run0_eq : (box27873_12_gram22_left.bind (run row27873Orientation.signs 12 0xa062a231a03160212130321032a12130321032a121303271)) = box27873_12_gram23_run0 := by decide +kernel

private theorem box27873_12_gram23_run : box27873_12_gram22_left.bind (run row27873Orientation.signs 12 0xa062a231a03160212130321032a12130321032a121303271) = box27873_12_gram23_run0 :=
  box27873_12_gram23_run0_eq

def box27873_12_gram23 : Tree 12 := .close 12 0xa062a231a03160212130321032a12130321032a121303271
private theorem box27873_12_gram23_checked : box27873_12_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram23_run (by decide +kernel)

private theorem box27873_12_gram24_run : box27873_12_gram22_right.bind (run row27873Orientation.signs 0 0x0) = box27873_12_gram22_right :=
  run_from_zero row27873Orientation.signs 0 box27873_12_gram22_right

private def box27873_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram22_right 0 0 3 4 (152340287847273) false).map Grid.toRows)
private def box27873_12_gram24_left : Option (Grid 12) := box27873_12_gram24_leftRows.map Grid.ofRows
private theorem box27873_12_gram24_left_eq : splitChild? row27873Orientation.signs box27873_12_gram22_right 0 0 3 4 (152340287847273) false = box27873_12_gram24_left := by decide +kernel

private def box27873_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram22_right 0 0 3 4 (152340287847273) true).map Grid.toRows)
private def box27873_12_gram24_right : Option (Grid 12) := box27873_12_gram24_rightRows.map Grid.ofRows
private theorem box27873_12_gram24_right_eq : splitChild? row27873Orientation.signs box27873_12_gram22_right 0 0 3 4 (152340287847273) true = box27873_12_gram24_right := by decide +kernel

private def box27873_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram24_left.bind (run row27873Orientation.signs 6 0xa394a194a843914373414031))).map Grid.toRows)
private def box27873_12_gram25_run0 : Option (Grid 12) := box27873_12_gram25_run0Rows.map Grid.ofRows
private theorem box27873_12_gram25_run0_eq : (box27873_12_gram24_left.bind (run row27873Orientation.signs 6 0xa394a194a843914373414031)) = box27873_12_gram25_run0 := by decide +kernel

private theorem box27873_12_gram25_run : box27873_12_gram24_left.bind (run row27873Orientation.signs 6 0xa394a194a843914373414031) = box27873_12_gram25_run0 :=
  box27873_12_gram25_run0_eq

private def box27873_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram25_run0 0 0 1 7 (-96997548346189) false).map Grid.toRows)
private def box27873_12_gram25_left : Option (Grid 12) := box27873_12_gram25_leftRows.map Grid.ofRows
private theorem box27873_12_gram25_left_eq : splitChild? row27873Orientation.signs box27873_12_gram25_run0 0 0 1 7 (-96997548346189) false = box27873_12_gram25_left := by decide +kernel

private def box27873_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram25_run0 0 0 1 7 (-96997548346189) true).map Grid.toRows)
private def box27873_12_gram25_right : Option (Grid 12) := box27873_12_gram25_rightRows.map Grid.ofRows
private theorem box27873_12_gram25_right_eq : splitChild? row27873Orientation.signs box27873_12_gram25_run0 0 0 1 7 (-96997548346189) true = box27873_12_gram25_right := by decide +kernel

private def box27873_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram25_left.bind (run row27873Orientation.signs 13 0xa273321021733210217332102173a231703132102173a7417341))).map Grid.toRows)
private def box27873_12_gram26_run0 : Option (Grid 12) := box27873_12_gram26_run0Rows.map Grid.ofRows
private theorem box27873_12_gram26_run0_eq : (box27873_12_gram25_left.bind (run row27873Orientation.signs 13 0xa273321021733210217332102173a231703132102173a7417341)) = box27873_12_gram26_run0 := by decide +kernel

private theorem box27873_12_gram26_run : box27873_12_gram25_left.bind (run row27873Orientation.signs 13 0xa273321021733210217332102173a231703132102173a7417341) = box27873_12_gram26_run0 :=
  box27873_12_gram26_run0_eq

private def box27873_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram26_run0 0 0 3 4 (144383011654611) false).map Grid.toRows)
private def box27873_12_gram26_left : Option (Grid 12) := box27873_12_gram26_leftRows.map Grid.ofRows
private theorem box27873_12_gram26_left_eq : splitChild? row27873Orientation.signs box27873_12_gram26_run0 0 0 3 4 (144383011654611) false = box27873_12_gram26_left := by decide +kernel

private def box27873_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram26_run0 0 0 3 4 (144383011654611) true).map Grid.toRows)
private def box27873_12_gram26_right : Option (Grid 12) := box27873_12_gram26_rightRows.map Grid.ofRows
private theorem box27873_12_gram26_right_eq : splitChild? row27873Orientation.signs box27873_12_gram26_run0 0 0 3 4 (144383011654611) true = box27873_12_gram26_right := by decide +kernel

private def box27873_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram26_left.bind (run row27873Orientation.signs 6 0x40a990a49043a07270414031))).map Grid.toRows)
private def box27873_12_gram27_run0 : Option (Grid 12) := box27873_12_gram27_run0Rows.map Grid.ofRows
private theorem box27873_12_gram27_run0_eq : (box27873_12_gram26_left.bind (run row27873Orientation.signs 6 0x40a990a49043a07270414031)) = box27873_12_gram27_run0 := by decide +kernel

private theorem box27873_12_gram27_run : box27873_12_gram26_left.bind (run row27873Orientation.signs 6 0x40a990a49043a07270414031) = box27873_12_gram27_run0 :=
  box27873_12_gram27_run0_eq

def box27873_12_gram27 : Tree 12 := .close 6 0x40a990a49043a07270414031
private theorem box27873_12_gram27_checked : box27873_12_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram27_run (by decide +kernel)

private def box27873_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram26_right.bind (run row27873Orientation.signs 5 0xa0949043a07270414031))).map Grid.toRows)
private def box27873_12_gram28_run0 : Option (Grid 12) := box27873_12_gram28_run0Rows.map Grid.ofRows
private theorem box27873_12_gram28_run0_eq : (box27873_12_gram26_right.bind (run row27873Orientation.signs 5 0xa0949043a07270414031)) = box27873_12_gram28_run0 := by decide +kernel

private theorem box27873_12_gram28_run : box27873_12_gram26_right.bind (run row27873Orientation.signs 5 0xa0949043a07270414031) = box27873_12_gram28_run0 :=
  box27873_12_gram28_run0_eq

def box27873_12_gram28 : Tree 12 := .close 5 0xa0949043a07270414031
private theorem box27873_12_gram28_checked : box27873_12_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27873_12_gram28_run (by decide +kernel)

def box27873_12_gram26 : Tree 12 := .split 13 0xa273321021733210217332102173a231703132102173a7417341 3 4 (144383011654611) box27873_12_gram27 box27873_12_gram28
private theorem box27873_12_gram26_checked : box27873_12_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27873_12_gram26_run box27873_12_gram26_left_eq box27873_12_gram26_right_eq box27873_12_gram27_checked box27873_12_gram28_checked

private def box27873_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram25_right.bind (run row27873Orientation.signs 6 0x913090a4a072a281a7417031))).map Grid.toRows)
private def box27873_12_gram29_run0 : Option (Grid 12) := box27873_12_gram29_run0Rows.map Grid.ofRows
private theorem box27873_12_gram29_run0_eq : (box27873_12_gram25_right.bind (run row27873Orientation.signs 6 0x913090a4a072a281a7417031)) = box27873_12_gram29_run0 := by decide +kernel

private theorem box27873_12_gram29_run : box27873_12_gram25_right.bind (run row27873Orientation.signs 6 0x913090a4a072a281a7417031) = box27873_12_gram29_run0 :=
  box27873_12_gram29_run0_eq

def box27873_12_gram29 : Tree 12 := .close 6 0x913090a4a072a281a7417031
private theorem box27873_12_gram29_checked : box27873_12_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27873_12_gram29_run (by decide +kernel)

def box27873_12_gram25 : Tree 12 := .split 6 0xa394a194a843914373414031 1 7 (-96997548346189) box27873_12_gram26 box27873_12_gram29
private theorem box27873_12_gram25_checked : box27873_12_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27873_12_gram25_run box27873_12_gram25_left_eq box27873_12_gram25_right_eq box27873_12_gram26_checked box27873_12_gram29_checked

private def box27873_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram24_right.bind (run row27873Orientation.signs 14 0x9431913090a4a0727041a731a2317031a394a1949143904373414031))).map Grid.toRows)
private def box27873_12_gram30_run0 : Option (Grid 12) := box27873_12_gram30_run0Rows.map Grid.ofRows
private theorem box27873_12_gram30_run0_eq : (box27873_12_gram24_right.bind (run row27873Orientation.signs 14 0x9431913090a4a0727041a731a2317031a394a1949143904373414031)) = box27873_12_gram30_run0 := by decide +kernel

private theorem box27873_12_gram30_run : box27873_12_gram24_right.bind (run row27873Orientation.signs 14 0x9431913090a4a0727041a731a2317031a394a1949143904373414031) = box27873_12_gram30_run0 :=
  box27873_12_gram30_run0_eq

def box27873_12_gram30 : Tree 12 := .close 14 0x9431913090a4a0727041a731a2317031a394a1949143904373414031
private theorem box27873_12_gram30_checked : box27873_12_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box27873_12_gram30_run (by decide +kernel)

def box27873_12_gram24 : Tree 12 := .split 0 0x0 3 4 (152340287847273) box27873_12_gram25 box27873_12_gram30
private theorem box27873_12_gram24_checked : box27873_12_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box27873_12_gram24_run box27873_12_gram24_left_eq box27873_12_gram24_right_eq box27873_12_gram25_checked box27873_12_gram30_checked

def box27873_12_gram22 : Tree 12 := .split 5 0xa1949140a39491434031 1 7 (-107547020059175) box27873_12_gram23 box27873_12_gram24
private theorem box27873_12_gram22_checked : box27873_12_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box27873_12_gram22_run box27873_12_gram22_left_eq box27873_12_gram22_right_eq box27873_12_gram23_checked box27873_12_gram24_checked

private def box27873_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram21_right.bind (run row27873Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27873_12_gram31_run0 : Option (Grid 12) := box27873_12_gram31_run0Rows.map Grid.ofRows
private theorem box27873_12_gram31_run0_eq : (box27873_12_gram21_right.bind (run row27873Orientation.signs 1 0x4183)) = box27873_12_gram31_run0 := by decide +kernel

private theorem box27873_12_gram31_run : box27873_12_gram21_right.bind (run row27873Orientation.signs 1 0x4183) = box27873_12_gram31_run0 :=
  box27873_12_gram31_run0_eq

def box27873_12_gram31 : Tree 12 := .close 1 0x4183
private theorem box27873_12_gram31_checked : box27873_12_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27873_12_gram31_run (by decide +kernel)

def box27873_12_gram21 : Tree 12 := .split 0 0x0 3 4 (168254840232597) box27873_12_gram22 box27873_12_gram31
private theorem box27873_12_gram21_checked : box27873_12_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box27873_12_gram21_run box27873_12_gram21_left_eq box27873_12_gram21_right_eq box27873_12_gram22_checked box27873_12_gram31_checked

private def box27873_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram20_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_12_gram32_run0 : Option (Grid 12) := box27873_12_gram32_run0Rows.map Grid.ofRows
private theorem box27873_12_gram32_run0_eq : (box27873_12_gram20_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_12_gram32_run0 := by decide +kernel

private theorem box27873_12_gram32_run : box27873_12_gram20_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_12_gram32_run0 :=
  box27873_12_gram32_run0_eq

private def box27873_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram32_run0 0 0 3 4 (168254840232597) false).map Grid.toRows)
private def box27873_12_gram32_left : Option (Grid 12) := box27873_12_gram32_leftRows.map Grid.ofRows
private theorem box27873_12_gram32_left_eq : splitChild? row27873Orientation.signs box27873_12_gram32_run0 0 0 3 4 (168254840232597) false = box27873_12_gram32_left := by decide +kernel

private def box27873_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_12_gram32_run0 0 0 3 4 (168254840232597) true).map Grid.toRows)
private def box27873_12_gram32_right : Option (Grid 12) := box27873_12_gram32_rightRows.map Grid.ofRows
private theorem box27873_12_gram32_right_eq : splitChild? row27873Orientation.signs box27873_12_gram32_run0 0 0 3 4 (168254840232597) true = box27873_12_gram32_right := by decide +kernel

private def box27873_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram32_left.bind (run row27873Orientation.signs 23 0xa0944093a07270919031913090a47094a0727091a28197a47094a843a8718271a7419031a394a194719491434031))).map Grid.toRows)
private def box27873_12_gram33_run0 : Option (Grid 12) := box27873_12_gram33_run0Rows.map Grid.ofRows
private theorem box27873_12_gram33_run0_eq : (box27873_12_gram32_left.bind (run row27873Orientation.signs 23 0xa0944093a07270919031913090a47094a0727091a28197a47094a843a8718271a7419031a394a194719491434031)) = box27873_12_gram33_run0 := by decide +kernel

private theorem box27873_12_gram33_run : box27873_12_gram32_left.bind (run row27873Orientation.signs 23 0xa0944093a07270919031913090a47094a0727091a28197a47094a843a8718271a7419031a394a194719491434031) = box27873_12_gram33_run0 :=
  box27873_12_gram33_run0_eq

def box27873_12_gram33 : Tree 12 := .close 23 0xa0944093a07270919031913090a47094a0727091a28197a47094a843a8718271a7419031a394a194719491434031
private theorem box27873_12_gram33_checked : box27873_12_gram33.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box27873_12_gram33_run (by decide +kernel)

private def box27873_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_12_gram32_right.bind (run row27873Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27873_12_gram34_run0 : Option (Grid 12) := box27873_12_gram34_run0Rows.map Grid.ofRows
private theorem box27873_12_gram34_run0_eq : (box27873_12_gram32_right.bind (run row27873Orientation.signs 1 0x4183)) = box27873_12_gram34_run0 := by decide +kernel

private theorem box27873_12_gram34_run : box27873_12_gram32_right.bind (run row27873Orientation.signs 1 0x4183) = box27873_12_gram34_run0 :=
  box27873_12_gram34_run0_eq

def box27873_12_gram34 : Tree 12 := .close 1 0x4183
private theorem box27873_12_gram34_checked : box27873_12_gram34.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box27873_12_gram34_run (by decide +kernel)

def box27873_12_gram32 : Tree 12 := .split 1 0x9174 3 4 (168254840232597) box27873_12_gram33 box27873_12_gram34
private theorem box27873_12_gram32_checked : box27873_12_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box27873_12_gram32_run box27873_12_gram32_left_eq box27873_12_gram32_right_eq box27873_12_gram33_checked box27873_12_gram34_checked

def box27873_12_gram20 : Tree 12 := .split 0 0x0 1 7 (-86448076633202) box27873_12_gram21 box27873_12_gram32
private theorem box27873_12_gram20_checked : box27873_12_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_12_gram20_run box27873_12_gram20_left_eq box27873_12_gram20_right_eq box27873_12_gram21_checked box27873_12_gram32_checked

def box27873_12_gram0 : Tree 12 := .split 24 0x3210b3847184a87454b1435121303210b18484b12130321081b4b18484b154b121303210b18484b1b481a04121303210 3 4 (136425735461950) box27873_12_gram1 box27873_12_gram20
private theorem box27873_12_gram0_checked : box27873_12_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_12_start = true :=
  Tree.checkToFrom_split_eq box27873_12_gram0_run box27873_12_gram0_left_eq box27873_12_gram0_right_eq box27873_12_gram1_checked box27873_12_gram20_checked

def box27873_12 : CoherenceTree 12 := .box box27873_12_gram0

theorem box27873_12_checked : box27873_12.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27873_12_gram0)
    box27873_12_start_eq box27873_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
