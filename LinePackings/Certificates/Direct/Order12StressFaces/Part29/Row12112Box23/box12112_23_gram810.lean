module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram590_right.bind (run row12112Orientation.signs 12 0x321021303210728321303210213032104253658282312130))).map Grid.toRows)
private def box12112_23_gram810_run0 : Option (Grid 12) := box12112_23_gram810_run0Rows.map Grid.ofRows
private theorem box12112_23_gram810_run0_eq : (box12112_23_gram590_right.bind (run row12112Orientation.signs 12 0x321021303210728321303210213032104253658282312130)) = box12112_23_gram810_run0 := by decide +kernel

private theorem box12112_23_gram810_run : box12112_23_gram590_right.bind (run row12112Orientation.signs 12 0x321021303210728321303210213032104253658282312130) = box12112_23_gram810_run0 :=
  box12112_23_gram810_run0_eq

private def box12112_23_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram810_run0 0 0 3 6 (66186997918968) false).map Grid.toRows)
private def box12112_23_gram810_left : Option (Grid 12) := box12112_23_gram810_leftRows.map Grid.ofRows
private theorem box12112_23_gram810_left_eq : splitChild? row12112Orientation.signs box12112_23_gram810_run0 0 0 3 6 (66186997918968) false = box12112_23_gram810_left := by decide +kernel

private def box12112_23_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram810_run0 0 0 3 6 (66186997918968) true).map Grid.toRows)
private def box12112_23_gram810_right : Option (Grid 12) := box12112_23_gram810_rightRows.map Grid.ofRows
private theorem box12112_23_gram810_right_eq : splitChild? row12112Orientation.signs box12112_23_gram810_run0 0 0 3 6 (66186997918968) true = box12112_23_gram810_right := by decide +kernel

private def box12112_23_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram810_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_23_gram811_run0 : Option (Grid 12) := box12112_23_gram811_run0Rows.map Grid.ofRows
private theorem box12112_23_gram811_run0_eq : (box12112_23_gram810_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_23_gram811_run0 := by decide +kernel

private theorem box12112_23_gram811_run : box12112_23_gram810_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_23_gram811_run0 :=
  box12112_23_gram811_run0_eq

private def box12112_23_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram811_run0 0 0 3 6 (42514645235178) false).map Grid.toRows)
private def box12112_23_gram811_left : Option (Grid 12) := box12112_23_gram811_leftRows.map Grid.ofRows
private theorem box12112_23_gram811_left_eq : splitChild? row12112Orientation.signs box12112_23_gram811_run0 0 0 3 6 (42514645235178) false = box12112_23_gram811_left := by decide +kernel

private def box12112_23_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram811_run0 0 0 3 6 (42514645235178) true).map Grid.toRows)
private def box12112_23_gram811_right : Option (Grid 12) := box12112_23_gram811_rightRows.map Grid.ofRows
private theorem box12112_23_gram811_right_eq : splitChild? row12112Orientation.signs box12112_23_gram811_run0 0 0 3 6 (42514645235178) true = box12112_23_gram811_right := by decide +kernel

private def box12112_23_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram811_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_23_gram812_run0 : Option (Grid 12) := box12112_23_gram812_run0Rows.map Grid.ofRows
private theorem box12112_23_gram812_run0_eq : (box12112_23_gram811_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_23_gram812_run0 := by decide +kernel

private theorem box12112_23_gram812_run : box12112_23_gram811_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_23_gram812_run0 :=
  box12112_23_gram812_run0_eq

private def box12112_23_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram812_run0 0 0 2 8 (-134157996564407) false).map Grid.toRows)
private def box12112_23_gram812_left : Option (Grid 12) := box12112_23_gram812_leftRows.map Grid.ofRows
private theorem box12112_23_gram812_left_eq : splitChild? row12112Orientation.signs box12112_23_gram812_run0 0 0 2 8 (-134157996564407) false = box12112_23_gram812_left := by decide +kernel

private def box12112_23_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram812_run0 0 0 2 8 (-134157996564407) true).map Grid.toRows)
private def box12112_23_gram812_right : Option (Grid 12) := box12112_23_gram812_rightRows.map Grid.ofRows
private theorem box12112_23_gram812_right_eq : splitChild? row12112Orientation.signs box12112_23_gram812_run0 0 0 2 8 (-134157996564407) true = box12112_23_gram812_right := by decide +kernel

private def box12112_23_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram812_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram813_run0 : Option (Grid 12) := box12112_23_gram813_run0Rows.map Grid.ofRows
private theorem box12112_23_gram813_run0_eq : (box12112_23_gram812_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram813_run0 := by decide +kernel

private theorem box12112_23_gram813_run : box12112_23_gram812_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram813_run0 :=
  box12112_23_gram813_run0_eq

def box12112_23_gram813 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram813_checked : box12112_23_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram812_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram813_run (by decide +kernel)

private def box12112_23_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram812_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_23_gram814_run0 : Option (Grid 12) := box12112_23_gram814_run0Rows.map Grid.ofRows
private theorem box12112_23_gram814_run0_eq : (box12112_23_gram812_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_23_gram814_run0 := by decide +kernel

private theorem box12112_23_gram814_run : box12112_23_gram812_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_23_gram814_run0 :=
  box12112_23_gram814_run0_eq

private def box12112_23_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram814_run0 0 0 2 3 (92290985727314) false).map Grid.toRows)
private def box12112_23_gram814_left : Option (Grid 12) := box12112_23_gram814_leftRows.map Grid.ofRows
private theorem box12112_23_gram814_left_eq : splitChild? row12112Orientation.signs box12112_23_gram814_run0 0 0 2 3 (92290985727314) false = box12112_23_gram814_left := by decide +kernel

private def box12112_23_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram814_run0 0 0 2 3 (92290985727314) true).map Grid.toRows)
private def box12112_23_gram814_right : Option (Grid 12) := box12112_23_gram814_rightRows.map Grid.ofRows
private theorem box12112_23_gram814_right_eq : splitChild? row12112Orientation.signs box12112_23_gram814_run0 0 0 2 3 (92290985727314) true = box12112_23_gram814_right := by decide +kernel

private def box12112_23_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram814_left.bind (run row12112Orientation.signs 18 0x632161946430403143214210439140319382439192717283918393628132603292712130))).map Grid.toRows)
private def box12112_23_gram815_run0 : Option (Grid 12) := box12112_23_gram815_run0Rows.map Grid.ofRows
private theorem box12112_23_gram815_run0_eq : (box12112_23_gram814_left.bind (run row12112Orientation.signs 18 0x632161946430403143214210439140319382439192717283918393628132603292712130)) = box12112_23_gram815_run0 := by decide +kernel

private theorem box12112_23_gram815_run : box12112_23_gram814_left.bind (run row12112Orientation.signs 18 0x632161946430403143214210439140319382439192717283918393628132603292712130) = box12112_23_gram815_run0 :=
  box12112_23_gram815_run0_eq

def box12112_23_gram815 : Tree 12 := .close 18 0x632161946430403143214210439140319382439192717283918393628132603292712130
private theorem box12112_23_gram815_checked : box12112_23_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram814_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram815_run (by decide +kernel)

private def box12112_23_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram814_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram816_run0 : Option (Grid 12) := box12112_23_gram816_run0Rows.map Grid.ofRows
private theorem box12112_23_gram816_run0_eq : (box12112_23_gram814_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram816_run0 := by decide +kernel

private theorem box12112_23_gram816_run : box12112_23_gram814_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram816_run0 :=
  box12112_23_gram816_run0_eq

def box12112_23_gram816 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram816_checked : box12112_23_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram814_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram816_run (by decide +kernel)

def box12112_23_gram814 : Tree 12 := .split 1 0x7285 2 3 (92290985727314) box12112_23_gram815 box12112_23_gram816
private theorem box12112_23_gram814_checked : box12112_23_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram812_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram814_run box12112_23_gram814_left_eq box12112_23_gram814_right_eq box12112_23_gram815_checked box12112_23_gram816_checked

def box12112_23_gram812 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-134157996564407) box12112_23_gram813 box12112_23_gram814
private theorem box12112_23_gram812_checked : box12112_23_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram811_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram812_run box12112_23_gram812_left_eq box12112_23_gram812_right_eq box12112_23_gram813_checked box12112_23_gram814_checked

private def box12112_23_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram811_right.bind (run row12112Orientation.signs 3 0x867360326130))).map Grid.toRows)
private def box12112_23_gram817_run0 : Option (Grid 12) := box12112_23_gram817_run0Rows.map Grid.ofRows
private theorem box12112_23_gram817_run0_eq : (box12112_23_gram811_right.bind (run row12112Orientation.signs 3 0x867360326130)) = box12112_23_gram817_run0 := by decide +kernel

private theorem box12112_23_gram817_run : box12112_23_gram811_right.bind (run row12112Orientation.signs 3 0x867360326130) = box12112_23_gram817_run0 :=
  box12112_23_gram817_run0_eq

private def box12112_23_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram817_run0 0 0 2 8 (-134157996564407) false).map Grid.toRows)
private def box12112_23_gram817_left : Option (Grid 12) := box12112_23_gram817_leftRows.map Grid.ofRows
private theorem box12112_23_gram817_left_eq : splitChild? row12112Orientation.signs box12112_23_gram817_run0 0 0 2 8 (-134157996564407) false = box12112_23_gram817_left := by decide +kernel

private def box12112_23_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram817_run0 0 0 2 8 (-134157996564407) true).map Grid.toRows)
private def box12112_23_gram817_right : Option (Grid 12) := box12112_23_gram817_rightRows.map Grid.ofRows
private theorem box12112_23_gram817_right_eq : splitChild? row12112Orientation.signs box12112_23_gram817_run0 0 0 2 8 (-134157996564407) true = box12112_23_gram817_right := by decide +kernel

private def box12112_23_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram817_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram818_run0 : Option (Grid 12) := box12112_23_gram818_run0Rows.map Grid.ofRows
private theorem box12112_23_gram818_run0_eq : (box12112_23_gram817_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram818_run0 := by decide +kernel

private theorem box12112_23_gram818_run : box12112_23_gram817_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram818_run0 :=
  box12112_23_gram818_run0_eq

def box12112_23_gram818 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram818_checked : box12112_23_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram817_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram818_run (by decide +kernel)

private def box12112_23_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram817_right.bind (run row12112Orientation.signs 10 0x7285752172855132752151205063658250828632))).map Grid.toRows)
private def box12112_23_gram819_run0 : Option (Grid 12) := box12112_23_gram819_run0Rows.map Grid.ofRows
private theorem box12112_23_gram819_run0_eq : (box12112_23_gram817_right.bind (run row12112Orientation.signs 10 0x7285752172855132752151205063658250828632)) = box12112_23_gram819_run0 := by decide +kernel

private theorem box12112_23_gram819_run : box12112_23_gram817_right.bind (run row12112Orientation.signs 10 0x7285752172855132752151205063658250828632) = box12112_23_gram819_run0 :=
  box12112_23_gram819_run0_eq

private def box12112_23_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram819_run0 0 0 2 3 (92290985727314) false).map Grid.toRows)
private def box12112_23_gram819_left : Option (Grid 12) := box12112_23_gram819_leftRows.map Grid.ofRows
private theorem box12112_23_gram819_left_eq : splitChild? row12112Orientation.signs box12112_23_gram819_run0 0 0 2 3 (92290985727314) false = box12112_23_gram819_left := by decide +kernel

private def box12112_23_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram819_run0 0 0 2 3 (92290985727314) true).map Grid.toRows)
private def box12112_23_gram819_right : Option (Grid 12) := box12112_23_gram819_rightRows.map Grid.ofRows
private theorem box12112_23_gram819_right_eq : splitChild? row12112Orientation.signs box12112_23_gram819_run0 0 0 2 3 (92290985727314) true = box12112_23_gram819_right := by decide +kernel

private def box12112_23_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram819_left.bind (run row12112Orientation.signs 11 0x421040314391b16072839183b0639362813292712130))).map Grid.toRows)
private def box12112_23_gram820_run0 : Option (Grid 12) := box12112_23_gram820_run0Rows.map Grid.ofRows
private theorem box12112_23_gram820_run0_eq : (box12112_23_gram819_left.bind (run row12112Orientation.signs 11 0x421040314391b16072839183b0639362813292712130)) = box12112_23_gram820_run0 := by decide +kernel

private theorem box12112_23_gram820_run : box12112_23_gram819_left.bind (run row12112Orientation.signs 11 0x421040314391b16072839183b0639362813292712130) = box12112_23_gram820_run0 :=
  box12112_23_gram820_run0_eq

private def box12112_23_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram820_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram820_left : Option (Grid 12) := box12112_23_gram820_leftRows.map Grid.ofRows
private theorem box12112_23_gram820_left_eq : splitChild? row12112Orientation.signs box12112_23_gram820_run0 0 0 3 6 (54350821577073) false = box12112_23_gram820_left := by decide +kernel

private def box12112_23_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram820_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram820_right : Option (Grid 12) := box12112_23_gram820_rightRows.map Grid.ofRows
private theorem box12112_23_gram820_right_eq : splitChild? row12112Orientation.signs box12112_23_gram820_run0 0 0 3 6 (54350821577073) true = box12112_23_gram820_right := by decide +kernel

private def box12112_23_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram820_left.bind (run row12112Orientation.signs 11 0x63216194643040634031432164304391918393626032))).map Grid.toRows)
private def box12112_23_gram821_run0 : Option (Grid 12) := box12112_23_gram821_run0Rows.map Grid.ofRows
private theorem box12112_23_gram821_run0_eq : (box12112_23_gram820_left.bind (run row12112Orientation.signs 11 0x63216194643040634031432164304391918393626032)) = box12112_23_gram821_run0 := by decide +kernel

private theorem box12112_23_gram821_run : box12112_23_gram820_left.bind (run row12112Orientation.signs 11 0x63216194643040634031432164304391918393626032) = box12112_23_gram821_run0 :=
  box12112_23_gram821_run0_eq

def box12112_23_gram821 : Tree 12 := .close 11 0x63216194643040634031432164304391918393626032
private theorem box12112_23_gram821_checked : box12112_23_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram820_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram821_run (by decide +kernel)

private def box12112_23_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram820_right.bind (run row12112Orientation.signs 23 0xb241b42142304263b172b432403143214296b263b3726430b263b37240314321b263b372439192719183b2639362))).map Grid.toRows)
private def box12112_23_gram822_run0 : Option (Grid 12) := box12112_23_gram822_run0Rows.map Grid.ofRows
private theorem box12112_23_gram822_run0_eq : (box12112_23_gram820_right.bind (run row12112Orientation.signs 23 0xb241b42142304263b172b432403143214296b263b3726430b263b37240314321b263b372439192719183b2639362)) = box12112_23_gram822_run0 := by decide +kernel

private theorem box12112_23_gram822_run : box12112_23_gram820_right.bind (run row12112Orientation.signs 23 0xb241b42142304263b172b432403143214296b263b3726430b263b37240314321b263b372439192719183b2639362) = box12112_23_gram822_run0 :=
  box12112_23_gram822_run0_eq

def box12112_23_gram822 : Tree 12 := .close 23 0xb241b42142304263b172b432403143214296b263b3726430b263b37240314321b263b372439192719183b2639362
private theorem box12112_23_gram822_checked : box12112_23_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram820_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram822_run (by decide +kernel)

def box12112_23_gram820 : Tree 12 := .split 11 0x421040314391b16072839183b0639362813292712130 3 6 (54350821577073) box12112_23_gram821 box12112_23_gram822
private theorem box12112_23_gram820_checked : box12112_23_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram819_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram820_run box12112_23_gram820_left_eq box12112_23_gram820_right_eq box12112_23_gram821_checked box12112_23_gram822_checked

private def box12112_23_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram819_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram823_run0 : Option (Grid 12) := box12112_23_gram823_run0Rows.map Grid.ofRows
private theorem box12112_23_gram823_run0_eq : (box12112_23_gram819_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram823_run0 := by decide +kernel

private theorem box12112_23_gram823_run : box12112_23_gram819_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram823_run0 :=
  box12112_23_gram823_run0_eq

def box12112_23_gram823 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram823_checked : box12112_23_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram819_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram823_run (by decide +kernel)

def box12112_23_gram819 : Tree 12 := .split 10 0x7285752172855132752151205063658250828632 2 3 (92290985727314) box12112_23_gram820 box12112_23_gram823
private theorem box12112_23_gram819_checked : box12112_23_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram817_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram819_run box12112_23_gram819_left_eq box12112_23_gram819_right_eq box12112_23_gram820_checked box12112_23_gram823_checked

def box12112_23_gram817 : Tree 12 := .split 3 0x867360326130 2 8 (-134157996564407) box12112_23_gram818 box12112_23_gram819
private theorem box12112_23_gram817_checked : box12112_23_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram811_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram817_run box12112_23_gram817_left_eq box12112_23_gram817_right_eq box12112_23_gram818_checked box12112_23_gram819_checked

def box12112_23_gram811 : Tree 12 := .split 1 0x6032 3 6 (42514645235178) box12112_23_gram812 box12112_23_gram817
private theorem box12112_23_gram811_checked : box12112_23_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram810_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram811_run box12112_23_gram811_left_eq box12112_23_gram811_right_eq box12112_23_gram812_checked box12112_23_gram817_checked

private def box12112_23_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram810_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_23_gram824_run0 : Option (Grid 12) := box12112_23_gram824_run0Rows.map Grid.ofRows
private theorem box12112_23_gram824_run0_eq : (box12112_23_gram810_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_23_gram824_run0 := by decide +kernel

private theorem box12112_23_gram824_run : box12112_23_gram810_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_23_gram824_run0 :=
  box12112_23_gram824_run0_eq

private def box12112_23_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram824_run0 0 0 3 6 (89859350602758) false).map Grid.toRows)
private def box12112_23_gram824_left : Option (Grid 12) := box12112_23_gram824_leftRows.map Grid.ofRows
private theorem box12112_23_gram824_left_eq : splitChild? row12112Orientation.signs box12112_23_gram824_run0 0 0 3 6 (89859350602758) false = box12112_23_gram824_left := by decide +kernel

private def box12112_23_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram824_run0 0 0 3 6 (89859350602758) true).map Grid.toRows)
private def box12112_23_gram824_right : Option (Grid 12) := box12112_23_gram824_rightRows.map Grid.ofRows
private theorem box12112_23_gram824_right_eq : splitChild? row12112Orientation.signs box12112_23_gram824_run0 0 0 3 6 (89859350602758) true = box12112_23_gram824_right := by decide +kernel

private def box12112_23_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram824_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_23_gram825_run0 : Option (Grid 12) := box12112_23_gram825_run0Rows.map Grid.ofRows
private theorem box12112_23_gram825_run0_eq : (box12112_23_gram824_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_23_gram825_run0 := by decide +kernel

private theorem box12112_23_gram825_run : box12112_23_gram824_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_23_gram825_run0 :=
  box12112_23_gram825_run0_eq

private def box12112_23_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram825_run0 0 0 2 8 (-134157996564407) false).map Grid.toRows)
private def box12112_23_gram825_left : Option (Grid 12) := box12112_23_gram825_leftRows.map Grid.ofRows
private theorem box12112_23_gram825_left_eq : splitChild? row12112Orientation.signs box12112_23_gram825_run0 0 0 2 8 (-134157996564407) false = box12112_23_gram825_left := by decide +kernel

private def box12112_23_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram825_run0 0 0 2 8 (-134157996564407) true).map Grid.toRows)
private def box12112_23_gram825_right : Option (Grid 12) := box12112_23_gram825_rightRows.map Grid.ofRows
private theorem box12112_23_gram825_right_eq : splitChild? row12112Orientation.signs box12112_23_gram825_run0 0 0 2 8 (-134157996564407) true = box12112_23_gram825_right := by decide +kernel

private def box12112_23_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram825_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram826_run0 : Option (Grid 12) := box12112_23_gram826_run0Rows.map Grid.ofRows
private theorem box12112_23_gram826_run0_eq : (box12112_23_gram825_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram826_run0 := by decide +kernel

private theorem box12112_23_gram826_run : box12112_23_gram825_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram826_run0 :=
  box12112_23_gram826_run0_eq

def box12112_23_gram826 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram826_checked : box12112_23_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram825_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram826_run (by decide +kernel)

private theorem box12112_23_gram827_run : box12112_23_gram825_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram825_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram825_right

private def box12112_23_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram825_right 0 0 2 3 (92290985727314) false).map Grid.toRows)
private def box12112_23_gram827_left : Option (Grid 12) := box12112_23_gram827_leftRows.map Grid.ofRows
private theorem box12112_23_gram827_left_eq : splitChild? row12112Orientation.signs box12112_23_gram825_right 0 0 2 3 (92290985727314) false = box12112_23_gram827_left := by decide +kernel

private def box12112_23_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram825_right 0 0 2 3 (92290985727314) true).map Grid.toRows)
private def box12112_23_gram827_right : Option (Grid 12) := box12112_23_gram827_rightRows.map Grid.ofRows
private theorem box12112_23_gram827_right_eq : splitChild? row12112Orientation.signs box12112_23_gram825_right 0 0 2 3 (92290985727314) true = box12112_23_gram827_right := by decide +kernel

private def box12112_23_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram827_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b37243919362927172857521b16072837183b263b063916281326132513292712130))).map Grid.toRows)
private def box12112_23_gram828_run0 : Option (Grid 12) := box12112_23_gram828_run0Rows.map Grid.ofRows
private theorem box12112_23_gram828_run0_eq : (box12112_23_gram827_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b37243919362927172857521b16072837183b263b063916281326132513292712130)) = box12112_23_gram828_run0 := by decide +kernel

private theorem box12112_23_gram828_run : box12112_23_gram827_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b37243919362927172857521b16072837183b263b063916281326132513292712130) = box12112_23_gram828_run0 :=
  box12112_23_gram828_run0_eq

private def box12112_23_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram828_run0 0 0 3 6 (78023174260863) false).map Grid.toRows)
private def box12112_23_gram828_left : Option (Grid 12) := box12112_23_gram828_leftRows.map Grid.ofRows
private theorem box12112_23_gram828_left_eq : splitChild? row12112Orientation.signs box12112_23_gram828_run0 0 0 3 6 (78023174260863) false = box12112_23_gram828_left := by decide +kernel

private def box12112_23_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram828_run0 0 0 3 6 (78023174260863) true).map Grid.toRows)
private def box12112_23_gram828_right : Option (Grid 12) := box12112_23_gram828_rightRows.map Grid.ofRows
private theorem box12112_23_gram828_right_eq : splitChild? row12112Orientation.signs box12112_23_gram828_run0 0 0 3 6 (78023174260863) true = box12112_23_gram828_right := by decide +kernel

private def box12112_23_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram828_left.bind (run row12112Orientation.signs 23 0xb172b142b241b42142304296b263b372b172b43240314321643042304210b2634031432143919362916261326032))).map Grid.toRows)
private def box12112_23_gram829_run0 : Option (Grid 12) := box12112_23_gram829_run0Rows.map Grid.ofRows
private theorem box12112_23_gram829_run0_eq : (box12112_23_gram828_left.bind (run row12112Orientation.signs 23 0xb172b142b241b42142304296b263b372b172b43240314321643042304210b2634031432143919362916261326032)) = box12112_23_gram829_run0 := by decide +kernel

private theorem box12112_23_gram829_run : box12112_23_gram828_left.bind (run row12112Orientation.signs 23 0xb172b142b241b42142304296b263b372b172b43240314321643042304210b2634031432143919362916261326032) = box12112_23_gram829_run0 :=
  box12112_23_gram829_run0_eq

def box12112_23_gram829 : Tree 12 := .close 23 0xb172b142b241b42142304296b263b372b172b43240314321643042304210b2634031432143919362916261326032
private theorem box12112_23_gram829_checked : box12112_23_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram828_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram829_run (by decide +kernel)

private def box12112_23_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram828_right.bind (run row12112Orientation.signs 32 0x71b2b142b4324251b241b4214321423054ba4296b563b372b172b43240314321643042304210b263b37240314321b263b3724391b263b3729162653261326032))).map Grid.toRows)
private def box12112_23_gram830_run0 : Option (Grid 12) := box12112_23_gram830_run0Rows.map Grid.ofRows
private theorem box12112_23_gram830_run0_eq : (box12112_23_gram828_right.bind (run row12112Orientation.signs 32 0x71b2b142b4324251b241b4214321423054ba4296b563b372b172b43240314321643042304210b263b37240314321b263b3724391b263b3729162653261326032)) = box12112_23_gram830_run0 := by decide +kernel

private theorem box12112_23_gram830_run : box12112_23_gram828_right.bind (run row12112Orientation.signs 32 0x71b2b142b4324251b241b4214321423054ba4296b563b372b172b43240314321643042304210b263b37240314321b263b3724391b263b3729162653261326032) = box12112_23_gram830_run0 :=
  box12112_23_gram830_run0_eq

def box12112_23_gram830 : Tree 12 := .close 32 0x71b2b142b4324251b241b4214321423054ba4296b563b372b172b43240314321643042304210b263b37240314321b263b3724391b263b3729162653261326032
private theorem box12112_23_gram830_checked : box12112_23_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram828_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram830_run (by decide +kernel)

def box12112_23_gram828 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b37243919362927172857521b16072837183b263b063916281326132513292712130 3 6 (78023174260863) box12112_23_gram829 box12112_23_gram830
private theorem box12112_23_gram828_checked : box12112_23_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram827_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram828_run box12112_23_gram828_left_eq box12112_23_gram828_right_eq box12112_23_gram829_checked box12112_23_gram830_checked

private def box12112_23_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram827_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram831_run0 : Option (Grid 12) := box12112_23_gram831_run0Rows.map Grid.ofRows
private theorem box12112_23_gram831_run0_eq : (box12112_23_gram827_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram831_run0 := by decide +kernel

private theorem box12112_23_gram831_run : box12112_23_gram827_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram831_run0 :=
  box12112_23_gram831_run0_eq

def box12112_23_gram831 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram831_checked : box12112_23_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram827_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram831_run (by decide +kernel)

def box12112_23_gram827 : Tree 12 := .split 0 0x0 2 3 (92290985727314) box12112_23_gram828 box12112_23_gram831
private theorem box12112_23_gram827_checked : box12112_23_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram825_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram827_run box12112_23_gram827_left_eq box12112_23_gram827_right_eq box12112_23_gram828_checked box12112_23_gram831_checked

def box12112_23_gram825 : Tree 12 := .split 4 0x5120506365326032 2 8 (-134157996564407) box12112_23_gram826 box12112_23_gram827
private theorem box12112_23_gram825_checked : box12112_23_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram824_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram825_run box12112_23_gram825_left_eq box12112_23_gram825_right_eq box12112_23_gram826_checked box12112_23_gram827_checked

private def box12112_23_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram824_right.bind (run row12112Orientation.signs 6 0xb1205120b063506365326032))).map Grid.toRows)
private def box12112_23_gram832_run0 : Option (Grid 12) := box12112_23_gram832_run0Rows.map Grid.ofRows
private theorem box12112_23_gram832_run0_eq : (box12112_23_gram824_right.bind (run row12112Orientation.signs 6 0xb1205120b063506365326032)) = box12112_23_gram832_run0 := by decide +kernel

private theorem box12112_23_gram832_run : box12112_23_gram824_right.bind (run row12112Orientation.signs 6 0xb1205120b063506365326032) = box12112_23_gram832_run0 :=
  box12112_23_gram832_run0_eq

private def box12112_23_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram832_run0 0 0 2 8 (-134157996564407) false).map Grid.toRows)
private def box12112_23_gram832_left : Option (Grid 12) := box12112_23_gram832_leftRows.map Grid.ofRows
private theorem box12112_23_gram832_left_eq : splitChild? row12112Orientation.signs box12112_23_gram832_run0 0 0 2 8 (-134157996564407) false = box12112_23_gram832_left := by decide +kernel

private def box12112_23_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram832_run0 0 0 2 8 (-134157996564407) true).map Grid.toRows)
private def box12112_23_gram832_right : Option (Grid 12) := box12112_23_gram832_rightRows.map Grid.ofRows
private theorem box12112_23_gram832_right_eq : splitChild? row12112Orientation.signs box12112_23_gram832_run0 0 0 2 8 (-134157996564407) true = box12112_23_gram832_right := by decide +kernel

private def box12112_23_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram832_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram833_run0 : Option (Grid 12) := box12112_23_gram833_run0Rows.map Grid.ofRows
private theorem box12112_23_gram833_run0_eq : (box12112_23_gram832_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram833_run0 := by decide +kernel

private theorem box12112_23_gram833_run : box12112_23_gram832_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram833_run0 :=
  box12112_23_gram833_run0_eq

def box12112_23_gram833 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram833_checked : box12112_23_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram832_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram833_run (by decide +kernel)

private theorem box12112_23_gram834_run : box12112_23_gram832_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram832_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram832_right

private def box12112_23_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram832_right 0 0 2 3 (92290985727314) false).map Grid.toRows)
private def box12112_23_gram834_left : Option (Grid 12) := box12112_23_gram834_leftRows.map Grid.ofRows
private theorem box12112_23_gram834_left_eq : splitChild? row12112Orientation.signs box12112_23_gram832_right 0 0 2 3 (92290985727314) false = box12112_23_gram834_left := by decide +kernel

private def box12112_23_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram832_right 0 0 2 3 (92290985727314) true).map Grid.toRows)
private def box12112_23_gram834_right : Option (Grid 12) := box12112_23_gram834_rightRows.map Grid.ofRows
private theorem box12112_23_gram834_right_eq : splitChild? row12112Orientation.signs box12112_23_gram832_right 0 0 2 3 (92290985727314) true = box12112_23_gram834_right := by decide +kernel

private def box12112_23_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram834_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b3624210b263b372b3624031b263b372b36243917285b263936292717521728391626132513292712130))).map Grid.toRows)
private def box12112_23_gram835_run0 : Option (Grid 12) := box12112_23_gram835_run0Rows.map Grid.ofRows
private theorem box12112_23_gram835_run0_eq : (box12112_23_gram834_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b3624210b263b372b3624031b263b372b36243917285b263936292717521728391626132513292712130)) = box12112_23_gram835_run0 := by decide +kernel

private theorem box12112_23_gram835_run : box12112_23_gram834_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b3624210b263b372b3624031b263b372b36243917285b263936292717521728391626132513292712130) = box12112_23_gram835_run0 :=
  box12112_23_gram835_run0_eq

private def box12112_23_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram835_run0 0 0 3 6 (101695526944653) false).map Grid.toRows)
private def box12112_23_gram835_left : Option (Grid 12) := box12112_23_gram835_leftRows.map Grid.ofRows
private theorem box12112_23_gram835_left_eq : splitChild? row12112Orientation.signs box12112_23_gram835_run0 0 0 3 6 (101695526944653) false = box12112_23_gram835_left := by decide +kernel

private def box12112_23_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram835_run0 0 0 3 6 (101695526944653) true).map Grid.toRows)
private def box12112_23_gram835_right : Option (Grid 12) := box12112_23_gram835_rightRows.map Grid.ofRows
private theorem box12112_23_gram835_right_eq : splitChild? row12112Orientation.signs box12112_23_gram835_run0 0 0 3 6 (101695526944653) true = box12112_23_gram835_right := by decide +kernel

private def box12112_23_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram835_left.bind (run row12112Orientation.signs 32 0xb172b142b13242b14251b241b421423054ba4296b172b43264514321421054bab563b263b372b362b43240314321b263b372b3624391b263b372b362936265326132))).map Grid.toRows)
private def box12112_23_gram836_run0 : Option (Grid 12) := box12112_23_gram836_run0Rows.map Grid.ofRows
private theorem box12112_23_gram836_run0_eq : (box12112_23_gram835_left.bind (run row12112Orientation.signs 32 0xb172b142b13242b14251b241b421423054ba4296b172b43264514321421054bab563b263b372b362b43240314321b263b372b3624391b263b372b362936265326132)) = box12112_23_gram836_run0 := by decide +kernel

private def box12112_23_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram836_run0.bind (run row12112Orientation.signs 1 0xb172))).map Grid.toRows)
private def box12112_23_gram836_run32 : Option (Grid 12) := box12112_23_gram836_run32Rows.map Grid.ofRows
private theorem box12112_23_gram836_run32_eq : (box12112_23_gram836_run0.bind (run row12112Orientation.signs 1 0xb172)) = box12112_23_gram836_run32 := by decide +kernel

private theorem box12112_23_gram836_run : box12112_23_gram835_left.bind (run row12112Orientation.signs 33 0xb172b142b13242b14251b241b421423054ba4296b172b43264514321421054bab563b263b372b362b43240314321b263b372b3624391b263b372b362936265326132) = box12112_23_gram836_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb172b142b13242b14251b241b421423054ba4296b172b43264514321421054bab563b263b372b362b43240314321b263b372b3624391b263b372b362936265326132 box12112_23_gram836_run0_eq (box12112_23_gram836_run32_eq)

def box12112_23_gram836 : Tree 12 := .close 33 0xb172b142b13242b14251b241b421423054ba4296b172b43264514321421054bab563b263b372b362b43240314321b263b372b3624391b263b372b362936265326132
private theorem box12112_23_gram836_checked : box12112_23_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram835_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram836_run (by decide +kernel)

private def box12112_23_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram835_right.bind (run row12112Orientation.signs 22 0xb241b4214296b1726451425154bab563b263b372b362b4324321b263b372b3624391b263b372b36293626532))).map Grid.toRows)
private def box12112_23_gram837_run0 : Option (Grid 12) := box12112_23_gram837_run0Rows.map Grid.ofRows
private theorem box12112_23_gram837_run0_eq : (box12112_23_gram835_right.bind (run row12112Orientation.signs 22 0xb241b4214296b1726451425154bab563b263b372b362b4324321b263b372b3624391b263b372b36293626532)) = box12112_23_gram837_run0 := by decide +kernel

private theorem box12112_23_gram837_run : box12112_23_gram835_right.bind (run row12112Orientation.signs 22 0xb241b4214296b1726451425154bab563b263b372b362b4324321b263b372b3624391b263b372b36293626532) = box12112_23_gram837_run0 :=
  box12112_23_gram837_run0_eq

def box12112_23_gram837 : Tree 12 := .close 22 0xb241b4214296b1726451425154bab563b263b372b362b4324321b263b372b3624391b263b372b36293626532
private theorem box12112_23_gram837_checked : box12112_23_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram835_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram837_run (by decide +kernel)

def box12112_23_gram835 : Tree 12 := .split 25 0xb263b372b263b372b3624210b263b372b3624031b263b372b36243917285b263936292717521728391626132513292712130 3 6 (101695526944653) box12112_23_gram836 box12112_23_gram837
private theorem box12112_23_gram835_checked : box12112_23_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram834_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram835_run box12112_23_gram835_left_eq box12112_23_gram835_right_eq box12112_23_gram836_checked box12112_23_gram837_checked

private def box12112_23_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram834_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram838_run0 : Option (Grid 12) := box12112_23_gram838_run0Rows.map Grid.ofRows
private theorem box12112_23_gram838_run0_eq : (box12112_23_gram834_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram838_run0 := by decide +kernel

private theorem box12112_23_gram838_run : box12112_23_gram834_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram838_run0 :=
  box12112_23_gram838_run0_eq

def box12112_23_gram838 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram838_checked : box12112_23_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram834_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram838_run (by decide +kernel)

def box12112_23_gram834 : Tree 12 := .split 0 0x0 2 3 (92290985727314) box12112_23_gram835 box12112_23_gram838
private theorem box12112_23_gram834_checked : box12112_23_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram832_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram834_run box12112_23_gram834_left_eq box12112_23_gram834_right_eq box12112_23_gram835_checked box12112_23_gram838_checked

def box12112_23_gram832 : Tree 12 := .split 6 0xb1205120b063506365326032 2 8 (-134157996564407) box12112_23_gram833 box12112_23_gram834
private theorem box12112_23_gram832_checked : box12112_23_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram824_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram832_run box12112_23_gram832_left_eq box12112_23_gram832_right_eq box12112_23_gram833_checked box12112_23_gram834_checked

def box12112_23_gram824 : Tree 12 := .split 1 0x6130 3 6 (89859350602758) box12112_23_gram825 box12112_23_gram832
private theorem box12112_23_gram824_checked : box12112_23_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram810_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram824_run box12112_23_gram824_left_eq box12112_23_gram824_right_eq box12112_23_gram825_checked box12112_23_gram832_checked

def box12112_23_gram810 : Tree 12 := .split 12 0x321021303210728321303210213032104253658282312130 3 6 (66186997918968) box12112_23_gram811 box12112_23_gram824
theorem box12112_23_gram810_checked : box12112_23_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram590_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram810_run box12112_23_gram810_left_eq box12112_23_gram810_right_eq box12112_23_gram811_checked box12112_23_gram824_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
