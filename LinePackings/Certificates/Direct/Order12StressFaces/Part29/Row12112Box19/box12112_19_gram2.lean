module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram1_left.bind (run row12112Orientation.signs 2 0x32606032))).map Grid.toRows)
private def box12112_19_gram2_run0 : Option (Grid 12) := box12112_19_gram2_run0Rows.map Grid.ofRows
private theorem box12112_19_gram2_run0_eq : (box12112_19_gram1_left.bind (run row12112Orientation.signs 2 0x32606032)) = box12112_19_gram2_run0 := by decide +kernel

private theorem box12112_19_gram2_run : box12112_19_gram1_left.bind (run row12112Orientation.signs 2 0x32606032) = box12112_19_gram2_run0 :=
  box12112_19_gram2_run0_eq

private def box12112_19_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram2_run0 0 0 2 8 (-114369829759388) false).map Grid.toRows)
private def box12112_19_gram2_left : Option (Grid 12) := box12112_19_gram2_leftRows.map Grid.ofRows
private theorem box12112_19_gram2_left_eq : splitChild? row12112Orientation.signs box12112_19_gram2_run0 0 0 2 8 (-114369829759388) false = box12112_19_gram2_left := by decide +kernel

private def box12112_19_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram2_run0 0 0 2 8 (-114369829759388) true).map Grid.toRows)
private def box12112_19_gram2_right : Option (Grid 12) := box12112_19_gram2_rightRows.map Grid.ofRows
private theorem box12112_19_gram2_right_eq : splitChild? row12112Orientation.signs box12112_19_gram2_run0 0 0 2 8 (-114369829759388) true = box12112_19_gram2_right := by decide +kernel

private def box12112_19_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_19_gram3_run0 : Option (Grid 12) := box12112_19_gram3_run0Rows.map Grid.ofRows
private theorem box12112_19_gram3_run0_eq : (box12112_19_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_19_gram3_run0 := by decide +kernel

private theorem box12112_19_gram3_run : box12112_19_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_19_gram3_run0 :=
  box12112_19_gram3_run0_eq

private def box12112_19_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram3_run0 0 0 3 6 (-125562529403770) false).map Grid.toRows)
private def box12112_19_gram3_left : Option (Grid 12) := box12112_19_gram3_leftRows.map Grid.ofRows
private theorem box12112_19_gram3_left_eq : splitChild? row12112Orientation.signs box12112_19_gram3_run0 0 0 3 6 (-125562529403770) false = box12112_19_gram3_left := by decide +kernel

private def box12112_19_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram3_run0 0 0 3 6 (-125562529403770) true).map Grid.toRows)
private def box12112_19_gram3_right : Option (Grid 12) := box12112_19_gram3_rightRows.map Grid.ofRows
private theorem box12112_19_gram3_right_eq : splitChild? row12112Orientation.signs box12112_19_gram3_run0 0 0 3 6 (-125562529403770) true = box12112_19_gram3_right := by decide +kernel

private def box12112_19_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632))).map Grid.toRows)
private def box12112_19_gram4_run0 : Option (Grid 12) := box12112_19_gram4_run0Rows.map Grid.ofRows
private theorem box12112_19_gram4_run0_eq : (box12112_19_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632)) = box12112_19_gram4_run0 := by decide +kernel

private theorem box12112_19_gram4_run : box12112_19_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632) = box12112_19_gram4_run0 :=
  box12112_19_gram4_run0_eq

def box12112_19_gram4 : Tree 12 := .close 9 0x976272989287928676838673827372638632
private theorem box12112_19_gram4_checked : box12112_19_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram4_run (by decide +kernel)

private def box12112_19_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_19_gram5_run0 : Option (Grid 12) := box12112_19_gram5_run0Rows.map Grid.ofRows
private theorem box12112_19_gram5_run0_eq : (box12112_19_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_19_gram5_run0 := by decide +kernel

private theorem box12112_19_gram5_run : box12112_19_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_19_gram5_run0 :=
  box12112_19_gram5_run0_eq

private def box12112_19_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram5_run0 0 0 2 3 (66784883533162) false).map Grid.toRows)
private def box12112_19_gram5_left : Option (Grid 12) := box12112_19_gram5_leftRows.map Grid.ofRows
private theorem box12112_19_gram5_left_eq : splitChild? row12112Orientation.signs box12112_19_gram5_run0 0 0 2 3 (66784883533162) false = box12112_19_gram5_left := by decide +kernel

private def box12112_19_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram5_run0 0 0 2 3 (66784883533162) true).map Grid.toRows)
private def box12112_19_gram5_right : Option (Grid 12) := box12112_19_gram5_rightRows.map Grid.ofRows
private theorem box12112_19_gram5_right_eq : splitChild? row12112Orientation.signs box12112_19_gram5_run0 0 0 2 3 (66784883533162) true = box12112_19_gram5_right := by decide +kernel

private def box12112_19_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram5_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_19_gram6_run0 : Option (Grid 12) := box12112_19_gram6_run0Rows.map Grid.ofRows
private theorem box12112_19_gram6_run0_eq : (box12112_19_gram5_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_19_gram6_run0 := by decide +kernel

private theorem box12112_19_gram6_run : box12112_19_gram5_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_19_gram6_run0 :=
  box12112_19_gram6_run0_eq

private def box12112_19_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram6_run0 0 0 2 8 (-150292026053914) false).map Grid.toRows)
private def box12112_19_gram6_left : Option (Grid 12) := box12112_19_gram6_leftRows.map Grid.ofRows
private theorem box12112_19_gram6_left_eq : splitChild? row12112Orientation.signs box12112_19_gram6_run0 0 0 2 8 (-150292026053914) false = box12112_19_gram6_left := by decide +kernel

private def box12112_19_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram6_run0 0 0 2 8 (-150292026053914) true).map Grid.toRows)
private def box12112_19_gram6_right : Option (Grid 12) := box12112_19_gram6_rightRows.map Grid.ofRows
private theorem box12112_19_gram6_right_eq : splitChild? row12112Orientation.signs box12112_19_gram6_run0 0 0 2 8 (-150292026053914) true = box12112_19_gram6_right := by decide +kernel

private def box12112_19_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram6_left.bind (run row12112Orientation.signs 9 0x639886739372637272989276768372838632))).map Grid.toRows)
private def box12112_19_gram7_run0 : Option (Grid 12) := box12112_19_gram7_run0Rows.map Grid.ofRows
private theorem box12112_19_gram7_run0_eq : (box12112_19_gram6_left.bind (run row12112Orientation.signs 9 0x639886739372637272989276768372838632)) = box12112_19_gram7_run0 := by decide +kernel

private theorem box12112_19_gram7_run : box12112_19_gram6_left.bind (run row12112Orientation.signs 9 0x639886739372637272989276768372838632) = box12112_19_gram7_run0 :=
  box12112_19_gram7_run0_eq

def box12112_19_gram7 : Tree 12 := .close 9 0x639886739372637272989276768372838632
private theorem box12112_19_gram7_checked : box12112_19_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram6_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram7_run (by decide +kernel)

private theorem box12112_19_gram8_run : box12112_19_gram6_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram6_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram6_right

private def box12112_19_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram6_right 0 0 3 6 (-101773617145798) false).map Grid.toRows)
private def box12112_19_gram8_left : Option (Grid 12) := box12112_19_gram8_leftRows.map Grid.ofRows
private theorem box12112_19_gram8_left_eq : splitChild? row12112Orientation.signs box12112_19_gram6_right 0 0 3 6 (-101773617145798) false = box12112_19_gram8_left := by decide +kernel

private def box12112_19_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram6_right 0 0 3 6 (-101773617145798) true).map Grid.toRows)
private def box12112_19_gram8_right : Option (Grid 12) := box12112_19_gram8_rightRows.map Grid.ofRows
private theorem box12112_19_gram8_right_eq : splitChild? row12112Orientation.signs box12112_19_gram6_right 0 0 3 6 (-101773617145798) true = box12112_19_gram8_right := by decide +kernel

private def box12112_19_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram8_left.bind (run row12112Orientation.signs 10 0x6398936595826582937292868673726386326532))).map Grid.toRows)
private def box12112_19_gram9_run0 : Option (Grid 12) := box12112_19_gram9_run0Rows.map Grid.ofRows
private theorem box12112_19_gram9_run0_eq : (box12112_19_gram8_left.bind (run row12112Orientation.signs 10 0x6398936595826582937292868673726386326532)) = box12112_19_gram9_run0 := by decide +kernel

private theorem box12112_19_gram9_run : box12112_19_gram8_left.bind (run row12112Orientation.signs 10 0x6398936595826582937292868673726386326532) = box12112_19_gram9_run0 :=
  box12112_19_gram9_run0_eq

def box12112_19_gram9 : Tree 12 := .close 10 0x6398936595826582937292868673726386326532
private theorem box12112_19_gram9_checked : box12112_19_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram8_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram9_run (by decide +kernel)

private def box12112_19_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram8_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_19_gram10_run0 : Option (Grid 12) := box12112_19_gram10_run0Rows.map Grid.ofRows
private theorem box12112_19_gram10_run0_eq : (box12112_19_gram8_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_19_gram10_run0 := by decide +kernel

private theorem box12112_19_gram10_run : box12112_19_gram8_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_19_gram10_run0 :=
  box12112_19_gram10_run0_eq

private def box12112_19_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram10_run0 0 0 2 3 (45323101976965) false).map Grid.toRows)
private def box12112_19_gram10_left : Option (Grid 12) := box12112_19_gram10_leftRows.map Grid.ofRows
private theorem box12112_19_gram10_left_eq : splitChild? row12112Orientation.signs box12112_19_gram10_run0 0 0 2 3 (45323101976965) false = box12112_19_gram10_left := by decide +kernel

private def box12112_19_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram10_run0 0 0 2 3 (45323101976965) true).map Grid.toRows)
private def box12112_19_gram10_right : Option (Grid 12) := box12112_19_gram10_rightRows.map Grid.ofRows
private theorem box12112_19_gram10_right_eq : splitChild? row12112Orientation.signs box12112_19_gram10_run0 0 0 2 3 (45323101976965) true = box12112_19_gram10_right := by decide +kernel

private def box12112_19_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram10_left.bind (run row12112Orientation.signs 5 0x93629271728365322130))).map Grid.toRows)
private def box12112_19_gram11_run0 : Option (Grid 12) := box12112_19_gram11_run0Rows.map Grid.ofRows
private theorem box12112_19_gram11_run0_eq : (box12112_19_gram10_left.bind (run row12112Orientation.signs 5 0x93629271728365322130)) = box12112_19_gram11_run0 := by decide +kernel

private theorem box12112_19_gram11_run : box12112_19_gram10_left.bind (run row12112Orientation.signs 5 0x93629271728365322130) = box12112_19_gram11_run0 :=
  box12112_19_gram11_run0_eq

private def box12112_19_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram11_run0 0 0 2 8 (-132330927906651) false).map Grid.toRows)
private def box12112_19_gram11_left : Option (Grid 12) := box12112_19_gram11_leftRows.map Grid.ofRows
private theorem box12112_19_gram11_left_eq : splitChild? row12112Orientation.signs box12112_19_gram11_run0 0 0 2 8 (-132330927906651) false = box12112_19_gram11_left := by decide +kernel

private def box12112_19_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram11_run0 0 0 2 8 (-132330927906651) true).map Grid.toRows)
private def box12112_19_gram11_right : Option (Grid 12) := box12112_19_gram11_rightRows.map Grid.ofRows
private theorem box12112_19_gram11_right_eq : splitChild? row12112Orientation.signs box12112_19_gram11_run0 0 0 2 8 (-132330927906651) true = box12112_19_gram11_right := by decide +kernel

private def box12112_19_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram11_left.bind (run row12112Orientation.signs 15 0x956395829362653292716398729892767683867363989286936595828632))).map Grid.toRows)
private def box12112_19_gram12_run0 : Option (Grid 12) := box12112_19_gram12_run0Rows.map Grid.ofRows
private theorem box12112_19_gram12_run0_eq : (box12112_19_gram11_left.bind (run row12112Orientation.signs 15 0x956395829362653292716398729892767683867363989286936595828632)) = box12112_19_gram12_run0 := by decide +kernel

private theorem box12112_19_gram12_run : box12112_19_gram11_left.bind (run row12112Orientation.signs 15 0x956395829362653292716398729892767683867363989286936595828632) = box12112_19_gram12_run0 :=
  box12112_19_gram12_run0_eq

def box12112_19_gram12 : Tree 12 := .close 15 0x956395829362653292716398729892767683867363989286936595828632
private theorem box12112_19_gram12_checked : box12112_19_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram11_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram12_run (by decide +kernel)

private def box12112_19_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram11_right.bind (run row12112Orientation.signs 13 0x9286928595638632653263988632639893659582928653828632))).map Grid.toRows)
private def box12112_19_gram13_run0 : Option (Grid 12) := box12112_19_gram13_run0Rows.map Grid.ofRows
private theorem box12112_19_gram13_run0_eq : (box12112_19_gram11_right.bind (run row12112Orientation.signs 13 0x9286928595638632653263988632639893659582928653828632)) = box12112_19_gram13_run0 := by decide +kernel

private theorem box12112_19_gram13_run : box12112_19_gram11_right.bind (run row12112Orientation.signs 13 0x9286928595638632653263988632639893659582928653828632) = box12112_19_gram13_run0 :=
  box12112_19_gram13_run0_eq

def box12112_19_gram13 : Tree 12 := .close 13 0x9286928595638632653263988632639893659582928653828632
private theorem box12112_19_gram13_checked : box12112_19_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram11_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram13_run (by decide +kernel)

def box12112_19_gram11 : Tree 12 := .split 5 0x93629271728365322130 2 8 (-132330927906651) box12112_19_gram12 box12112_19_gram13
private theorem box12112_19_gram11_checked : box12112_19_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram10_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram11_run box12112_19_gram11_left_eq box12112_19_gram11_right_eq box12112_19_gram12_checked box12112_19_gram13_checked

private def box12112_19_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram10_right.bind (run row12112Orientation.signs 10 0x9762763292717296928676837283863292712130))).map Grid.toRows)
private def box12112_19_gram14_run0 : Option (Grid 12) := box12112_19_gram14_run0Rows.map Grid.ofRows
private theorem box12112_19_gram14_run0_eq : (box12112_19_gram10_right.bind (run row12112Orientation.signs 10 0x9762763292717296928676837283863292712130)) = box12112_19_gram14_run0 := by decide +kernel

private theorem box12112_19_gram14_run : box12112_19_gram10_right.bind (run row12112Orientation.signs 10 0x9762763292717296928676837283863292712130) = box12112_19_gram14_run0 :=
  box12112_19_gram14_run0_eq

def box12112_19_gram14 : Tree 12 := .close 10 0x9762763292717296928676837283863292712130
private theorem box12112_19_gram14_checked : box12112_19_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram10_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram14_run (by decide +kernel)

def box12112_19_gram10 : Tree 12 := .split 1 0x8673 2 3 (45323101976965) box12112_19_gram11 box12112_19_gram14
private theorem box12112_19_gram10_checked : box12112_19_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram10_run box12112_19_gram10_left_eq box12112_19_gram10_right_eq box12112_19_gram11_checked box12112_19_gram14_checked

def box12112_19_gram8 : Tree 12 := .split 0 0x0 3 6 (-101773617145798) box12112_19_gram9 box12112_19_gram10
private theorem box12112_19_gram8_checked : box12112_19_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram6_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram8_run box12112_19_gram8_left_eq box12112_19_gram8_right_eq box12112_19_gram9_checked box12112_19_gram10_checked

def box12112_19_gram6 : Tree 12 := .split 1 0x7283 2 8 (-150292026053914) box12112_19_gram7 box12112_19_gram8
private theorem box12112_19_gram6_checked : box12112_19_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram5_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram6_run box12112_19_gram6_left_eq box12112_19_gram6_right_eq box12112_19_gram7_checked box12112_19_gram8_checked

private def box12112_19_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram5_right.bind (run row12112Orientation.signs 12 0x927692857683728382737263956286326532927121306320))).map Grid.toRows)
private def box12112_19_gram15_run0 : Option (Grid 12) := box12112_19_gram15_run0Rows.map Grid.ofRows
private theorem box12112_19_gram15_run0_eq : (box12112_19_gram5_right.bind (run row12112Orientation.signs 12 0x927692857683728382737263956286326532927121306320)) = box12112_19_gram15_run0 := by decide +kernel

private theorem box12112_19_gram15_run : box12112_19_gram5_right.bind (run row12112Orientation.signs 12 0x927692857683728382737263956286326532927121306320) = box12112_19_gram15_run0 :=
  box12112_19_gram15_run0_eq

def box12112_19_gram15 : Tree 12 := .close 12 0x927692857683728382737263956286326532927121306320
private theorem box12112_19_gram15_checked : box12112_19_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram5_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram15_run (by decide +kernel)

def box12112_19_gram5 : Tree 12 := .split 1 0x7263 2 3 (66784883533162) box12112_19_gram6 box12112_19_gram15
private theorem box12112_19_gram5_checked : box12112_19_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram5_run box12112_19_gram5_left_eq box12112_19_gram5_right_eq box12112_19_gram6_checked box12112_19_gram15_checked

def box12112_19_gram3 : Tree 12 := .split 1 0x7283 3 6 (-125562529403770) box12112_19_gram4 box12112_19_gram5
private theorem box12112_19_gram3_checked : box12112_19_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram3_run box12112_19_gram3_left_eq box12112_19_gram3_right_eq box12112_19_gram4_checked box12112_19_gram5_checked

private theorem box12112_19_gram16_run : box12112_19_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram2_right

private def box12112_19_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram2_right 0 0 3 6 (-125562529403770) false).map Grid.toRows)
private def box12112_19_gram16_left : Option (Grid 12) := box12112_19_gram16_leftRows.map Grid.ofRows
private theorem box12112_19_gram16_left_eq : splitChild? row12112Orientation.signs box12112_19_gram2_right 0 0 3 6 (-125562529403770) false = box12112_19_gram16_left := by decide +kernel

private def box12112_19_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram2_right 0 0 3 6 (-125562529403770) true).map Grid.toRows)
private def box12112_19_gram16_right : Option (Grid 12) := box12112_19_gram16_rightRows.map Grid.ofRows
private theorem box12112_19_gram16_right_eq : splitChild? row12112Orientation.signs box12112_19_gram2_right 0 0 3 6 (-125562529403770) true = box12112_19_gram16_right := by decide +kernel

private def box12112_19_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram16_left.bind (run row12112Orientation.signs 5 0x93623260603292b6b263))).map Grid.toRows)
private def box12112_19_gram17_run0 : Option (Grid 12) := box12112_19_gram17_run0Rows.map Grid.ofRows
private theorem box12112_19_gram17_run0_eq : (box12112_19_gram16_left.bind (run row12112Orientation.signs 5 0x93623260603292b6b263)) = box12112_19_gram17_run0 := by decide +kernel

private theorem box12112_19_gram17_run : box12112_19_gram16_left.bind (run row12112Orientation.signs 5 0x93623260603292b6b263) = box12112_19_gram17_run0 :=
  box12112_19_gram17_run0_eq

private def box12112_19_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram17_run0 0 0 2 8 (-69115575090078) false).map Grid.toRows)
private def box12112_19_gram17_left : Option (Grid 12) := box12112_19_gram17_leftRows.map Grid.ofRows
private theorem box12112_19_gram17_left_eq : splitChild? row12112Orientation.signs box12112_19_gram17_run0 0 0 2 8 (-69115575090078) false = box12112_19_gram17_left := by decide +kernel

private def box12112_19_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram17_run0 0 0 2 8 (-69115575090078) true).map Grid.toRows)
private def box12112_19_gram17_right : Option (Grid 12) := box12112_19_gram17_rightRows.map Grid.ofRows
private theorem box12112_19_gram17_right_eq : splitChild? row12112Orientation.signs box12112_19_gram17_run0 0 0 2 8 (-69115575090078) true = box12112_19_gram17_right := by decide +kernel

private def box12112_19_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram17_left.bind (run row12112Orientation.signs 11 0x63989362928686736398937676838673639886738632))).map Grid.toRows)
private def box12112_19_gram18_run0 : Option (Grid 12) := box12112_19_gram18_run0Rows.map Grid.ofRows
private theorem box12112_19_gram18_run0_eq : (box12112_19_gram17_left.bind (run row12112Orientation.signs 11 0x63989362928686736398937676838673639886738632)) = box12112_19_gram18_run0 := by decide +kernel

private theorem box12112_19_gram18_run : box12112_19_gram17_left.bind (run row12112Orientation.signs 11 0x63989362928686736398937676838673639886738632) = box12112_19_gram18_run0 :=
  box12112_19_gram18_run0_eq

def box12112_19_gram18 : Tree 12 := .close 11 0x63989362928686736398937676838673639886738632
private theorem box12112_19_gram18_checked : box12112_19_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram17_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram18_run (by decide +kernel)

private def box12112_19_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram17_right.bind (run row12112Orientation.signs 1 0x7063))).map Grid.toRows)
private def box12112_19_gram19_run0 : Option (Grid 12) := box12112_19_gram19_run0Rows.map Grid.ofRows
private theorem box12112_19_gram19_run0_eq : (box12112_19_gram17_right.bind (run row12112Orientation.signs 1 0x7063)) = box12112_19_gram19_run0 := by decide +kernel

private theorem box12112_19_gram19_run : box12112_19_gram17_right.bind (run row12112Orientation.signs 1 0x7063) = box12112_19_gram19_run0 :=
  box12112_19_gram19_run0_eq

private def box12112_19_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram19_run0 0 0 2 3 (49494190248106) false).map Grid.toRows)
private def box12112_19_gram19_left : Option (Grid 12) := box12112_19_gram19_leftRows.map Grid.ofRows
private theorem box12112_19_gram19_left_eq : splitChild? row12112Orientation.signs box12112_19_gram19_run0 0 0 2 3 (49494190248106) false = box12112_19_gram19_left := by decide +kernel

private def box12112_19_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram19_run0 0 0 2 3 (49494190248106) true).map Grid.toRows)
private def box12112_19_gram19_right : Option (Grid 12) := box12112_19_gram19_rightRows.map Grid.ofRows
private theorem box12112_19_gram19_right_eq : splitChild? row12112Orientation.signs box12112_19_gram19_run0 0 0 2 3 (49494190248106) true = box12112_19_gram19_right := by decide +kernel

private def box12112_19_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram19_left.bind (run row12112Orientation.signs 23 0x6398863263989375867375626398937565b37683867363989587b3757532863072838673b5629362653260327230))).map Grid.toRows)
private def box12112_19_gram20_run0 : Option (Grid 12) := box12112_19_gram20_run0Rows.map Grid.ofRows
private theorem box12112_19_gram20_run0_eq : (box12112_19_gram19_left.bind (run row12112Orientation.signs 23 0x6398863263989375867375626398937565b37683867363989587b3757532863072838673b5629362653260327230)) = box12112_19_gram20_run0 := by decide +kernel

private theorem box12112_19_gram20_run : box12112_19_gram19_left.bind (run row12112Orientation.signs 23 0x6398863263989375867375626398937565b37683867363989587b3757532863072838673b5629362653260327230) = box12112_19_gram20_run0 :=
  box12112_19_gram20_run0_eq

def box12112_19_gram20 : Tree 12 := .close 23 0x6398863263989375867375626398937565b37683867363989587b3757532863072838673b5629362653260327230
private theorem box12112_19_gram20_checked : box12112_19_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram19_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram20_run (by decide +kernel)

private def box12112_19_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram19_right.bind (run row12112Orientation.signs 2 0x20b5b263))).map Grid.toRows)
private def box12112_19_gram21_run0 : Option (Grid 12) := box12112_19_gram21_run0Rows.map Grid.ofRows
private theorem box12112_19_gram21_run0_eq : (box12112_19_gram19_right.bind (run row12112Orientation.signs 2 0x20b5b263)) = box12112_19_gram21_run0 := by decide +kernel

private theorem box12112_19_gram21_run : box12112_19_gram19_right.bind (run row12112Orientation.signs 2 0x20b5b263) = box12112_19_gram21_run0 :=
  box12112_19_gram21_run0_eq

def box12112_19_gram21 : Tree 12 := .close 2 0x20b5b263
private theorem box12112_19_gram21_checked : box12112_19_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram19_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram21_run (by decide +kernel)

def box12112_19_gram19 : Tree 12 := .split 1 0x7063 2 3 (49494190248106) box12112_19_gram20 box12112_19_gram21
private theorem box12112_19_gram19_checked : box12112_19_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram17_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram19_run box12112_19_gram19_left_eq box12112_19_gram19_right_eq box12112_19_gram20_checked box12112_19_gram21_checked

def box12112_19_gram17 : Tree 12 := .split 5 0x93623260603292b6b263 2 8 (-69115575090078) box12112_19_gram18 box12112_19_gram19
private theorem box12112_19_gram17_checked : box12112_19_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram16_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram17_run box12112_19_gram17_left_eq box12112_19_gram17_right_eq box12112_19_gram18_checked box12112_19_gram19_checked

private def box12112_19_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram16_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_19_gram22_run0 : Option (Grid 12) := box12112_19_gram22_run0Rows.map Grid.ofRows
private theorem box12112_19_gram22_run0_eq : (box12112_19_gram16_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_19_gram22_run0 := by decide +kernel

private theorem box12112_19_gram22_run : box12112_19_gram16_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_19_gram22_run0 :=
  box12112_19_gram22_run0_eq

private def box12112_19_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram22_run0 0 0 2 8 (-69115575090078) false).map Grid.toRows)
private def box12112_19_gram22_left : Option (Grid 12) := box12112_19_gram22_leftRows.map Grid.ofRows
private theorem box12112_19_gram22_left_eq : splitChild? row12112Orientation.signs box12112_19_gram22_run0 0 0 2 8 (-69115575090078) false = box12112_19_gram22_left := by decide +kernel

private def box12112_19_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram22_run0 0 0 2 8 (-69115575090078) true).map Grid.toRows)
private def box12112_19_gram22_right : Option (Grid 12) := box12112_19_gram22_rightRows.map Grid.ofRows
private theorem box12112_19_gram22_right_eq : splitChild? row12112Orientation.signs box12112_19_gram22_run0 0 0 2 8 (-69115575090078) true = box12112_19_gram22_right := by decide +kernel

private theorem box12112_19_gram23_run : box12112_19_gram22_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram22_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram22_left

private def box12112_19_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram22_left 0 0 2 3 (66784883533162) false).map Grid.toRows)
private def box12112_19_gram23_left : Option (Grid 12) := box12112_19_gram23_leftRows.map Grid.ofRows
private theorem box12112_19_gram23_left_eq : splitChild? row12112Orientation.signs box12112_19_gram22_left 0 0 2 3 (66784883533162) false = box12112_19_gram23_left := by decide +kernel

private def box12112_19_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram22_left 0 0 2 3 (66784883533162) true).map Grid.toRows)
private def box12112_19_gram23_right : Option (Grid 12) := box12112_19_gram23_rightRows.map Grid.ofRows
private theorem box12112_19_gram23_right_eq : splitChild? row12112Orientation.signs box12112_19_gram22_left 0 0 2 3 (66784883533162) true = box12112_19_gram23_right := by decide +kernel

private def box12112_19_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram23_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_19_gram24_run0 : Option (Grid 12) := box12112_19_gram24_run0Rows.map Grid.ofRows
private theorem box12112_19_gram24_run0_eq : (box12112_19_gram23_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_19_gram24_run0 := by decide +kernel

private theorem box12112_19_gram24_run : box12112_19_gram23_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_19_gram24_run0 :=
  box12112_19_gram24_run0_eq

private def box12112_19_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram24_run0 0 0 3 6 (-101773617145798) false).map Grid.toRows)
private def box12112_19_gram24_left : Option (Grid 12) := box12112_19_gram24_leftRows.map Grid.ofRows
private theorem box12112_19_gram24_left_eq : splitChild? row12112Orientation.signs box12112_19_gram24_run0 0 0 3 6 (-101773617145798) false = box12112_19_gram24_left := by decide +kernel

private def box12112_19_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram24_run0 0 0 3 6 (-101773617145798) true).map Grid.toRows)
private def box12112_19_gram24_right : Option (Grid 12) := box12112_19_gram24_rightRows.map Grid.ofRows
private theorem box12112_19_gram24_right_eq : splitChild? row12112Orientation.signs box12112_19_gram24_run0 0 0 3 6 (-101773617145798) true = box12112_19_gram24_right := by decide +kernel

private def box12112_19_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram24_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_19_gram25_run0 : Option (Grid 12) := box12112_19_gram25_run0Rows.map Grid.ofRows
private theorem box12112_19_gram25_run0_eq : (box12112_19_gram24_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_19_gram25_run0 := by decide +kernel

private theorem box12112_19_gram25_run : box12112_19_gram24_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_19_gram25_run0 :=
  box12112_19_gram25_run0_eq

private def box12112_19_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram25_run0 0 0 2 8 (-91742702424733) false).map Grid.toRows)
private def box12112_19_gram25_left : Option (Grid 12) := box12112_19_gram25_leftRows.map Grid.ofRows
private theorem box12112_19_gram25_left_eq : splitChild? row12112Orientation.signs box12112_19_gram25_run0 0 0 2 8 (-91742702424733) false = box12112_19_gram25_left := by decide +kernel

private def box12112_19_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram25_run0 0 0 2 8 (-91742702424733) true).map Grid.toRows)
private def box12112_19_gram25_right : Option (Grid 12) := box12112_19_gram25_rightRows.map Grid.ofRows
private theorem box12112_19_gram25_right_eq : splitChild? row12112Orientation.signs box12112_19_gram25_run0 0 0 2 8 (-91742702424733) true = box12112_19_gram25_right := by decide +kernel

private def box12112_19_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram25_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_19_gram26_run0 : Option (Grid 12) := box12112_19_gram26_run0Rows.map Grid.ofRows
private theorem box12112_19_gram26_run0_eq : (box12112_19_gram25_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_19_gram26_run0 := by decide +kernel

private theorem box12112_19_gram26_run : box12112_19_gram25_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_19_gram26_run0 :=
  box12112_19_gram26_run0_eq

private def box12112_19_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram26_run0 0 0 2 3 (45323101976965) false).map Grid.toRows)
private def box12112_19_gram26_left : Option (Grid 12) := box12112_19_gram26_leftRows.map Grid.ofRows
private theorem box12112_19_gram26_left_eq : splitChild? row12112Orientation.signs box12112_19_gram26_run0 0 0 2 3 (45323101976965) false = box12112_19_gram26_left := by decide +kernel

private def box12112_19_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram26_run0 0 0 2 3 (45323101976965) true).map Grid.toRows)
private def box12112_19_gram26_right : Option (Grid 12) := box12112_19_gram26_rightRows.map Grid.ofRows
private theorem box12112_19_gram26_right_eq : splitChild? row12112Orientation.signs box12112_19_gram26_run0 0 0 2 3 (45323101976965) true = box12112_19_gram26_right := by decide +kernel

private def box12112_19_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram26_left.bind (run row12112Orientation.signs 22 0x9286869592859563958293626532639892869362863263989286936286326398936292879286728353828632))).map Grid.toRows)
private def box12112_19_gram27_run0 : Option (Grid 12) := box12112_19_gram27_run0Rows.map Grid.ofRows
private theorem box12112_19_gram27_run0_eq : (box12112_19_gram26_left.bind (run row12112Orientation.signs 22 0x9286869592859563958293626532639892869362863263989286936286326398936292879286728353828632)) = box12112_19_gram27_run0 := by decide +kernel

private theorem box12112_19_gram27_run : box12112_19_gram26_left.bind (run row12112Orientation.signs 22 0x9286869592859563958293626532639892869362863263989286936286326398936292879286728353828632) = box12112_19_gram27_run0 :=
  box12112_19_gram27_run0_eq

def box12112_19_gram27 : Tree 12 := .close 22 0x9286869592859563958293626532639892869362863263989286936286326398936292879286728353828632
private theorem box12112_19_gram27_checked : box12112_19_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram26_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram27_run (by decide +kernel)

private def box12112_19_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram26_right.bind (run row12112Orientation.signs 14 0x95636592958295629362927163989286728393628632653292712130))).map Grid.toRows)
private def box12112_19_gram28_run0 : Option (Grid 12) := box12112_19_gram28_run0Rows.map Grid.ofRows
private theorem box12112_19_gram28_run0_eq : (box12112_19_gram26_right.bind (run row12112Orientation.signs 14 0x95636592958295629362927163989286728393628632653292712130)) = box12112_19_gram28_run0 := by decide +kernel

private theorem box12112_19_gram28_run : box12112_19_gram26_right.bind (run row12112Orientation.signs 14 0x95636592958295629362927163989286728393628632653292712130) = box12112_19_gram28_run0 :=
  box12112_19_gram28_run0_eq

def box12112_19_gram28 : Tree 12 := .close 14 0x95636592958295629362927163989286728393628632653292712130
private theorem box12112_19_gram28_checked : box12112_19_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram26_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram28_run (by decide +kernel)

def box12112_19_gram26 : Tree 12 := .split 1 0x7283 2 3 (45323101976965) box12112_19_gram27 box12112_19_gram28
private theorem box12112_19_gram26_checked : box12112_19_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram26_run box12112_19_gram26_left_eq box12112_19_gram26_right_eq box12112_19_gram27_checked box12112_19_gram28_checked

private theorem box12112_19_gram29_run : box12112_19_gram25_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram25_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram25_right

private def box12112_19_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram25_right 0 0 2 3 (45323101976965) false).map Grid.toRows)
private def box12112_19_gram29_left : Option (Grid 12) := box12112_19_gram29_leftRows.map Grid.ofRows
private theorem box12112_19_gram29_left_eq : splitChild? row12112Orientation.signs box12112_19_gram25_right 0 0 2 3 (45323101976965) false = box12112_19_gram29_left := by decide +kernel

private def box12112_19_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram25_right 0 0 2 3 (45323101976965) true).map Grid.toRows)
private def box12112_19_gram29_right : Option (Grid 12) := box12112_19_gram29_rightRows.map Grid.ofRows
private theorem box12112_19_gram29_right_eq : splitChild? row12112Orientation.signs box12112_19_gram25_right 0 0 2 3 (45323101976965) true = box12112_19_gram29_right := by decide +kernel

private def box12112_19_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram29_left.bind (run row12112Orientation.signs 14 0x82969276768392839362639893628632639893629287928672838632))).map Grid.toRows)
private def box12112_19_gram30_run0 : Option (Grid 12) := box12112_19_gram30_run0Rows.map Grid.ofRows
private theorem box12112_19_gram30_run0_eq : (box12112_19_gram29_left.bind (run row12112Orientation.signs 14 0x82969276768392839362639893628632639893629287928672838632)) = box12112_19_gram30_run0 := by decide +kernel

private theorem box12112_19_gram30_run : box12112_19_gram29_left.bind (run row12112Orientation.signs 14 0x82969276768392839362639893628632639893629287928672838632) = box12112_19_gram30_run0 :=
  box12112_19_gram30_run0_eq

def box12112_19_gram30 : Tree 12 := .close 14 0x82969276768392839362639893628632639893629287928672838632
private theorem box12112_19_gram30_checked : box12112_19_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram29_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram30_run (by decide +kernel)

private def box12112_19_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram29_right.bind (run row12112Orientation.signs 22 0x9285926565939563958265829382538293628632653263988296928393629271928672839182863281322130))).map Grid.toRows)
private def box12112_19_gram31_run0 : Option (Grid 12) := box12112_19_gram31_run0Rows.map Grid.ofRows
private theorem box12112_19_gram31_run0_eq : (box12112_19_gram29_right.bind (run row12112Orientation.signs 22 0x9285926565939563958265829382538293628632653263988296928393629271928672839182863281322130)) = box12112_19_gram31_run0 := by decide +kernel

private theorem box12112_19_gram31_run : box12112_19_gram29_right.bind (run row12112Orientation.signs 22 0x9285926565939563958265829382538293628632653263988296928393629271928672839182863281322130) = box12112_19_gram31_run0 :=
  box12112_19_gram31_run0_eq

def box12112_19_gram31 : Tree 12 := .close 22 0x9285926565939563958265829382538293628632653263988296928393629271928672839182863281322130
private theorem box12112_19_gram31_checked : box12112_19_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram29_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram31_run (by decide +kernel)

def box12112_19_gram29 : Tree 12 := .split 0 0x0 2 3 (45323101976965) box12112_19_gram30 box12112_19_gram31
private theorem box12112_19_gram29_checked : box12112_19_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram29_run box12112_19_gram29_left_eq box12112_19_gram29_right_eq box12112_19_gram30_checked box12112_19_gram31_checked

def box12112_19_gram25 : Tree 12 := .split 1 0x8673 2 8 (-91742702424733) box12112_19_gram26 box12112_19_gram29
private theorem box12112_19_gram25_checked : box12112_19_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram25_run box12112_19_gram25_left_eq box12112_19_gram25_right_eq box12112_19_gram26_checked box12112_19_gram29_checked

private def box12112_19_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram24_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_19_gram32_run0 : Option (Grid 12) := box12112_19_gram32_run0Rows.map Grid.ofRows
private theorem box12112_19_gram32_run0_eq : (box12112_19_gram24_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_19_gram32_run0 := by decide +kernel

private theorem box12112_19_gram32_run : box12112_19_gram24_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_19_gram32_run0 :=
  box12112_19_gram32_run0_eq

private def box12112_19_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram32_run0 0 0 2 8 (-91742702424733) false).map Grid.toRows)
private def box12112_19_gram32_left : Option (Grid 12) := box12112_19_gram32_leftRows.map Grid.ofRows
private theorem box12112_19_gram32_left_eq : splitChild? row12112Orientation.signs box12112_19_gram32_run0 0 0 2 8 (-91742702424733) false = box12112_19_gram32_left := by decide +kernel

private def box12112_19_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram32_run0 0 0 2 8 (-91742702424733) true).map Grid.toRows)
private def box12112_19_gram32_right : Option (Grid 12) := box12112_19_gram32_rightRows.map Grid.ofRows
private theorem box12112_19_gram32_right_eq : splitChild? row12112Orientation.signs box12112_19_gram32_run0 0 0 2 8 (-91742702424733) true = box12112_19_gram32_right := by decide +kernel

private theorem box12112_19_gram33_run : box12112_19_gram32_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram32_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram32_left

private def box12112_19_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram32_left 0 0 2 3 (45323101976965) false).map Grid.toRows)
private def box12112_19_gram33_left : Option (Grid 12) := box12112_19_gram33_leftRows.map Grid.ofRows
private theorem box12112_19_gram33_left_eq : splitChild? row12112Orientation.signs box12112_19_gram32_left 0 0 2 3 (45323101976965) false = box12112_19_gram33_left := by decide +kernel

private def box12112_19_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram32_left 0 0 2 3 (45323101976965) true).map Grid.toRows)
private def box12112_19_gram33_right : Option (Grid 12) := box12112_19_gram33_rightRows.map Grid.ofRows
private theorem box12112_19_gram33_right_eq : splitChild? row12112Orientation.signs box12112_19_gram32_left 0 0 2 3 (45323101976965) true = box12112_19_gram33_right := by decide +kernel

private def box12112_19_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram33_left.bind (run row12112Orientation.signs 2 0x92877283))).map Grid.toRows)
private def box12112_19_gram34_run0 : Option (Grid 12) := box12112_19_gram34_run0Rows.map Grid.ofRows
private theorem box12112_19_gram34_run0_eq : (box12112_19_gram33_left.bind (run row12112Orientation.signs 2 0x92877283)) = box12112_19_gram34_run0 := by decide +kernel

private theorem box12112_19_gram34_run : box12112_19_gram33_left.bind (run row12112Orientation.signs 2 0x92877283) = box12112_19_gram34_run0 :=
  box12112_19_gram34_run0_eq

private def box12112_19_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram34_run0 0 0 3 6 (-89879161016812) false).map Grid.toRows)
private def box12112_19_gram34_left : Option (Grid 12) := box12112_19_gram34_leftRows.map Grid.ofRows
private theorem box12112_19_gram34_left_eq : splitChild? row12112Orientation.signs box12112_19_gram34_run0 0 0 3 6 (-89879161016812) false = box12112_19_gram34_left := by decide +kernel

private def box12112_19_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram34_run0 0 0 3 6 (-89879161016812) true).map Grid.toRows)
private def box12112_19_gram34_right : Option (Grid 12) := box12112_19_gram34_rightRows.map Grid.ofRows
private theorem box12112_19_gram34_right_eq : splitChild? row12112Orientation.signs box12112_19_gram34_run0 0 0 3 6 (-89879161016812) true = box12112_19_gram34_right := by decide +kernel

private def box12112_19_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram34_left.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532))).map Grid.toRows)
private def box12112_19_gram35_run0 : Option (Grid 12) := box12112_19_gram35_run0Rows.map Grid.ofRows
private theorem box12112_19_gram35_run0_eq : (box12112_19_gram34_left.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532)) = box12112_19_gram35_run0 := by decide +kernel

private theorem box12112_19_gram35_run : box12112_19_gram34_left.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532) = box12112_19_gram35_run0 :=
  box12112_19_gram35_run0_eq

def box12112_19_gram35 : Tree 12 := .close 7 0x6398936595829362928686326532
private theorem box12112_19_gram35_checked : box12112_19_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram34_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram35_run (by decide +kernel)

private theorem box12112_19_gram36_run : box12112_19_gram34_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram34_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram34_right

private def box12112_19_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram34_right 0 0 2 8 (-103056266092061) false).map Grid.toRows)
private def box12112_19_gram36_left : Option (Grid 12) := box12112_19_gram36_leftRows.map Grid.ofRows
private theorem box12112_19_gram36_left_eq : splitChild? row12112Orientation.signs box12112_19_gram34_right 0 0 2 8 (-103056266092061) false = box12112_19_gram36_left := by decide +kernel

private def box12112_19_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram34_right 0 0 2 8 (-103056266092061) true).map Grid.toRows)
private def box12112_19_gram36_right : Option (Grid 12) := box12112_19_gram36_rightRows.map Grid.ofRows
private theorem box12112_19_gram36_right_eq : splitChild? row12112Orientation.signs box12112_19_gram34_right 0 0 2 8 (-103056266092061) true = box12112_19_gram36_right := by decide +kernel

private def box12112_19_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram36_left.bind (run row12112Orientation.signs 9 0x729692869285768372839563658253828632))).map Grid.toRows)
private def box12112_19_gram37_run0 : Option (Grid 12) := box12112_19_gram37_run0Rows.map Grid.ofRows
private theorem box12112_19_gram37_run0_eq : (box12112_19_gram36_left.bind (run row12112Orientation.signs 9 0x729692869285768372839563658253828632)) = box12112_19_gram37_run0 := by decide +kernel

private theorem box12112_19_gram37_run : box12112_19_gram36_left.bind (run row12112Orientation.signs 9 0x729692869285768372839563658253828632) = box12112_19_gram37_run0 :=
  box12112_19_gram37_run0_eq

def box12112_19_gram37 : Tree 12 := .close 9 0x729692869285768372839563658253828632
private theorem box12112_19_gram37_checked : box12112_19_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram36_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram37_run (by decide +kernel)

private def box12112_19_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram36_right.bind (run row12112Orientation.signs 9 0x829692869276928576839563658253828632))).map Grid.toRows)
private def box12112_19_gram38_run0 : Option (Grid 12) := box12112_19_gram38_run0Rows.map Grid.ofRows
private theorem box12112_19_gram38_run0_eq : (box12112_19_gram36_right.bind (run row12112Orientation.signs 9 0x829692869276928576839563658253828632)) = box12112_19_gram38_run0 := by decide +kernel

private theorem box12112_19_gram38_run : box12112_19_gram36_right.bind (run row12112Orientation.signs 9 0x829692869276928576839563658253828632) = box12112_19_gram38_run0 :=
  box12112_19_gram38_run0_eq

def box12112_19_gram38 : Tree 12 := .close 9 0x829692869276928576839563658253828632
private theorem box12112_19_gram38_checked : box12112_19_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram36_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram38_run (by decide +kernel)

def box12112_19_gram36 : Tree 12 := .split 0 0x0 2 8 (-103056266092061) box12112_19_gram37 box12112_19_gram38
private theorem box12112_19_gram36_checked : box12112_19_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram34_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram36_run box12112_19_gram36_left_eq box12112_19_gram36_right_eq box12112_19_gram37_checked box12112_19_gram38_checked

def box12112_19_gram34 : Tree 12 := .split 2 0x92877283 3 6 (-89879161016812) box12112_19_gram35 box12112_19_gram36
private theorem box12112_19_gram34_checked : box12112_19_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram33_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram34_run box12112_19_gram34_left_eq box12112_19_gram34_right_eq box12112_19_gram35_checked box12112_19_gram36_checked

private def box12112_19_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram33_right.bind (run row12112Orientation.signs 13 0x9271918281328163817371326130928672835382863260322130))).map Grid.toRows)
private def box12112_19_gram39_run0 : Option (Grid 12) := box12112_19_gram39_run0Rows.map Grid.ofRows
private theorem box12112_19_gram39_run0_eq : (box12112_19_gram33_right.bind (run row12112Orientation.signs 13 0x9271918281328163817371326130928672835382863260322130)) = box12112_19_gram39_run0 := by decide +kernel

private theorem box12112_19_gram39_run : box12112_19_gram33_right.bind (run row12112Orientation.signs 13 0x9271918281328163817371326130928672835382863260322130) = box12112_19_gram39_run0 :=
  box12112_19_gram39_run0_eq

private def box12112_19_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram39_run0 0 0 3 6 (-89879161016812) false).map Grid.toRows)
private def box12112_19_gram39_left : Option (Grid 12) := box12112_19_gram39_leftRows.map Grid.ofRows
private theorem box12112_19_gram39_left_eq : splitChild? row12112Orientation.signs box12112_19_gram39_run0 0 0 3 6 (-89879161016812) false = box12112_19_gram39_left := by decide +kernel

private def box12112_19_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram39_run0 0 0 3 6 (-89879161016812) true).map Grid.toRows)
private def box12112_19_gram39_right : Option (Grid 12) := box12112_19_gram39_rightRows.map Grid.ofRows
private theorem box12112_19_gram39_right_eq : splitChild? row12112Orientation.signs box12112_19_gram39_run0 0 0 3 6 (-89879161016812) true = box12112_19_gram39_right := by decide +kernel

private def box12112_19_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram39_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532))).map Grid.toRows)
private def box12112_19_gram40_run0 : Option (Grid 12) := box12112_19_gram40_run0Rows.map Grid.ofRows
private theorem box12112_19_gram40_run0_eq : (box12112_19_gram39_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532)) = box12112_19_gram40_run0 := by decide +kernel

private theorem box12112_19_gram40_run : box12112_19_gram39_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532) = box12112_19_gram40_run0 :=
  box12112_19_gram40_run0_eq

def box12112_19_gram40 : Tree 12 := .close 9 0x928692769285768395639562936286326532
private theorem box12112_19_gram40_checked : box12112_19_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram39_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram40_run (by decide +kernel)

private def box12112_19_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram39_right.bind (run row12112Orientation.signs 12 0x928686959285956395829562936292719182928686326532))).map Grid.toRows)
private def box12112_19_gram41_run0 : Option (Grid 12) := box12112_19_gram41_run0Rows.map Grid.ofRows
private theorem box12112_19_gram41_run0_eq : (box12112_19_gram39_right.bind (run row12112Orientation.signs 12 0x928686959285956395829562936292719182928686326532)) = box12112_19_gram41_run0 := by decide +kernel

private theorem box12112_19_gram41_run : box12112_19_gram39_right.bind (run row12112Orientation.signs 12 0x928686959285956395829562936292719182928686326532) = box12112_19_gram41_run0 :=
  box12112_19_gram41_run0_eq

def box12112_19_gram41 : Tree 12 := .close 12 0x928686959285956395829562936292719182928686326532
private theorem box12112_19_gram41_checked : box12112_19_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram39_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram41_run (by decide +kernel)

def box12112_19_gram39 : Tree 12 := .split 13 0x9271918281328163817371326130928672835382863260322130 3 6 (-89879161016812) box12112_19_gram40 box12112_19_gram41
private theorem box12112_19_gram39_checked : box12112_19_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram33_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram39_run box12112_19_gram39_left_eq box12112_19_gram39_right_eq box12112_19_gram40_checked box12112_19_gram41_checked

def box12112_19_gram33 : Tree 12 := .split 0 0x0 2 3 (45323101976965) box12112_19_gram34 box12112_19_gram39
private theorem box12112_19_gram33_checked : box12112_19_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram32_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram33_run box12112_19_gram33_left_eq box12112_19_gram33_right_eq box12112_19_gram34_checked box12112_19_gram39_checked

private def box12112_19_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram32_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_19_gram42_run0 : Option (Grid 12) := box12112_19_gram42_run0Rows.map Grid.ofRows
private theorem box12112_19_gram42_run0_eq : (box12112_19_gram32_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_19_gram42_run0 := by decide +kernel

private theorem box12112_19_gram42_run : box12112_19_gram32_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_19_gram42_run0 :=
  box12112_19_gram42_run0_eq

private def box12112_19_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram42_run0 0 0 2 3 (45323101976965) false).map Grid.toRows)
private def box12112_19_gram42_left : Option (Grid 12) := box12112_19_gram42_leftRows.map Grid.ofRows
private theorem box12112_19_gram42_left_eq : splitChild? row12112Orientation.signs box12112_19_gram42_run0 0 0 2 3 (45323101976965) false = box12112_19_gram42_left := by decide +kernel

private def box12112_19_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram42_run0 0 0 2 3 (45323101976965) true).map Grid.toRows)
private def box12112_19_gram42_right : Option (Grid 12) := box12112_19_gram42_rightRows.map Grid.ofRows
private theorem box12112_19_gram42_right_eq : splitChild? row12112Orientation.signs box12112_19_gram42_run0 0 0 2 3 (45323101976965) true = box12112_19_gram42_right := by decide +kernel

private def box12112_19_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram42_left.bind (run row12112Orientation.signs 28 0x8164648384328431431042314031431042106132438140318132438121808132218081638153513251638632512050628652653261322130))).map Grid.toRows)
private def box12112_19_gram43_run0 : Option (Grid 12) := box12112_19_gram43_run0Rows.map Grid.ofRows
private theorem box12112_19_gram43_run0_eq : (box12112_19_gram42_left.bind (run row12112Orientation.signs 28 0x8164648384328431431042314031431042106132438140318132438121808132218081638153513251638632512050628652653261322130)) = box12112_19_gram43_run0 := by decide +kernel

private theorem box12112_19_gram43_run : box12112_19_gram42_left.bind (run row12112Orientation.signs 28 0x8164648384328431431042314031431042106132438140318132438121808132218081638153513251638632512050628652653261322130) = box12112_19_gram43_run0 :=
  box12112_19_gram43_run0_eq

def box12112_19_gram43 : Tree 12 := .close 28 0x8164648384328431431042314031431042106132438140318132438121808132218081638153513251638632512050628652653261322130
private theorem box12112_19_gram43_checked : box12112_19_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram42_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram43_run (by decide +kernel)

private def box12112_19_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram42_right.bind (run row12112Orientation.signs 18 0x619491846482814284324281843143214310421040314310403161324381612081322130))).map Grid.toRows)
private def box12112_19_gram44_run0 : Option (Grid 12) := box12112_19_gram44_run0Rows.map Grid.ofRows
private theorem box12112_19_gram44_run0_eq : (box12112_19_gram42_right.bind (run row12112Orientation.signs 18 0x619491846482814284324281843143214310421040314310403161324381612081322130)) = box12112_19_gram44_run0 := by decide +kernel

private theorem box12112_19_gram44_run : box12112_19_gram42_right.bind (run row12112Orientation.signs 18 0x619491846482814284324281843143214310421040314310403161324381612081322130) = box12112_19_gram44_run0 :=
  box12112_19_gram44_run0_eq

def box12112_19_gram44 : Tree 12 := .close 18 0x619491846482814284324281843143214310421040314310403161324381612081322130
private theorem box12112_19_gram44_checked : box12112_19_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram42_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram44_run (by decide +kernel)

def box12112_19_gram42 : Tree 12 := .split 1 0x4285 2 3 (45323101976965) box12112_19_gram43 box12112_19_gram44
private theorem box12112_19_gram42_checked : box12112_19_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram32_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram42_run box12112_19_gram42_left_eq box12112_19_gram42_right_eq box12112_19_gram43_checked box12112_19_gram44_checked

def box12112_19_gram32 : Tree 12 := .split 2 0x86736130 2 8 (-91742702424733) box12112_19_gram33 box12112_19_gram42
private theorem box12112_19_gram32_checked : box12112_19_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram32_run box12112_19_gram32_left_eq box12112_19_gram32_right_eq box12112_19_gram33_checked box12112_19_gram42_checked

def box12112_19_gram24 : Tree 12 := .split 1 0x6032 3 6 (-101773617145798) box12112_19_gram25 box12112_19_gram32
private theorem box12112_19_gram24_checked : box12112_19_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram23_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram24_run box12112_19_gram24_left_eq box12112_19_gram24_right_eq box12112_19_gram25_checked box12112_19_gram32_checked

private def box12112_19_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram23_right.bind (run row12112Orientation.signs 10 0x3260213072836532603232608673863260326320))).map Grid.toRows)
private def box12112_19_gram45_run0 : Option (Grid 12) := box12112_19_gram45_run0Rows.map Grid.ofRows
private theorem box12112_19_gram45_run0_eq : (box12112_19_gram23_right.bind (run row12112Orientation.signs 10 0x3260213072836532603232608673863260326320)) = box12112_19_gram45_run0 := by decide +kernel

private theorem box12112_19_gram45_run : box12112_19_gram23_right.bind (run row12112Orientation.signs 10 0x3260213072836532603232608673863260326320) = box12112_19_gram45_run0 :=
  box12112_19_gram45_run0_eq

private def box12112_19_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram45_run0 0 0 2 8 (-91742702424733) false).map Grid.toRows)
private def box12112_19_gram45_left : Option (Grid 12) := box12112_19_gram45_leftRows.map Grid.ofRows
private theorem box12112_19_gram45_left_eq : splitChild? row12112Orientation.signs box12112_19_gram45_run0 0 0 2 8 (-91742702424733) false = box12112_19_gram45_left := by decide +kernel

private def box12112_19_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram45_run0 0 0 2 8 (-91742702424733) true).map Grid.toRows)
private def box12112_19_gram45_right : Option (Grid 12) := box12112_19_gram45_rightRows.map Grid.ofRows
private theorem box12112_19_gram45_right_eq : splitChild? row12112Orientation.signs box12112_19_gram45_run0 0 0 2 8 (-91742702424733) true = box12112_19_gram45_right := by decide +kernel

private def box12112_19_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram45_left.bind (run row12112Orientation.signs 12 0x927692859563659295829562936292719286768372838632))).map Grid.toRows)
private def box12112_19_gram46_run0 : Option (Grid 12) := box12112_19_gram46_run0Rows.map Grid.ofRows
private theorem box12112_19_gram46_run0_eq : (box12112_19_gram45_left.bind (run row12112Orientation.signs 12 0x927692859563659295829562936292719286768372838632)) = box12112_19_gram46_run0 := by decide +kernel

private theorem box12112_19_gram46_run : box12112_19_gram45_left.bind (run row12112Orientation.signs 12 0x927692859563659295829562936292719286768372838632) = box12112_19_gram46_run0 :=
  box12112_19_gram46_run0_eq

def box12112_19_gram46 : Tree 12 := .close 12 0x927692859563659295829562936292719286768372838632
private theorem box12112_19_gram46_checked : box12112_19_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram45_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram46_run (by decide +kernel)

private theorem box12112_19_gram47_run : box12112_19_gram45_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram45_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram45_right

private def box12112_19_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram45_right 0 0 2 3 (85854084676358) false).map Grid.toRows)
private def box12112_19_gram47_left : Option (Grid 12) := box12112_19_gram47_leftRows.map Grid.ofRows
private theorem box12112_19_gram47_left_eq : splitChild? row12112Orientation.signs box12112_19_gram45_right 0 0 2 3 (85854084676358) false = box12112_19_gram47_left := by decide +kernel

private def box12112_19_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram45_right 0 0 2 3 (85854084676358) true).map Grid.toRows)
private def box12112_19_gram47_right : Option (Grid 12) := box12112_19_gram47_rightRows.map Grid.ofRows
private theorem box12112_19_gram47_right_eq : splitChild? row12112Orientation.signs box12112_19_gram45_right 0 0 2 3 (85854084676358) true = box12112_19_gram47_right := by decide +kernel

private def box12112_19_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram47_left.bind (run row12112Orientation.signs 17 0x92869276928576837283956286526598829695629271728371839182653281322130))).map Grid.toRows)
private def box12112_19_gram48_run0 : Option (Grid 12) := box12112_19_gram48_run0Rows.map Grid.ofRows
private theorem box12112_19_gram48_run0_eq : (box12112_19_gram47_left.bind (run row12112Orientation.signs 17 0x92869276928576837283956286526598829695629271728371839182653281322130)) = box12112_19_gram48_run0 := by decide +kernel

private theorem box12112_19_gram48_run : box12112_19_gram47_left.bind (run row12112Orientation.signs 17 0x92869276928576837283956286526598829695629271728371839182653281322130) = box12112_19_gram48_run0 :=
  box12112_19_gram48_run0_eq

def box12112_19_gram48 : Tree 12 := .close 17 0x92869276928576837283956286526598829695629271728371839182653281322130
private theorem box12112_19_gram48_checked : box12112_19_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram47_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram48_run (by decide +kernel)

private def box12112_19_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram47_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130))).map Grid.toRows)
private def box12112_19_gram49_run0 : Option (Grid 12) := box12112_19_gram49_run0Rows.map Grid.ofRows
private theorem box12112_19_gram49_run0_eq : (box12112_19_gram47_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130)) = box12112_19_gram49_run0 := by decide +kernel

private theorem box12112_19_gram49_run : box12112_19_gram47_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130) = box12112_19_gram49_run0 :=
  box12112_19_gram49_run0_eq

def box12112_19_gram49 : Tree 12 := .close 11 0x92869276928576837283726395628632653292712130
private theorem box12112_19_gram49_checked : box12112_19_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram47_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram49_run (by decide +kernel)

def box12112_19_gram47 : Tree 12 := .split 0 0x0 2 3 (85854084676358) box12112_19_gram48 box12112_19_gram49
private theorem box12112_19_gram47_checked : box12112_19_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram45_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram47_run box12112_19_gram47_left_eq box12112_19_gram47_right_eq box12112_19_gram48_checked box12112_19_gram49_checked

def box12112_19_gram45 : Tree 12 := .split 10 0x3260213072836532603232608673863260326320 2 8 (-91742702424733) box12112_19_gram46 box12112_19_gram47
private theorem box12112_19_gram45_checked : box12112_19_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram23_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram45_run box12112_19_gram45_left_eq box12112_19_gram45_right_eq box12112_19_gram46_checked box12112_19_gram47_checked

def box12112_19_gram23 : Tree 12 := .split 0 0x0 2 3 (66784883533162) box12112_19_gram24 box12112_19_gram45
private theorem box12112_19_gram23_checked : box12112_19_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram22_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram23_run box12112_19_gram23_left_eq box12112_19_gram23_right_eq box12112_19_gram24_checked box12112_19_gram45_checked

private def box12112_19_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram22_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_19_gram50_run0 : Option (Grid 12) := box12112_19_gram50_run0Rows.map Grid.ofRows
private theorem box12112_19_gram50_run0_eq : (box12112_19_gram22_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_19_gram50_run0 := by decide +kernel

private theorem box12112_19_gram50_run : box12112_19_gram22_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_19_gram50_run0 :=
  box12112_19_gram50_run0_eq

private def box12112_19_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram50_run0 0 0 2 3 (66784883533162) false).map Grid.toRows)
private def box12112_19_gram50_left : Option (Grid 12) := box12112_19_gram50_leftRows.map Grid.ofRows
private theorem box12112_19_gram50_left_eq : splitChild? row12112Orientation.signs box12112_19_gram50_run0 0 0 2 3 (66784883533162) false = box12112_19_gram50_left := by decide +kernel

private def box12112_19_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram50_run0 0 0 2 3 (66784883533162) true).map Grid.toRows)
private def box12112_19_gram50_right : Option (Grid 12) := box12112_19_gram50_rightRows.map Grid.ofRows
private theorem box12112_19_gram50_right_eq : splitChild? row12112Orientation.signs box12112_19_gram50_run0 0 0 2 3 (66784883533162) true = box12112_19_gram50_right := by decide +kernel

private def box12112_19_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram50_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_19_gram51_run0 : Option (Grid 12) := box12112_19_gram51_run0Rows.map Grid.ofRows
private theorem box12112_19_gram51_run0_eq : (box12112_19_gram50_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_19_gram51_run0 := by decide +kernel

private theorem box12112_19_gram51_run : box12112_19_gram50_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_19_gram51_run0 :=
  box12112_19_gram51_run0_eq

private def box12112_19_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram51_run0 0 0 3 6 (-101773617145798) false).map Grid.toRows)
private def box12112_19_gram51_left : Option (Grid 12) := box12112_19_gram51_leftRows.map Grid.ofRows
private theorem box12112_19_gram51_left_eq : splitChild? row12112Orientation.signs box12112_19_gram51_run0 0 0 3 6 (-101773617145798) false = box12112_19_gram51_left := by decide +kernel

private def box12112_19_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram51_run0 0 0 3 6 (-101773617145798) true).map Grid.toRows)
private def box12112_19_gram51_right : Option (Grid 12) := box12112_19_gram51_rightRows.map Grid.ofRows
private theorem box12112_19_gram51_right_eq : splitChild? row12112Orientation.signs box12112_19_gram51_run0 0 0 3 6 (-101773617145798) true = box12112_19_gram51_right := by decide +kernel

private theorem box12112_19_gram52_run : box12112_19_gram51_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram51_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram51_left

private def box12112_19_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram51_left 0 0 2 8 (-46488447755423) false).map Grid.toRows)
private def box12112_19_gram52_left : Option (Grid 12) := box12112_19_gram52_leftRows.map Grid.ofRows
private theorem box12112_19_gram52_left_eq : splitChild? row12112Orientation.signs box12112_19_gram51_left 0 0 2 8 (-46488447755423) false = box12112_19_gram52_left := by decide +kernel

private def box12112_19_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram51_left 0 0 2 8 (-46488447755423) true).map Grid.toRows)
private def box12112_19_gram52_right : Option (Grid 12) := box12112_19_gram52_rightRows.map Grid.ofRows
private theorem box12112_19_gram52_right_eq : splitChild? row12112Orientation.signs box12112_19_gram51_left 0 0 2 8 (-46488447755423) true = box12112_19_gram52_right := by decide +kernel

private theorem box12112_19_gram53_run : box12112_19_gram52_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram52_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram52_left

private def box12112_19_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram52_left 0 0 2 3 (45323101976965) false).map Grid.toRows)
private def box12112_19_gram53_left : Option (Grid 12) := box12112_19_gram53_leftRows.map Grid.ofRows
private theorem box12112_19_gram53_left_eq : splitChild? row12112Orientation.signs box12112_19_gram52_left 0 0 2 3 (45323101976965) false = box12112_19_gram53_left := by decide +kernel

private def box12112_19_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram52_left 0 0 2 3 (45323101976965) true).map Grid.toRows)
private def box12112_19_gram53_right : Option (Grid 12) := box12112_19_gram53_rightRows.map Grid.ofRows
private theorem box12112_19_gram53_right_eq : splitChild? row12112Orientation.signs box12112_19_gram52_left 0 0 2 3 (45323101976965) true = box12112_19_gram53_right := by decide +kernel

private def box12112_19_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram53_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283807393628132703292712180928672838652653281322130))).map Grid.toRows)
private def box12112_19_gram54_run0 : Option (Grid 12) := box12112_19_gram54_run0Rows.map Grid.ofRows
private theorem box12112_19_gram54_run0_eq : (box12112_19_gram53_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283807393628132703292712180928672838652653281322130)) = box12112_19_gram54_run0 := by decide +kernel

private theorem box12112_19_gram54_run : box12112_19_gram53_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283807393628132703292712180928672838652653281322130) = box12112_19_gram54_run0 :=
  box12112_19_gram54_run0_eq

def box12112_19_gram54 : Tree 12 := .close 18 0x843184214321218042989283807393628132703292712180928672838652653281322130
private theorem box12112_19_gram54_checked : box12112_19_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram53_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram54_run (by decide +kernel)

private def box12112_19_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram53_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_19_gram55_run0 : Option (Grid 12) := box12112_19_gram55_run0Rows.map Grid.ofRows
private theorem box12112_19_gram55_run0_eq : (box12112_19_gram53_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_19_gram55_run0 := by decide +kernel

private theorem box12112_19_gram55_run : box12112_19_gram53_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_19_gram55_run0 :=
  box12112_19_gram55_run0_eq

def box12112_19_gram55 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_19_gram55_checked : box12112_19_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram53_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram55_run (by decide +kernel)

def box12112_19_gram53 : Tree 12 := .split 0 0x0 2 3 (45323101976965) box12112_19_gram54 box12112_19_gram55
private theorem box12112_19_gram53_checked : box12112_19_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram52_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram53_run box12112_19_gram53_left_eq box12112_19_gram53_right_eq box12112_19_gram54_checked box12112_19_gram55_checked

private def box12112_19_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram52_right.bind (run row12112Orientation.signs 9 0x429892839362928393759582758292857283))).map Grid.toRows)
private def box12112_19_gram56_run0 : Option (Grid 12) := box12112_19_gram56_run0Rows.map Grid.ofRows
private theorem box12112_19_gram56_run0_eq : (box12112_19_gram52_right.bind (run row12112Orientation.signs 9 0x429892839362928393759582758292857283)) = box12112_19_gram56_run0 := by decide +kernel

private theorem box12112_19_gram56_run : box12112_19_gram52_right.bind (run row12112Orientation.signs 9 0x429892839362928393759582758292857283) = box12112_19_gram56_run0 :=
  box12112_19_gram56_run0_eq

private def box12112_19_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram56_run0 0 0 2 3 (45323101976965) false).map Grid.toRows)
private def box12112_19_gram56_left : Option (Grid 12) := box12112_19_gram56_leftRows.map Grid.ofRows
private theorem box12112_19_gram56_left_eq : splitChild? row12112Orientation.signs box12112_19_gram56_run0 0 0 2 3 (45323101976965) false = box12112_19_gram56_left := by decide +kernel

private def box12112_19_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram56_run0 0 0 2 3 (45323101976965) true).map Grid.toRows)
private def box12112_19_gram56_right : Option (Grid 12) := box12112_19_gram56_rightRows.map Grid.ofRows
private theorem box12112_19_gram56_right_eq : splitChild? row12112Orientation.signs box12112_19_gram56_run0 0 0 2 3 (45323101976965) true = box12112_19_gram56_right := by decide +kernel

private def box12112_19_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram56_left.bind (run row12112Orientation.signs 5 0x84318421432121808132))).map Grid.toRows)
private def box12112_19_gram57_run0 : Option (Grid 12) := box12112_19_gram57_run0Rows.map Grid.ofRows
private theorem box12112_19_gram57_run0_eq : (box12112_19_gram56_left.bind (run row12112Orientation.signs 5 0x84318421432121808132)) = box12112_19_gram57_run0 := by decide +kernel

private theorem box12112_19_gram57_run : box12112_19_gram56_left.bind (run row12112Orientation.signs 5 0x84318421432121808132) = box12112_19_gram57_run0 :=
  box12112_19_gram57_run0_eq

def box12112_19_gram57 : Tree 12 := .close 5 0x84318421432121808132
private theorem box12112_19_gram57_checked : box12112_19_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram56_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram57_run (by decide +kernel)

private def box12112_19_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram56_right.bind (run row12112Orientation.signs 5 0x81438432813243212130))).map Grid.toRows)
private def box12112_19_gram58_run0 : Option (Grid 12) := box12112_19_gram58_run0Rows.map Grid.ofRows
private theorem box12112_19_gram58_run0_eq : (box12112_19_gram56_right.bind (run row12112Orientation.signs 5 0x81438432813243212130)) = box12112_19_gram58_run0 := by decide +kernel

private theorem box12112_19_gram58_run : box12112_19_gram56_right.bind (run row12112Orientation.signs 5 0x81438432813243212130) = box12112_19_gram58_run0 :=
  box12112_19_gram58_run0_eq

def box12112_19_gram58 : Tree 12 := .close 5 0x81438432813243212130
private theorem box12112_19_gram58_checked : box12112_19_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram56_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram58_run (by decide +kernel)

def box12112_19_gram56 : Tree 12 := .split 9 0x429892839362928393759582758292857283 2 3 (45323101976965) box12112_19_gram57 box12112_19_gram58
private theorem box12112_19_gram56_checked : box12112_19_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram52_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram56_run box12112_19_gram56_left_eq box12112_19_gram56_right_eq box12112_19_gram57_checked box12112_19_gram58_checked

def box12112_19_gram52 : Tree 12 := .split 0 0x0 2 8 (-46488447755423) box12112_19_gram53 box12112_19_gram56
private theorem box12112_19_gram52_checked : box12112_19_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram51_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram52_run box12112_19_gram52_left_eq box12112_19_gram52_right_eq box12112_19_gram53_checked box12112_19_gram56_checked

private def box12112_19_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram51_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_19_gram59_run0 : Option (Grid 12) := box12112_19_gram59_run0Rows.map Grid.ofRows
private theorem box12112_19_gram59_run0_eq : (box12112_19_gram51_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_19_gram59_run0 := by decide +kernel

private theorem box12112_19_gram59_run : box12112_19_gram51_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_19_gram59_run0 :=
  box12112_19_gram59_run0_eq

private def box12112_19_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram59_run0 0 0 2 8 (-46488447755423) false).map Grid.toRows)
private def box12112_19_gram59_left : Option (Grid 12) := box12112_19_gram59_leftRows.map Grid.ofRows
private theorem box12112_19_gram59_left_eq : splitChild? row12112Orientation.signs box12112_19_gram59_run0 0 0 2 8 (-46488447755423) false = box12112_19_gram59_left := by decide +kernel

private def box12112_19_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram59_run0 0 0 2 8 (-46488447755423) true).map Grid.toRows)
private def box12112_19_gram59_right : Option (Grid 12) := box12112_19_gram59_rightRows.map Grid.ofRows
private theorem box12112_19_gram59_right_eq : splitChild? row12112Orientation.signs box12112_19_gram59_run0 0 0 2 8 (-46488447755423) true = box12112_19_gram59_right := by decide +kernel

private def box12112_19_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram59_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_19_gram60_run0 : Option (Grid 12) := box12112_19_gram60_run0Rows.map Grid.ofRows
private theorem box12112_19_gram60_run0_eq : (box12112_19_gram59_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_19_gram60_run0 := by decide +kernel

private theorem box12112_19_gram60_run : box12112_19_gram59_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_19_gram60_run0 :=
  box12112_19_gram60_run0_eq

private def box12112_19_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram60_run0 0 0 2 3 (45323101976965) false).map Grid.toRows)
private def box12112_19_gram60_left : Option (Grid 12) := box12112_19_gram60_leftRows.map Grid.ofRows
private theorem box12112_19_gram60_left_eq : splitChild? row12112Orientation.signs box12112_19_gram60_run0 0 0 2 3 (45323101976965) false = box12112_19_gram60_left := by decide +kernel

private def box12112_19_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram60_run0 0 0 2 3 (45323101976965) true).map Grid.toRows)
private def box12112_19_gram60_right : Option (Grid 12) := box12112_19_gram60_rightRows.map Grid.ofRows
private theorem box12112_19_gram60_right_eq : splitChild? row12112Orientation.signs box12112_19_gram60_run0 0 0 2 3 (45323101976965) true = box12112_19_gram60_right := by decide +kernel

private def box12112_19_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram60_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130))).map Grid.toRows)
private def box12112_19_gram61_run0 : Option (Grid 12) := box12112_19_gram61_run0Rows.map Grid.ofRows
private theorem box12112_19_gram61_run0_eq : (box12112_19_gram60_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130)) = box12112_19_gram61_run0 := by decide +kernel

private theorem box12112_19_gram61_run : box12112_19_gram60_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130) = box12112_19_gram61_run0 :=
  box12112_19_gram61_run0_eq

def box12112_19_gram61 : Tree 12 := .close 13 0x4321429842859283438184212180429893869286863281322130
private theorem box12112_19_gram61_checked : box12112_19_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram60_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram61_run (by decide +kernel)

private def box12112_19_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram60_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_19_gram62_run0 : Option (Grid 12) := box12112_19_gram62_run0Rows.map Grid.ofRows
private theorem box12112_19_gram62_run0_eq : (box12112_19_gram60_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_19_gram62_run0 := by decide +kernel

private theorem box12112_19_gram62_run : box12112_19_gram60_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_19_gram62_run0 :=
  box12112_19_gram62_run0_eq

def box12112_19_gram62 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_19_gram62_checked : box12112_19_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram60_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram62_run (by decide +kernel)

def box12112_19_gram60 : Tree 12 := .split 1 0x8652 2 3 (45323101976965) box12112_19_gram61 box12112_19_gram62
private theorem box12112_19_gram60_checked : box12112_19_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram60_run box12112_19_gram60_left_eq box12112_19_gram60_right_eq box12112_19_gram61_checked box12112_19_gram62_checked

private def box12112_19_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram59_right.bind (run row12112Orientation.signs 22 0x8431842143212180813242988193928391839382936292839286937575628632428576837283958253828652))).map Grid.toRows)
private def box12112_19_gram63_run0 : Option (Grid 12) := box12112_19_gram63_run0Rows.map Grid.ofRows
private theorem box12112_19_gram63_run0_eq : (box12112_19_gram59_right.bind (run row12112Orientation.signs 22 0x8431842143212180813242988193928391839382936292839286937575628632428576837283958253828652)) = box12112_19_gram63_run0 := by decide +kernel

private theorem box12112_19_gram63_run : box12112_19_gram59_right.bind (run row12112Orientation.signs 22 0x8431842143212180813242988193928391839382936292839286937575628632428576837283958253828652) = box12112_19_gram63_run0 :=
  box12112_19_gram63_run0_eq

def box12112_19_gram63 : Tree 12 := .close 22 0x8431842143212180813242988193928391839382936292839286937575628632428576837283958253828652
private theorem box12112_19_gram63_checked : box12112_19_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram63_run (by decide +kernel)

def box12112_19_gram59 : Tree 12 := .split 1 0x6532 2 8 (-46488447755423) box12112_19_gram60 box12112_19_gram63
private theorem box12112_19_gram59_checked : box12112_19_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram51_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram59_run box12112_19_gram59_left_eq box12112_19_gram59_right_eq box12112_19_gram60_checked box12112_19_gram63_checked

def box12112_19_gram51 : Tree 12 := .split 1 0x2130 3 6 (-101773617145798) box12112_19_gram52 box12112_19_gram59
private theorem box12112_19_gram51_checked : box12112_19_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram50_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram51_run box12112_19_gram51_left_eq box12112_19_gram51_right_eq box12112_19_gram52_checked box12112_19_gram59_checked

private def box12112_19_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram50_right.bind (run row12112Orientation.signs 6 0x421032602130603232606032))).map Grid.toRows)
private def box12112_19_gram64_run0 : Option (Grid 12) := box12112_19_gram64_run0Rows.map Grid.ofRows
private theorem box12112_19_gram64_run0_eq : (box12112_19_gram50_right.bind (run row12112Orientation.signs 6 0x421032602130603232606032)) = box12112_19_gram64_run0 := by decide +kernel

private theorem box12112_19_gram64_run : box12112_19_gram50_right.bind (run row12112Orientation.signs 6 0x421032602130603232606032) = box12112_19_gram64_run0 :=
  box12112_19_gram64_run0_eq

private def box12112_19_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram64_run0 0 0 2 8 (-46488447755423) false).map Grid.toRows)
private def box12112_19_gram64_left : Option (Grid 12) := box12112_19_gram64_leftRows.map Grid.ofRows
private theorem box12112_19_gram64_left_eq : splitChild? row12112Orientation.signs box12112_19_gram64_run0 0 0 2 8 (-46488447755423) false = box12112_19_gram64_left := by decide +kernel

private def box12112_19_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram64_run0 0 0 2 8 (-46488447755423) true).map Grid.toRows)
private def box12112_19_gram64_right : Option (Grid 12) := box12112_19_gram64_rightRows.map Grid.ofRows
private theorem box12112_19_gram64_right_eq : splitChild? row12112Orientation.signs box12112_19_gram64_run0 0 0 2 8 (-46488447755423) true = box12112_19_gram64_right := by decide +kernel

private theorem box12112_19_gram65_run : box12112_19_gram64_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram64_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram64_left

private def box12112_19_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram64_left 0 0 2 3 (85854084676358) false).map Grid.toRows)
private def box12112_19_gram65_left : Option (Grid 12) := box12112_19_gram65_leftRows.map Grid.ofRows
private theorem box12112_19_gram65_left_eq : splitChild? row12112Orientation.signs box12112_19_gram64_left 0 0 2 3 (85854084676358) false = box12112_19_gram65_left := by decide +kernel

private def box12112_19_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram64_left 0 0 2 3 (85854084676358) true).map Grid.toRows)
private def box12112_19_gram65_right : Option (Grid 12) := box12112_19_gram65_rightRows.map Grid.ofRows
private theorem box12112_19_gram65_right_eq : splitChild? row12112Orientation.signs box12112_19_gram64_left 0 0 2 3 (85854084676358) true = box12112_19_gram65_right := by decide +kernel

private def box12112_19_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram65_left.bind (run row12112Orientation.signs 5 0x84318421432181322130))).map Grid.toRows)
private def box12112_19_gram66_run0 : Option (Grid 12) := box12112_19_gram66_run0Rows.map Grid.ofRows
private theorem box12112_19_gram66_run0_eq : (box12112_19_gram65_left.bind (run row12112Orientation.signs 5 0x84318421432181322130)) = box12112_19_gram66_run0 := by decide +kernel

private theorem box12112_19_gram66_run : box12112_19_gram65_left.bind (run row12112Orientation.signs 5 0x84318421432181322130) = box12112_19_gram66_run0 :=
  box12112_19_gram66_run0_eq

def box12112_19_gram66 : Tree 12 := .close 5 0x84318421432181322130
private theorem box12112_19_gram66_checked : box12112_19_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram65_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram66_run (by decide +kernel)

private def box12112_19_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram65_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320))).map Grid.toRows)
private def box12112_19_gram67_run0 : Option (Grid 12) := box12112_19_gram67_run0Rows.map Grid.ofRows
private theorem box12112_19_gram67_run0_eq : (box12112_19_gram65_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320)) = box12112_19_gram67_run0 := by decide +kernel

private theorem box12112_19_gram67_run : box12112_19_gram65_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320) = box12112_19_gram67_run0 :=
  box12112_19_gram67_run0_eq

def box12112_19_gram67 : Tree 12 := .close 9 0x843184214321326042108132603221306320
private theorem box12112_19_gram67_checked : box12112_19_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram65_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram67_run (by decide +kernel)

def box12112_19_gram65 : Tree 12 := .split 0 0x0 2 3 (85854084676358) box12112_19_gram66 box12112_19_gram67
private theorem box12112_19_gram65_checked : box12112_19_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram64_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram65_run box12112_19_gram65_left_eq box12112_19_gram65_right_eq box12112_19_gram66_checked box12112_19_gram67_checked

private def box12112_19_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram64_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_19_gram68_run0 : Option (Grid 12) := box12112_19_gram68_run0Rows.map Grid.ofRows
private theorem box12112_19_gram68_run0_eq : (box12112_19_gram64_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_19_gram68_run0 := by decide +kernel

private theorem box12112_19_gram68_run : box12112_19_gram64_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_19_gram68_run0 :=
  box12112_19_gram68_run0_eq

def box12112_19_gram68 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_19_gram68_checked : box12112_19_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram64_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram68_run (by decide +kernel)

def box12112_19_gram64 : Tree 12 := .split 6 0x421032602130603232606032 2 8 (-46488447755423) box12112_19_gram65 box12112_19_gram68
private theorem box12112_19_gram64_checked : box12112_19_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram50_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram64_run box12112_19_gram64_left_eq box12112_19_gram64_right_eq box12112_19_gram65_checked box12112_19_gram68_checked

def box12112_19_gram50 : Tree 12 := .split 1 0x4285 2 3 (66784883533162) box12112_19_gram51 box12112_19_gram64
private theorem box12112_19_gram50_checked : box12112_19_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram22_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram50_run box12112_19_gram50_left_eq box12112_19_gram50_right_eq box12112_19_gram51_checked box12112_19_gram64_checked

def box12112_19_gram22 : Tree 12 := .split 1 0x7263 2 8 (-69115575090078) box12112_19_gram23 box12112_19_gram50
private theorem box12112_19_gram22_checked : box12112_19_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram16_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram22_run box12112_19_gram22_left_eq box12112_19_gram22_right_eq box12112_19_gram23_checked box12112_19_gram50_checked

def box12112_19_gram16 : Tree 12 := .split 0 0x0 3 6 (-125562529403770) box12112_19_gram17 box12112_19_gram22
private theorem box12112_19_gram16_checked : box12112_19_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram16_run box12112_19_gram16_left_eq box12112_19_gram16_right_eq box12112_19_gram17_checked box12112_19_gram22_checked

def box12112_19_gram2 : Tree 12 := .split 2 0x32606032 2 8 (-114369829759388) box12112_19_gram3 box12112_19_gram16
theorem box12112_19_gram2_checked : box12112_19_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram2_run box12112_19_gram2_left_eq box12112_19_gram2_right_eq box12112_19_gram3_checked box12112_19_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
