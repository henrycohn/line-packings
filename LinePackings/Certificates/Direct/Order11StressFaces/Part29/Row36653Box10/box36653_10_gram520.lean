module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_10_gram520_run : box36653_10_gram519_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram519_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram519_left

private def box36653_10_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram519_left 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram520_left : Option (Grid 11) := box36653_10_gram520_leftRows.map Grid.ofRows
private theorem box36653_10_gram520_left_eq : splitChild? row36653Orientation.signs box36653_10_gram519_left 0 0 0 5 (173895602054986) false = box36653_10_gram520_left := by decide +kernel

private def box36653_10_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram519_left 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram520_right : Option (Grid 11) := box36653_10_gram520_rightRows.map Grid.ofRows
private theorem box36653_10_gram520_right_eq : splitChild? row36653Orientation.signs box36653_10_gram519_left 0 0 0 5 (173895602054986) true = box36653_10_gram520_right := by decide +kernel

private def box36653_10_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram520_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_10_gram521_run0 : Option (Grid 11) := box36653_10_gram521_run0Rows.map Grid.ofRows
private theorem box36653_10_gram521_run0_eq : (box36653_10_gram520_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_10_gram521_run0 := by decide +kernel

private theorem box36653_10_gram521_run : box36653_10_gram520_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_10_gram521_run0 :=
  box36653_10_gram521_run0_eq

private def box36653_10_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram521_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram521_left : Option (Grid 11) := box36653_10_gram521_leftRows.map Grid.ofRows
private theorem box36653_10_gram521_left_eq : splitChild? row36653Orientation.signs box36653_10_gram521_run0 0 0 0 8 (123794306852360) false = box36653_10_gram521_left := by decide +kernel

private def box36653_10_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram521_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram521_right : Option (Grid 11) := box36653_10_gram521_rightRows.map Grid.ofRows
private theorem box36653_10_gram521_right_eq : splitChild? row36653Orientation.signs box36653_10_gram521_run0 0 0 0 8 (123794306852360) true = box36653_10_gram521_right := by decide +kernel

private theorem box36653_10_gram522_run : box36653_10_gram521_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram521_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram521_left

private def box36653_10_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram521_left 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram522_left : Option (Grid 11) := box36653_10_gram522_leftRows.map Grid.ofRows
private theorem box36653_10_gram522_left_eq : splitChild? row36653Orientation.signs box36653_10_gram521_left 0 0 5 8 (-73693011649734) false = box36653_10_gram522_left := by decide +kernel

private def box36653_10_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram521_left 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram522_right : Option (Grid 11) := box36653_10_gram522_rightRows.map Grid.ofRows
private theorem box36653_10_gram522_right_eq : splitChild? row36653Orientation.signs box36653_10_gram521_left 0 0 5 8 (-73693011649734) true = box36653_10_gram522_right := by decide +kernel

private def box36653_10_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram522_left.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_10_gram523_run0 : Option (Grid 11) := box36653_10_gram523_run0Rows.map Grid.ofRows
private theorem box36653_10_gram523_run0_eq : (box36653_10_gram522_left.bind (run row36653Orientation.signs 1 0x4210)) = box36653_10_gram523_run0 := by decide +kernel

private theorem box36653_10_gram523_run : box36653_10_gram522_left.bind (run row36653Orientation.signs 1 0x4210) = box36653_10_gram523_run0 :=
  box36653_10_gram523_run0_eq

private def box36653_10_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram523_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram523_left : Option (Grid 11) := box36653_10_gram523_leftRows.map Grid.ofRows
private theorem box36653_10_gram523_left_eq : splitChild? row36653Orientation.signs box36653_10_gram523_run0 0 0 0 5 (161370278254329) false = box36653_10_gram523_left := by decide +kernel

private def box36653_10_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram523_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram523_right : Option (Grid 11) := box36653_10_gram523_rightRows.map Grid.ofRows
private theorem box36653_10_gram523_right_eq : splitChild? row36653Orientation.signs box36653_10_gram523_run0 0 0 0 5 (161370278254329) true = box36653_10_gram523_right := by decide +kernel

private def box36653_10_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram523_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310318081502150))).map Grid.toRows)
private def box36653_10_gram524_run0 : Option (Grid 11) := box36653_10_gram524_run0Rows.map Grid.ofRows
private theorem box36653_10_gram524_run0_eq : (box36653_10_gram523_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310318081502150)) = box36653_10_gram524_run0 := by decide +kernel

private theorem box36653_10_gram524_run : box36653_10_gram523_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310318081502150) = box36653_10_gram524_run0 :=
  box36653_10_gram524_run0_eq

private def box36653_10_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram524_run0 0 0 0 8 (111268983051703) false).map Grid.toRows)
private def box36653_10_gram524_left : Option (Grid 11) := box36653_10_gram524_leftRows.map Grid.ofRows
private theorem box36653_10_gram524_left_eq : splitChild? row36653Orientation.signs box36653_10_gram524_run0 0 0 0 8 (111268983051703) false = box36653_10_gram524_left := by decide +kernel

private def box36653_10_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram524_run0 0 0 0 8 (111268983051703) true).map Grid.toRows)
private def box36653_10_gram524_right : Option (Grid 11) := box36653_10_gram524_rightRows.map Grid.ofRows
private theorem box36653_10_gram524_right_eq : splitChild? row36653Orientation.signs box36653_10_gram524_run0 0 0 0 8 (111268983051703) true = box36653_10_gram524_right := by decide +kernel

private def box36653_10_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram524_left.bind (run row36653Orientation.signs 8 0x4251542154204286645365824081543142314380318082508150))).map Grid.toRows)
private def box36653_10_gram525_run0 : Option (Grid 11) := box36653_10_gram525_run0Rows.map Grid.ofRows
private theorem box36653_10_gram525_run0_eq : (box36653_10_gram524_left.bind (run row36653Orientation.signs 8 0x4251542154204286645365824081543142314380318082508150)) = box36653_10_gram525_run0 := by decide +kernel

private def box36653_10_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram525_run0.bind (run row36653Orientation.signs 5 0x42515421542042866453))).map Grid.toRows)
private def box36653_10_gram525_run8 : Option (Grid 11) := box36653_10_gram525_run8Rows.map Grid.ofRows
private theorem box36653_10_gram525_run8_eq : (box36653_10_gram525_run0.bind (run row36653Orientation.signs 5 0x42515421542042866453)) = box36653_10_gram525_run8 := by decide +kernel

private theorem box36653_10_gram525_run : box36653_10_gram524_left.bind (run row36653Orientation.signs 13 0x4251542154204286645365824081543142314380318082508150) = box36653_10_gram525_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4251542154204286645365824081543142314380318082508150 box36653_10_gram525_run0_eq (box36653_10_gram525_run8_eq)

def box36653_10_gram525 : Tree 11 := .close 13 0x4251542154204286645365824081543142314380318082508150
private theorem box36653_10_gram525_checked : box36653_10_gram525.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram524_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram525_run (by decide +kernel)

private def box36653_10_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram524_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380438031808150))).map Grid.toRows)
private def box36653_10_gram526_run0 : Option (Grid 11) := box36653_10_gram526_run0Rows.map Grid.ofRows
private theorem box36653_10_gram526_run0_eq : (box36653_10_gram524_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380438031808150)) = box36653_10_gram526_run0 := by decide +kernel

private theorem box36653_10_gram526_run : box36653_10_gram524_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380438031808150) = box36653_10_gram526_run0 :=
  box36653_10_gram526_run0_eq

def box36653_10_gram526 : Tree 11 := .close 8 0x853053a8a35454315380438031808150
private theorem box36653_10_gram526_checked : box36653_10_gram526.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram524_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram526_run (by decide +kernel)

def box36653_10_gram524 : Tree 11 := .split 7 0x53a8a38443805310318081502150 0 8 (111268983051703) box36653_10_gram525 box36653_10_gram526
private theorem box36653_10_gram524_checked : box36653_10_gram524.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram523_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram524_run box36653_10_gram524_left_eq box36653_10_gram524_right_eq box36653_10_gram525_checked box36653_10_gram526_checked

private def box36653_10_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram523_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343803260532061203210318081502150))).map Grid.toRows)
private def box36653_10_gram527_run0 : Option (Grid 11) := box36653_10_gram527_run0Rows.map Grid.ofRows
private theorem box36653_10_gram527_run0_eq : (box36653_10_gram523_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343803260532061203210318081502150)) = box36653_10_gram527_run0 := by decide +kernel

private def box36653_10_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram527_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846483))).map Grid.toRows)
private def box36653_10_gram527_run8 : Option (Grid 11) := box36653_10_gram527_run8Rows.map Grid.ofRows
private theorem box36653_10_gram527_run8_eq : (box36653_10_gram527_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846483)) = box36653_10_gram527_run8 := by decide +kernel

private theorem box36653_10_gram527_run : box36653_10_gram523_right.bind (run row36653Orientation.signs 12 0x53a8a3846184648343803260532061203210318081502150) = box36653_10_gram527_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a3846184648343803260532061203210318081502150 box36653_10_gram527_run0_eq (box36653_10_gram527_run8_eq)

private def box36653_10_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram527_run8 0 0 0 8 (111268983051703) false).map Grid.toRows)
private def box36653_10_gram527_left : Option (Grid 11) := box36653_10_gram527_leftRows.map Grid.ofRows
private theorem box36653_10_gram527_left_eq : splitChild? row36653Orientation.signs box36653_10_gram527_run8 0 0 0 8 (111268983051703) false = box36653_10_gram527_left := by decide +kernel

private def box36653_10_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram527_run8 0 0 0 8 (111268983051703) true).map Grid.toRows)
private def box36653_10_gram527_right : Option (Grid 11) := box36653_10_gram527_rightRows.map Grid.ofRows
private theorem box36653_10_gram527_right_eq : splitChild? row36653Orientation.signs box36653_10_gram527_run8 0 0 0 8 (111268983051703) true = box36653_10_gram527_right := by decide +kernel

private def box36653_10_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram527_left.bind (run row36653Orientation.signs 8 0x6153614365823142824142314321438053a84286a38461844081643153804380318082508150))).map Grid.toRows)
private def box36653_10_gram528_run0 : Option (Grid 11) := box36653_10_gram528_run0Rows.map Grid.ofRows
private theorem box36653_10_gram528_run0_eq : (box36653_10_gram527_left.bind (run row36653Orientation.signs 8 0x6153614365823142824142314321438053a84286a38461844081643153804380318082508150)) = box36653_10_gram528_run0 := by decide +kernel

private def box36653_10_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram528_run0.bind (run row36653Orientation.signs 8 0x6153614365823142824142314321438053a84286a384))).map Grid.toRows)
private def box36653_10_gram528_run8 : Option (Grid 11) := box36653_10_gram528_run8Rows.map Grid.ofRows
private theorem box36653_10_gram528_run8_eq : (box36653_10_gram528_run0.bind (run row36653Orientation.signs 8 0x6153614365823142824142314321438053a84286a384)) = box36653_10_gram528_run8 := by decide +kernel

private def box36653_10_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram528_run8.bind (run row36653Orientation.signs 3 0x615361436582))).map Grid.toRows)
private def box36653_10_gram528_run16 : Option (Grid 11) := box36653_10_gram528_run16Rows.map Grid.ofRows
private theorem box36653_10_gram528_run16_eq : (box36653_10_gram528_run8.bind (run row36653Orientation.signs 3 0x615361436582)) = box36653_10_gram528_run16 := by decide +kernel

private theorem box36653_10_gram528_run : box36653_10_gram527_left.bind (run row36653Orientation.signs 19 0x6153614365823142824142314321438053a84286a38461844081643153804380318082508150) = box36653_10_gram528_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6153614365823142824142314321438053a84286a38461844081643153804380318082508150 box36653_10_gram528_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x6153614365823142824142314321438053a84286a384 box36653_10_gram528_run8_eq (box36653_10_gram528_run16_eq))

def box36653_10_gram528 : Tree 11 := .close 19 0x6153614365823142824142314321438053a84286a38461844081643153804380318082508150
private theorem box36653_10_gram528_checked : box36653_10_gram528.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram527_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram528_run (by decide +kernel)

private def box36653_10_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram527_right.bind (run row36653Orientation.signs 8 0x5042425140515431315053a84286a3546431543153804380318082508150))).map Grid.toRows)
private def box36653_10_gram529_run0 : Option (Grid 11) := box36653_10_gram529_run0Rows.map Grid.ofRows
private theorem box36653_10_gram529_run0_eq : (box36653_10_gram527_right.bind (run row36653Orientation.signs 8 0x5042425140515431315053a84286a3546431543153804380318082508150)) = box36653_10_gram529_run0 := by decide +kernel

private def box36653_10_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram529_run0.bind (run row36653Orientation.signs 7 0x5042425140515431315053a84286))).map Grid.toRows)
private def box36653_10_gram529_run8 : Option (Grid 11) := box36653_10_gram529_run8Rows.map Grid.ofRows
private theorem box36653_10_gram529_run8_eq : (box36653_10_gram529_run0.bind (run row36653Orientation.signs 7 0x5042425140515431315053a84286)) = box36653_10_gram529_run8 := by decide +kernel

private theorem box36653_10_gram529_run : box36653_10_gram527_right.bind (run row36653Orientation.signs 15 0x5042425140515431315053a84286a3546431543153804380318082508150) = box36653_10_gram529_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x5042425140515431315053a84286a3546431543153804380318082508150 box36653_10_gram529_run0_eq (box36653_10_gram529_run8_eq)

def box36653_10_gram529 : Tree 11 := .close 15 0x5042425140515431315053a84286a3546431543153804380318082508150
private theorem box36653_10_gram529_checked : box36653_10_gram529.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram527_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram529_run (by decide +kernel)

def box36653_10_gram527 : Tree 11 := .split 12 0x53a8a3846184648343803260532061203210318081502150 0 8 (111268983051703) box36653_10_gram528 box36653_10_gram529
private theorem box36653_10_gram527_checked : box36653_10_gram527.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram523_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram527_run box36653_10_gram527_left_eq box36653_10_gram527_right_eq box36653_10_gram528_checked box36653_10_gram529_checked

def box36653_10_gram523 : Tree 11 := .split 1 0x4210 0 5 (161370278254329) box36653_10_gram524 box36653_10_gram527
private theorem box36653_10_gram523_checked : box36653_10_gram523.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram522_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram523_run box36653_10_gram523_left_eq box36653_10_gram523_right_eq box36653_10_gram524_checked box36653_10_gram527_checked

private def box36653_10_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram522_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_10_gram530_run0 : Option (Grid 11) := box36653_10_gram530_run0Rows.map Grid.ofRows
private theorem box36653_10_gram530_run0_eq : (box36653_10_gram522_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_10_gram530_run0 := by decide +kernel

private theorem box36653_10_gram530_run : box36653_10_gram522_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_10_gram530_run0 :=
  box36653_10_gram530_run0_eq

private def box36653_10_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram530_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram530_left : Option (Grid 11) := box36653_10_gram530_leftRows.map Grid.ofRows
private theorem box36653_10_gram530_left_eq : splitChild? row36653Orientation.signs box36653_10_gram530_run0 0 0 0 5 (161370278254329) false = box36653_10_gram530_left := by decide +kernel

private def box36653_10_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram530_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram530_right : Option (Grid 11) := box36653_10_gram530_rightRows.map Grid.ofRows
private theorem box36653_10_gram530_right_eq : splitChild? row36653Orientation.signs box36653_10_gram530_run0 0 0 0 5 (161370278254329) true = box36653_10_gram530_right := by decide +kernel

private def box36653_10_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram530_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a2858250))).map Grid.toRows)
private def box36653_10_gram531_run0 : Option (Grid 11) := box36653_10_gram531_run0Rows.map Grid.ofRows
private theorem box36653_10_gram531_run0_eq : (box36653_10_gram530_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a2858250)) = box36653_10_gram531_run0 := by decide +kernel

private theorem box36653_10_gram531_run : box36653_10_gram530_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a2858250) = box36653_10_gram531_run0 :=
  box36653_10_gram531_run0_eq

def box36653_10_gram531 : Tree 11 := .close 8 0x80a5a083a340a085a0524380a2858250
private theorem box36653_10_gram531_checked : box36653_10_gram531.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram530_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram531_run (by decide +kernel)

private def box36653_10_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram530_right.bind (run row36653Orientation.signs 5 0x53a8a384438042512150))).map Grid.toRows)
private def box36653_10_gram532_run0 : Option (Grid 11) := box36653_10_gram532_run0Rows.map Grid.ofRows
private theorem box36653_10_gram532_run0_eq : (box36653_10_gram530_right.bind (run row36653Orientation.signs 5 0x53a8a384438042512150)) = box36653_10_gram532_run0 := by decide +kernel

private theorem box36653_10_gram532_run : box36653_10_gram530_right.bind (run row36653Orientation.signs 5 0x53a8a384438042512150) = box36653_10_gram532_run0 :=
  box36653_10_gram532_run0_eq

private def box36653_10_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram532_run0 0 0 0 8 (111268983051703) false).map Grid.toRows)
private def box36653_10_gram532_left : Option (Grid 11) := box36653_10_gram532_leftRows.map Grid.ofRows
private theorem box36653_10_gram532_left_eq : splitChild? row36653Orientation.signs box36653_10_gram532_run0 0 0 0 8 (111268983051703) false = box36653_10_gram532_left := by decide +kernel

private def box36653_10_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram532_run0 0 0 0 8 (111268983051703) true).map Grid.toRows)
private def box36653_10_gram532_right : Option (Grid 11) := box36653_10_gram532_rightRows.map Grid.ofRows
private theorem box36653_10_gram532_right_eq : splitChild? row36653Orientation.signs box36653_10_gram532_run0 0 0 0 8 (111268983051703) true = box36653_10_gram532_right := by decide +kernel

private def box36653_10_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram532_left.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_10_gram533_run0 : Option (Grid 11) := box36653_10_gram533_run0Rows.map Grid.ofRows
private theorem box36653_10_gram533_run0_eq : (box36653_10_gram532_left.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153804380318082508150)) = box36653_10_gram533_run0 := by decide +kernel

private def box36653_10_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram533_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286))).map Grid.toRows)
private def box36653_10_gram533_run8 : Option (Grid 11) := box36653_10_gram533_run8Rows.map Grid.ofRows
private theorem box36653_10_gram533_run8_eq : (box36653_10_gram533_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286)) = box36653_10_gram533_run8 := by decide +kernel

private theorem box36653_10_gram533_run : box36653_10_gram532_left.bind (run row36653Orientation.signs 13 0x4321438032403210428664536582408153804380318082508150) = box36653_10_gram533_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321438032403210428664536582408153804380318082508150 box36653_10_gram533_run0_eq (box36653_10_gram533_run8_eq)

def box36653_10_gram533 : Tree 11 := .close 13 0x4321438032403210428664536582408153804380318082508150
private theorem box36653_10_gram533_checked : box36653_10_gram533.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram532_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram533_run (by decide +kernel)

private def box36653_10_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram532_right.bind (run row36653Orientation.signs 8 0x403242514051324154314321438054204286645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_10_gram534_run0 : Option (Grid 11) := box36653_10_gram534_run0Rows.map Grid.ofRows
private theorem box36653_10_gram534_run0_eq : (box36653_10_gram532_right.bind (run row36653Orientation.signs 8 0x403242514051324154314321438054204286645365824081423153804380318082508150)) = box36653_10_gram534_run0 := by decide +kernel

private def box36653_10_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram534_run0.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380542042866453))).map Grid.toRows)
private def box36653_10_gram534_run8 : Option (Grid 11) := box36653_10_gram534_run8Rows.map Grid.ofRows
private theorem box36653_10_gram534_run8_eq : (box36653_10_gram534_run0.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380542042866453)) = box36653_10_gram534_run8 := by decide +kernel

private def box36653_10_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram534_run8.bind (run row36653Orientation.signs 2 0x40324251))).map Grid.toRows)
private def box36653_10_gram534_run16 : Option (Grid 11) := box36653_10_gram534_run16Rows.map Grid.ofRows
private theorem box36653_10_gram534_run16_eq : (box36653_10_gram534_run8.bind (run row36653Orientation.signs 2 0x40324251)) = box36653_10_gram534_run16 := by decide +kernel

private theorem box36653_10_gram534_run : box36653_10_gram532_right.bind (run row36653Orientation.signs 18 0x403242514051324154314321438054204286645365824081423153804380318082508150) = box36653_10_gram534_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x403242514051324154314321438054204286645365824081423153804380318082508150 box36653_10_gram534_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4032425140513241543143214380542042866453 box36653_10_gram534_run8_eq (box36653_10_gram534_run16_eq))

def box36653_10_gram534 : Tree 11 := .close 18 0x403242514051324154314321438054204286645365824081423153804380318082508150
private theorem box36653_10_gram534_checked : box36653_10_gram534.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram532_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram534_run (by decide +kernel)

def box36653_10_gram532 : Tree 11 := .split 5 0x53a8a384438042512150 0 8 (111268983051703) box36653_10_gram533 box36653_10_gram534
private theorem box36653_10_gram532_checked : box36653_10_gram532.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram530_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram532_run box36653_10_gram532_left_eq box36653_10_gram532_right_eq box36653_10_gram533_checked box36653_10_gram534_checked

def box36653_10_gram530 : Tree 11 := .split 3 0x531031808150 0 5 (161370278254329) box36653_10_gram531 box36653_10_gram532
private theorem box36653_10_gram530_checked : box36653_10_gram530.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram522_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram530_run box36653_10_gram530_left_eq box36653_10_gram530_right_eq box36653_10_gram531_checked box36653_10_gram532_checked

def box36653_10_gram522 : Tree 11 := .split 0 0x0 5 8 (-73693011649734) box36653_10_gram523 box36653_10_gram530
private theorem box36653_10_gram522_checked : box36653_10_gram522.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram521_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram522_run box36653_10_gram522_left_eq box36653_10_gram522_right_eq box36653_10_gram523_checked box36653_10_gram530_checked

private def box36653_10_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram521_right.bind (run row36653Orientation.signs 5 0xa3844380321040833180))).map Grid.toRows)
private def box36653_10_gram535_run0 : Option (Grid 11) := box36653_10_gram535_run0Rows.map Grid.ofRows
private theorem box36653_10_gram535_run0_eq : (box36653_10_gram521_right.bind (run row36653Orientation.signs 5 0xa3844380321040833180)) = box36653_10_gram535_run0 := by decide +kernel

private theorem box36653_10_gram535_run : box36653_10_gram521_right.bind (run row36653Orientation.signs 5 0xa3844380321040833180) = box36653_10_gram535_run0 :=
  box36653_10_gram535_run0_eq

private def box36653_10_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram535_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram535_left : Option (Grid 11) := box36653_10_gram535_leftRows.map Grid.ofRows
private theorem box36653_10_gram535_left_eq : splitChild? row36653Orientation.signs box36653_10_gram535_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram535_left := by decide +kernel

private def box36653_10_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram535_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram535_right : Option (Grid 11) := box36653_10_gram535_rightRows.map Grid.ofRows
private theorem box36653_10_gram535_right_eq : splitChild? row36653Orientation.signs box36653_10_gram535_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram535_right := by decide +kernel

private def box36653_10_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram535_left.bind (run row36653Orientation.signs 5 0x3260321053a831808150))).map Grid.toRows)
private def box36653_10_gram536_run0 : Option (Grid 11) := box36653_10_gram536_run0Rows.map Grid.ofRows
private theorem box36653_10_gram536_run0_eq : (box36653_10_gram535_left.bind (run row36653Orientation.signs 5 0x3260321053a831808150)) = box36653_10_gram536_run0 := by decide +kernel

private theorem box36653_10_gram536_run : box36653_10_gram535_left.bind (run row36653Orientation.signs 5 0x3260321053a831808150) = box36653_10_gram536_run0 :=
  box36653_10_gram536_run0_eq

private def box36653_10_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram536_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram536_left : Option (Grid 11) := box36653_10_gram536_leftRows.map Grid.ofRows
private theorem box36653_10_gram536_left_eq : splitChild? row36653Orientation.signs box36653_10_gram536_run0 0 0 0 5 (161370278254329) false = box36653_10_gram536_left := by decide +kernel

private def box36653_10_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram536_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram536_right : Option (Grid 11) := box36653_10_gram536_rightRows.map Grid.ofRows
private theorem box36653_10_gram536_right_eq : splitChild? row36653Orientation.signs box36653_10_gram536_run0 0 0 0 5 (161370278254329) true = box36653_10_gram536_right := by decide +kernel

private def box36653_10_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram536_left.bind (run row36653Orientation.signs 8 0x50323250532053a8a35432515431315053203120321053a8a35454313180815021505320))).map Grid.toRows)
private def box36653_10_gram537_run0 : Option (Grid 11) := box36653_10_gram537_run0Rows.map Grid.ofRows
private theorem box36653_10_gram537_run0_eq : (box36653_10_gram536_left.bind (run row36653Orientation.signs 8 0x50323250532053a8a35432515431315053203120321053a8a35454313180815021505320)) = box36653_10_gram537_run0 := by decide +kernel

private def box36653_10_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram537_run0.bind (run row36653Orientation.signs 8 0x50323250532053a8a35432515431315053203120))).map Grid.toRows)
private def box36653_10_gram537_run8 : Option (Grid 11) := box36653_10_gram537_run8Rows.map Grid.ofRows
private theorem box36653_10_gram537_run8_eq : (box36653_10_gram537_run0.bind (run row36653Orientation.signs 8 0x50323250532053a8a35432515431315053203120)) = box36653_10_gram537_run8 := by decide +kernel

private def box36653_10_gram537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram537_run8.bind (run row36653Orientation.signs 2 0x50323250))).map Grid.toRows)
private def box36653_10_gram537_run16 : Option (Grid 11) := box36653_10_gram537_run16Rows.map Grid.ofRows
private theorem box36653_10_gram537_run16_eq : (box36653_10_gram537_run8.bind (run row36653Orientation.signs 2 0x50323250)) = box36653_10_gram537_run16 := by decide +kernel

private theorem box36653_10_gram537_run : box36653_10_gram536_left.bind (run row36653Orientation.signs 18 0x50323250532053a8a35432515431315053203120321053a8a35454313180815021505320) = box36653_10_gram537_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x50323250532053a8a35432515431315053203120321053a8a35454313180815021505320 box36653_10_gram537_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x50323250532053a8a35432515431315053203120 box36653_10_gram537_run8_eq (box36653_10_gram537_run16_eq))

def box36653_10_gram537 : Tree 11 := .close 18 0x50323250532053a8a35432515431315053203120321053a8a35454313180815021505320
private theorem box36653_10_gram537_checked : box36653_10_gram537.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram536_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram537_run (by decide +kernel)

private def box36653_10_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram536_right.bind (run row36653Orientation.signs 8 0x40866485605240516531643154313150652053206120321053a86184a3546453605254314380318081305320312032104051543165803180815021505320))).map Grid.toRows)
private def box36653_10_gram538_run0 : Option (Grid 11) := box36653_10_gram538_run0Rows.map Grid.ofRows
private theorem box36653_10_gram538_run0_eq : (box36653_10_gram536_right.bind (run row36653Orientation.signs 8 0x40866485605240516531643154313150652053206120321053a86184a3546453605254314380318081305320312032104051543165803180815021505320)) = box36653_10_gram538_run0 := by decide +kernel

private def box36653_10_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram538_run0.bind (run row36653Orientation.signs 8 0x40866485605240516531643154313150652053206120321053a86184a35464536052543143803180813053203120))).map Grid.toRows)
private def box36653_10_gram538_run8 : Option (Grid 11) := box36653_10_gram538_run8Rows.map Grid.ofRows
private theorem box36653_10_gram538_run8_eq : (box36653_10_gram538_run0.bind (run row36653Orientation.signs 8 0x40866485605240516531643154313150652053206120321053a86184a35464536052543143803180813053203120)) = box36653_10_gram538_run8 := by decide +kernel

private def box36653_10_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram538_run8.bind (run row36653Orientation.signs 8 0x40866485605240516531643154313150652053206120321053a86184a354))).map Grid.toRows)
private def box36653_10_gram538_run16 : Option (Grid 11) := box36653_10_gram538_run16Rows.map Grid.ofRows
private theorem box36653_10_gram538_run16_eq : (box36653_10_gram538_run8.bind (run row36653Orientation.signs 8 0x40866485605240516531643154313150652053206120321053a86184a354)) = box36653_10_gram538_run16 := by decide +kernel

private def box36653_10_gram538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram538_run16.bind (run row36653Orientation.signs 7 0x4086648560524051653164315431))).map Grid.toRows)
private def box36653_10_gram538_run24 : Option (Grid 11) := box36653_10_gram538_run24Rows.map Grid.ofRows
private theorem box36653_10_gram538_run24_eq : (box36653_10_gram538_run16.bind (run row36653Orientation.signs 7 0x4086648560524051653164315431)) = box36653_10_gram538_run24 := by decide +kernel

private theorem box36653_10_gram538_run : box36653_10_gram536_right.bind (run row36653Orientation.signs 31 0x40866485605240516531643154313150652053206120321053a86184a3546453605254314380318081305320312032104051543165803180815021505320) = box36653_10_gram538_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x40866485605240516531643154313150652053206120321053a86184a3546453605254314380318081305320312032104051543165803180815021505320 box36653_10_gram538_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x40866485605240516531643154313150652053206120321053a86184a35464536052543143803180813053203120 box36653_10_gram538_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x40866485605240516531643154313150652053206120321053a86184a354 box36653_10_gram538_run16_eq (box36653_10_gram538_run24_eq)))

def box36653_10_gram538 : Tree 11 := .close 31 0x40866485605240516531643154313150652053206120321053a86184a3546453605254314380318081305320312032104051543165803180815021505320
private theorem box36653_10_gram538_checked : box36653_10_gram538.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram536_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram538_run (by decide +kernel)

def box36653_10_gram536 : Tree 11 := .split 5 0x3260321053a831808150 0 5 (161370278254329) box36653_10_gram537 box36653_10_gram538
private theorem box36653_10_gram536_checked : box36653_10_gram536.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram535_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram536_run box36653_10_gram536_left_eq box36653_10_gram536_right_eq box36653_10_gram537_checked box36653_10_gram538_checked

private def box36653_10_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram535_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram539_run0 : Option (Grid 11) := box36653_10_gram539_run0Rows.map Grid.ofRows
private theorem box36653_10_gram539_run0_eq : (box36653_10_gram535_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram539_run0 := by decide +kernel

private theorem box36653_10_gram539_run : box36653_10_gram535_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram539_run0 :=
  box36653_10_gram539_run0_eq

private def box36653_10_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram539_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram539_left : Option (Grid 11) := box36653_10_gram539_leftRows.map Grid.ofRows
private theorem box36653_10_gram539_left_eq : splitChild? row36653Orientation.signs box36653_10_gram539_run0 0 0 0 5 (161370278254329) false = box36653_10_gram539_left := by decide +kernel

private def box36653_10_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram539_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram539_right : Option (Grid 11) := box36653_10_gram539_rightRows.map Grid.ofRows
private theorem box36653_10_gram539_right_eq : splitChild? row36653Orientation.signs box36653_10_gram539_run0 0 0 0 5 (161370278254329) true = box36653_10_gram539_right := by decide +kernel

private def box36653_10_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram539_left.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a3405410a0523120a285538031808250815021505320))).map Grid.toRows)
private def box36653_10_gram540_run0 : Option (Grid 11) := box36653_10_gram540_run0Rows.map Grid.ofRows
private theorem box36653_10_gram540_run0_eq : (box36653_10_gram539_left.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a3405410a0523120a285538031808250815021505320)) = box36653_10_gram540_run0 := by decide +kernel

private def box36653_10_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram540_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a3405410a052))).map Grid.toRows)
private def box36653_10_gram540_run8 : Option (Grid 11) := box36653_10_gram540_run8Rows.map Grid.ofRows
private theorem box36653_10_gram540_run8_eq : (box36653_10_gram540_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a3405410a052)) = box36653_10_gram540_run8 := by decide +kernel

private def box36653_10_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram540_run8.bind (run row36653Orientation.signs 1 0x8350))).map Grid.toRows)
private def box36653_10_gram540_run16 : Option (Grid 11) := box36653_10_gram540_run16Rows.map Grid.ofRows
private theorem box36653_10_gram540_run16_eq : (box36653_10_gram540_run8.bind (run row36653Orientation.signs 1 0x8350)) = box36653_10_gram540_run16 := by decide +kernel

private theorem box36653_10_gram540_run : box36653_10_gram539_left.bind (run row36653Orientation.signs 17 0x8350853053a8a354543153a8a3405410a0523120a285538031808250815021505320) = box36653_10_gram540_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x8350853053a8a354543153a8a3405410a0523120a285538031808250815021505320 box36653_10_gram540_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x8350853053a8a354543153a8a3405410a052 box36653_10_gram540_run8_eq (box36653_10_gram540_run16_eq))

def box36653_10_gram540 : Tree 11 := .close 17 0x8350853053a8a354543153a8a3405410a0523120a285538031808250815021505320
private theorem box36653_10_gram540_checked : box36653_10_gram540.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram539_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram540_run (by decide +kernel)

private def box36653_10_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram539_right.bind (run row36653Orientation.signs 8 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385a35465436052543153a8a3546543543153805320312054103210318081502150))).map Grid.toRows)
private def box36653_10_gram541_run0 : Option (Grid 11) := box36653_10_gram541_run0Rows.map Grid.ofRows
private theorem box36653_10_gram541_run0_eq : (box36653_10_gram539_right.bind (run row36653Orientation.signs 8 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385a35465436052543153a8a3546543543153805320312054103210318081502150)) = box36653_10_gram541_run0 := by decide +kernel

private def box36653_10_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram541_run0.bind (run row36653Orientation.signs 8 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385a35465436052543153a8a35465435431))).map Grid.toRows)
private def box36653_10_gram541_run8 : Option (Grid 11) := box36653_10_gram541_run8Rows.map Grid.ofRows
private theorem box36653_10_gram541_run8_eq : (box36653_10_gram541_run0.bind (run row36653Orientation.signs 8 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385a35465436052543153a8a35465435431)) = box36653_10_gram541_run8 := by decide +kernel

private def box36653_10_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram541_run8.bind (run row36653Orientation.signs 8 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385))).map Grid.toRows)
private def box36653_10_gram541_run16 : Option (Grid 11) := box36653_10_gram541_run16Rows.map Grid.ofRows
private theorem box36653_10_gram541_run16_eq : (box36653_10_gram541_run8.bind (run row36653Orientation.signs 8 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385)) = box36653_10_gram541_run16 := by decide +kernel

private def box36653_10_gram541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram541_run16.bind (run row36653Orientation.signs 8 0x10848164406364536143615260526531543143803160652061844063))).map Grid.toRows)
private def box36653_10_gram541_run24 : Option (Grid 11) := box36653_10_gram541_run24Rows.map Grid.ofRows
private theorem box36653_10_gram541_run24_eq : (box36653_10_gram541_run16.bind (run row36653Orientation.signs 8 0x10848164406364536143615260526531543143803160652061844063)) = box36653_10_gram541_run24 := by decide +kernel

private def box36653_10_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram541_run24.bind (run row36653Orientation.signs 6 0x108481644063645361436152))).map Grid.toRows)
private def box36653_10_gram541_run32 : Option (Grid 11) := box36653_10_gram541_run32Rows.map Grid.ofRows
private theorem box36653_10_gram541_run32_eq : (box36653_10_gram541_run24.bind (run row36653Orientation.signs 6 0x108481644063645361436152)) = box36653_10_gram541_run32 := by decide +kernel

private theorem box36653_10_gram541_run : box36653_10_gram539_right.bind (run row36653Orientation.signs 38 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385a35465436052543153a8a3546543543153805320312054103210318081502150) = box36653_10_gram541_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385a35465436052543153a8a3546543543153805320312054103210318081502150 box36653_10_gram541_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385a35465436052543153a8a35465435431 box36653_10_gram541_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385 box36653_10_gram541_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x10848164406364536143615260526531543143803160652061844063 box36653_10_gram541_run24_eq (box36653_10_gram541_run32_eq))))

def box36653_10_gram541 : Tree 11 := .close 38 0x1084816440636453614361526052653154314380316065206184406364536052405154316520612053a84385a35465436052543153a8a3546543543153805320312054103210318081502150
private theorem box36653_10_gram541_checked : box36653_10_gram541.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram539_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram541_run (by decide +kernel)

def box36653_10_gram539 : Tree 11 := .split 1 0x53a8 0 5 (161370278254329) box36653_10_gram540 box36653_10_gram541
private theorem box36653_10_gram539_checked : box36653_10_gram539.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram535_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram539_run box36653_10_gram539_left_eq box36653_10_gram539_right_eq box36653_10_gram540_checked box36653_10_gram541_checked

def box36653_10_gram535 : Tree 11 := .split 5 0xa3844380321040833180 5 8 (-73693011649734) box36653_10_gram536 box36653_10_gram539
private theorem box36653_10_gram535_checked : box36653_10_gram535.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram521_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram535_run box36653_10_gram535_left_eq box36653_10_gram535_right_eq box36653_10_gram536_checked box36653_10_gram539_checked

def box36653_10_gram521 : Tree 11 := .split 2 0x40512150 0 8 (123794306852360) box36653_10_gram522 box36653_10_gram535
private theorem box36653_10_gram521_checked : box36653_10_gram521.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram520_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram521_run box36653_10_gram521_left_eq box36653_10_gram521_right_eq box36653_10_gram522_checked box36653_10_gram535_checked

private def box36653_10_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram520_right.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_10_gram542_run0 : Option (Grid 11) := box36653_10_gram542_run0Rows.map Grid.ofRows
private theorem box36653_10_gram542_run0_eq : (box36653_10_gram520_right.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_10_gram542_run0 := by decide +kernel

private theorem box36653_10_gram542_run : box36653_10_gram520_right.bind (run row36653Orientation.signs 2 0x42512150) = box36653_10_gram542_run0 :=
  box36653_10_gram542_run0_eq

private def box36653_10_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram542_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram542_left : Option (Grid 11) := box36653_10_gram542_leftRows.map Grid.ofRows
private theorem box36653_10_gram542_left_eq : splitChild? row36653Orientation.signs box36653_10_gram542_run0 0 0 0 8 (123794306852360) false = box36653_10_gram542_left := by decide +kernel

private def box36653_10_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram542_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram542_right : Option (Grid 11) := box36653_10_gram542_rightRows.map Grid.ofRows
private theorem box36653_10_gram542_right_eq : splitChild? row36653Orientation.signs box36653_10_gram542_run0 0 0 0 8 (123794306852360) true = box36653_10_gram542_right := by decide +kernel

private theorem box36653_10_gram543_run : box36653_10_gram542_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram542_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram542_left

private def box36653_10_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram542_left 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram543_left : Option (Grid 11) := box36653_10_gram543_leftRows.map Grid.ofRows
private theorem box36653_10_gram543_left_eq : splitChild? row36653Orientation.signs box36653_10_gram542_left 0 0 5 8 (-73693011649734) false = box36653_10_gram543_left := by decide +kernel

private def box36653_10_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram542_left 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram543_right : Option (Grid 11) := box36653_10_gram543_rightRows.map Grid.ofRows
private theorem box36653_10_gram543_right_eq : splitChild? row36653Orientation.signs box36653_10_gram542_left 0 0 5 8 (-73693011649734) true = box36653_10_gram543_right := by decide +kernel

private def box36653_10_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram543_left.bind (run row36653Orientation.signs 3 0x603232103180))).map Grid.toRows)
private def box36653_10_gram544_run0 : Option (Grid 11) := box36653_10_gram544_run0Rows.map Grid.ofRows
private theorem box36653_10_gram544_run0_eq : (box36653_10_gram543_left.bind (run row36653Orientation.signs 3 0x603232103180)) = box36653_10_gram544_run0 := by decide +kernel

private theorem box36653_10_gram544_run : box36653_10_gram543_left.bind (run row36653Orientation.signs 3 0x603232103180) = box36653_10_gram544_run0 :=
  box36653_10_gram544_run0_eq

private def box36653_10_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram544_run0 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram544_left : Option (Grid 11) := box36653_10_gram544_leftRows.map Grid.ofRows
private theorem box36653_10_gram544_left_eq : splitChild? row36653Orientation.signs box36653_10_gram544_run0 0 0 0 5 (186420925855643) false = box36653_10_gram544_left := by decide +kernel

private def box36653_10_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram544_run0 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram544_right : Option (Grid 11) := box36653_10_gram544_rightRows.map Grid.ofRows
private theorem box36653_10_gram544_right_eq : splitChild? row36653Orientation.signs box36653_10_gram544_run0 0 0 0 5 (186420925855643) true = box36653_10_gram544_right := by decide +kernel

private def box36653_10_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram544_left.bind (run row36653Orientation.signs 8 0x61206184648360324380532032104051318081502150))).map Grid.toRows)
private def box36653_10_gram545_run0 : Option (Grid 11) := box36653_10_gram545_run0Rows.map Grid.ofRows
private theorem box36653_10_gram545_run0_eq : (box36653_10_gram544_left.bind (run row36653Orientation.signs 8 0x61206184648360324380532032104051318081502150)) = box36653_10_gram545_run0 := by decide +kernel

private def box36653_10_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram545_run0.bind (run row36653Orientation.signs 3 0x612061846483))).map Grid.toRows)
private def box36653_10_gram545_run8 : Option (Grid 11) := box36653_10_gram545_run8Rows.map Grid.ofRows
private theorem box36653_10_gram545_run8_eq : (box36653_10_gram545_run0.bind (run row36653Orientation.signs 3 0x612061846483)) = box36653_10_gram545_run8 := by decide +kernel

private theorem box36653_10_gram545_run : box36653_10_gram544_left.bind (run row36653Orientation.signs 11 0x61206184648360324380532032104051318081502150) = box36653_10_gram545_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61206184648360324380532032104051318081502150 box36653_10_gram545_run0_eq (box36653_10_gram545_run8_eq)

private def box36653_10_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram545_run8 0 0 0 8 (111268983051703) false).map Grid.toRows)
private def box36653_10_gram545_left : Option (Grid 11) := box36653_10_gram545_leftRows.map Grid.ofRows
private theorem box36653_10_gram545_left_eq : splitChild? row36653Orientation.signs box36653_10_gram545_run8 0 0 0 8 (111268983051703) false = box36653_10_gram545_left := by decide +kernel

private def box36653_10_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram545_run8 0 0 0 8 (111268983051703) true).map Grid.toRows)
private def box36653_10_gram545_right : Option (Grid 11) := box36653_10_gram545_rightRows.map Grid.ofRows
private theorem box36653_10_gram545_right_eq : splitChild? row36653Orientation.signs box36653_10_gram545_run8 0 0 0 8 (111268983051703) true = box36653_10_gram545_right := by decide +kernel

private def box36653_10_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram545_left.bind (run row36653Orientation.signs 8 0x54205410421042864086408360524051653164315431432153a84286a384618464314380318082508150))).map Grid.toRows)
private def box36653_10_gram546_run0 : Option (Grid 11) := box36653_10_gram546_run0Rows.map Grid.ofRows
private theorem box36653_10_gram546_run0_eq : (box36653_10_gram545_left.bind (run row36653Orientation.signs 8 0x54205410421042864086408360524051653164315431432153a84286a384618464314380318082508150)) = box36653_10_gram546_run0 := by decide +kernel

private def box36653_10_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram546_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086408360524051653164315431432153a8))).map Grid.toRows)
private def box36653_10_gram546_run8 : Option (Grid 11) := box36653_10_gram546_run8Rows.map Grid.ofRows
private theorem box36653_10_gram546_run8_eq : (box36653_10_gram546_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086408360524051653164315431432153a8)) = box36653_10_gram546_run8 := by decide +kernel

private def box36653_10_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram546_run8.bind (run row36653Orientation.signs 5 0x54205410421042864086))).map Grid.toRows)
private def box36653_10_gram546_run16 : Option (Grid 11) := box36653_10_gram546_run16Rows.map Grid.ofRows
private theorem box36653_10_gram546_run16_eq : (box36653_10_gram546_run8.bind (run row36653Orientation.signs 5 0x54205410421042864086)) = box36653_10_gram546_run16 := by decide +kernel

private theorem box36653_10_gram546_run : box36653_10_gram545_left.bind (run row36653Orientation.signs 21 0x54205410421042864086408360524051653164315431432153a84286a384618464314380318082508150) = box36653_10_gram546_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x54205410421042864086408360524051653164315431432153a84286a384618464314380318082508150 box36653_10_gram546_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x54205410421042864086408360524051653164315431432153a8 box36653_10_gram546_run8_eq (box36653_10_gram546_run16_eq))

def box36653_10_gram546 : Tree 11 := .close 21 0x54205410421042864086408360524051653164315431432153a84286a384618464314380318082508150
private theorem box36653_10_gram546_checked : box36653_10_gram546.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram545_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram546_run (by decide +kernel)

private def box36653_10_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram545_right.bind (run row36653Orientation.signs 8 0x408640636453605240516531652053a86184a35460526431543165805380438031808150))).map Grid.toRows)
private def box36653_10_gram547_run0 : Option (Grid 11) := box36653_10_gram547_run0Rows.map Grid.ofRows
private theorem box36653_10_gram547_run0_eq : (box36653_10_gram545_right.bind (run row36653Orientation.signs 8 0x408640636453605240516531652053a86184a35460526431543165805380438031808150)) = box36653_10_gram547_run0 := by decide +kernel

private def box36653_10_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram547_run0.bind (run row36653Orientation.signs 8 0x408640636453605240516531652053a86184a354))).map Grid.toRows)
private def box36653_10_gram547_run8 : Option (Grid 11) := box36653_10_gram547_run8Rows.map Grid.ofRows
private theorem box36653_10_gram547_run8_eq : (box36653_10_gram547_run0.bind (run row36653Orientation.signs 8 0x408640636453605240516531652053a86184a354)) = box36653_10_gram547_run8 := by decide +kernel

private def box36653_10_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram547_run8.bind (run row36653Orientation.signs 2 0x40864063))).map Grid.toRows)
private def box36653_10_gram547_run16 : Option (Grid 11) := box36653_10_gram547_run16Rows.map Grid.ofRows
private theorem box36653_10_gram547_run16_eq : (box36653_10_gram547_run8.bind (run row36653Orientation.signs 2 0x40864063)) = box36653_10_gram547_run16 := by decide +kernel

private theorem box36653_10_gram547_run : box36653_10_gram545_right.bind (run row36653Orientation.signs 18 0x408640636453605240516531652053a86184a35460526431543165805380438031808150) = box36653_10_gram547_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x408640636453605240516531652053a86184a35460526431543165805380438031808150 box36653_10_gram547_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x408640636453605240516531652053a86184a354 box36653_10_gram547_run8_eq (box36653_10_gram547_run16_eq))

def box36653_10_gram547 : Tree 11 := .close 18 0x408640636453605240516531652053a86184a35460526431543165805380438031808150
private theorem box36653_10_gram547_checked : box36653_10_gram547.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram545_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram547_run (by decide +kernel)

def box36653_10_gram545 : Tree 11 := .split 11 0x61206184648360324380532032104051318081502150 0 8 (111268983051703) box36653_10_gram546 box36653_10_gram547
private theorem box36653_10_gram545_checked : box36653_10_gram545.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram544_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram545_run box36653_10_gram545_left_eq box36653_10_gram545_right_eq box36653_10_gram546_checked box36653_10_gram547_checked

private def box36653_10_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram544_right.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a38461846453605261324051543154804380326081306520532061203120321040856052405165803180815021506520))).map Grid.toRows)
private def box36653_10_gram548_run0 : Option (Grid 11) := box36653_10_gram548_run0Rows.map Grid.ofRows
private theorem box36653_10_gram548_run0_eq : (box36653_10_gram544_right.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a38461846453605261324051543154804380326081306520532061203120321040856052405165803180815021506520)) = box36653_10_gram548_run0 := by decide +kernel

private def box36653_10_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram548_run0.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a384618464536052613240515431548043803260813065205320612031203210))).map Grid.toRows)
private def box36653_10_gram548_run8 : Option (Grid 11) := box36653_10_gram548_run8Rows.map Grid.ofRows
private theorem box36653_10_gram548_run8_eq : (box36653_10_gram548_run0.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a384618464536052613240515431548043803260813065205320612031203210)) = box36653_10_gram548_run8 := by decide +kernel

private def box36653_10_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram548_run8.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a3846184645360526132405154315480))).map Grid.toRows)
private def box36653_10_gram548_run16 : Option (Grid 11) := box36653_10_gram548_run16Rows.map Grid.ofRows
private theorem box36653_10_gram548_run16_eq : (box36653_10_gram548_run8.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a3846184645360526132405154315480)) = box36653_10_gram548_run16 := by decide +kernel

private def box36653_10_gram548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram548_run16.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260))).map Grid.toRows)
private def box36653_10_gram548_run24 : Option (Grid 11) := box36653_10_gram548_run24Rows.map Grid.ofRows
private theorem box36653_10_gram548_run24_eq : (box36653_10_gram548_run16.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260)) = box36653_10_gram548_run24 := by decide +kernel

private def box36653_10_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram548_run24.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320))).map Grid.toRows)
private def box36653_10_gram548_run32 : Option (Grid 11) := box36653_10_gram548_run32Rows.map Grid.ofRows
private theorem box36653_10_gram548_run32_eq : (box36653_10_gram548_run24.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320)) = box36653_10_gram548_run32 := by decide +kernel

private def box36653_10_gram548_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram548_run32.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a354))).map Grid.toRows)
private def box36653_10_gram548_run40 : Option (Grid 11) := box36653_10_gram548_run40Rows.map Grid.ofRows
private theorem box36653_10_gram548_run40_eq : (box36653_10_gram548_run32.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a354)) = box36653_10_gram548_run40 := by decide +kernel

private def box36653_10_gram548_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram548_run40.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a35461436052))).map Grid.toRows)
private def box36653_10_gram548_run48 : Option (Grid 11) := box36653_10_gram548_run48Rows.map Grid.ofRows
private theorem box36653_10_gram548_run48_eq : (box36653_10_gram548_run40.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051653154314380652053a8a35461436052)) = box36653_10_gram548_run48 := by decide +kernel

private def box36653_10_gram548_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram548_run48.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051))).map Grid.toRows)
private def box36653_10_gram548_run56 : Option (Grid 11) := box36653_10_gram548_run56Rows.map Grid.ofRows
private theorem box36653_10_gram548_run56_eq : (box36653_10_gram548_run48.bind (run row36653Orientation.signs 8 0x40864063605265206510614360524051)) = box36653_10_gram548_run56 := by decide +kernel

private theorem box36653_10_gram548_run : box36653_10_gram544_right.bind (run row36653Orientation.signs 64 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a38461846453605261324051543154804380326081306520532061203120321040856052405165803180815021506520) = box36653_10_gram548_run56 :=
  run_from_eq row36653Orientation.signs 8 56 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a38461846453605261324051543154804380326081306520532061203120321040856052405165803180815021506520 box36653_10_gram548_run0_eq (run_from_eq row36653Orientation.signs 8 48 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a384618464536052613240515431548043803260813065205320612031203210 box36653_10_gram548_run8_eq (run_from_eq row36653Orientation.signs 8 40 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a3846184645360526132405154315480 box36653_10_gram548_run16_eq (run_from_eq row36653Orientation.signs 8 32 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260 box36653_10_gram548_run24_eq (run_from_eq row36653Orientation.signs 8 24 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320 box36653_10_gram548_run32_eq (run_from_eq row36653Orientation.signs 8 16 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a354 box36653_10_gram548_run40_eq (run_from_eq row36653Orientation.signs 8 8 0x40864063605265206510614360524051653154314380652053a8a35461436052 box36653_10_gram548_run48_eq (box36653_10_gram548_run56_eq)))))))

def box36653_10_gram548 : Tree 11 := .close 64 0x40864063605265206510614360524051653154314380652053a8a354614360524051643154314380652053a86184a35465436052405164315431813065205320312053a86184a3546431543143803260a38461846453605261324051543154804380326081306520532061203120321040856052405165803180815021506520
private theorem box36653_10_gram548_checked : box36653_10_gram548.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram544_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram548_run (by decide +kernel)

def box36653_10_gram544 : Tree 11 := .split 3 0x603232103180 0 5 (186420925855643) box36653_10_gram545 box36653_10_gram548
private theorem box36653_10_gram544_checked : box36653_10_gram544.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram543_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram544_run box36653_10_gram544_left_eq box36653_10_gram544_right_eq box36653_10_gram545_checked box36653_10_gram548_checked

private theorem box36653_10_gram549_run : box36653_10_gram543_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram543_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram543_right

private def box36653_10_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram543_right 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram549_left : Option (Grid 11) := box36653_10_gram549_leftRows.map Grid.ofRows
private theorem box36653_10_gram549_left_eq : splitChild? row36653Orientation.signs box36653_10_gram543_right 0 0 0 5 (186420925855643) false = box36653_10_gram549_left := by decide +kernel

private def box36653_10_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram543_right 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram549_right : Option (Grid 11) := box36653_10_gram549_rightRows.map Grid.ofRows
private theorem box36653_10_gram549_right_eq : splitChild? row36653Orientation.signs box36653_10_gram543_right 0 0 0 5 (186420925855643) true = box36653_10_gram549_right := by decide +kernel

private def box36653_10_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram549_left.bind (run row36653Orientation.signs 8 0x326054a161205310a1854051318081502150))).map Grid.toRows)
private def box36653_10_gram550_run0 : Option (Grid 11) := box36653_10_gram550_run0Rows.map Grid.ofRows
private theorem box36653_10_gram550_run0_eq : (box36653_10_gram549_left.bind (run row36653Orientation.signs 8 0x326054a161205310a1854051318081502150)) = box36653_10_gram550_run0 := by decide +kernel

private def box36653_10_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram550_run0.bind (run row36653Orientation.signs 1 0x3260))).map Grid.toRows)
private def box36653_10_gram550_run8 : Option (Grid 11) := box36653_10_gram550_run8Rows.map Grid.ofRows
private theorem box36653_10_gram550_run8_eq : (box36653_10_gram550_run0.bind (run row36653Orientation.signs 1 0x3260)) = box36653_10_gram550_run8 := by decide +kernel

private theorem box36653_10_gram550_run : box36653_10_gram549_left.bind (run row36653Orientation.signs 9 0x326054a161205310a1854051318081502150) = box36653_10_gram550_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x326054a161205310a1854051318081502150 box36653_10_gram550_run0_eq (box36653_10_gram550_run8_eq)

private def box36653_10_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram550_run8 0 0 0 8 (111268983051703) false).map Grid.toRows)
private def box36653_10_gram550_left : Option (Grid 11) := box36653_10_gram550_leftRows.map Grid.ofRows
private theorem box36653_10_gram550_left_eq : splitChild? row36653Orientation.signs box36653_10_gram550_run8 0 0 0 8 (111268983051703) false = box36653_10_gram550_left := by decide +kernel

private def box36653_10_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram550_run8 0 0 0 8 (111268983051703) true).map Grid.toRows)
private def box36653_10_gram550_right : Option (Grid 11) := box36653_10_gram550_rightRows.map Grid.ofRows
private theorem box36653_10_gram550_right_eq : splitChild? row36653Orientation.signs box36653_10_gram550_run8 0 0 0 8 (111268983051703) true = box36653_10_gram550_right := by decide +kernel

private def box36653_10_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram550_left.bind (run row36653Orientation.signs 8 0x85328241324142314321438032104286645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_10_gram551_run0 : Option (Grid 11) := box36653_10_gram551_run0Rows.map Grid.ofRows
private theorem box36653_10_gram551_run0_eq : (box36653_10_gram550_left.bind (run row36653Orientation.signs 8 0x85328241324142314321438032104286645365824081423153804380318082508150)) = box36653_10_gram551_run0 := by decide +kernel

private def box36653_10_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram551_run0.bind (run row36653Orientation.signs 8 0x853282413241423143214380321042866453))).map Grid.toRows)
private def box36653_10_gram551_run8 : Option (Grid 11) := box36653_10_gram551_run8Rows.map Grid.ofRows
private theorem box36653_10_gram551_run8_eq : (box36653_10_gram551_run0.bind (run row36653Orientation.signs 8 0x853282413241423143214380321042866453)) = box36653_10_gram551_run8 := by decide +kernel

private def box36653_10_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram551_run8.bind (run row36653Orientation.signs 1 0x8532))).map Grid.toRows)
private def box36653_10_gram551_run16 : Option (Grid 11) := box36653_10_gram551_run16Rows.map Grid.ofRows
private theorem box36653_10_gram551_run16_eq : (box36653_10_gram551_run8.bind (run row36653Orientation.signs 1 0x8532)) = box36653_10_gram551_run16 := by decide +kernel

private theorem box36653_10_gram551_run : box36653_10_gram550_left.bind (run row36653Orientation.signs 17 0x85328241324142314321438032104286645365824081423153804380318082508150) = box36653_10_gram551_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x85328241324142314321438032104286645365824081423153804380318082508150 box36653_10_gram551_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x853282413241423143214380321042866453 box36653_10_gram551_run8_eq (box36653_10_gram551_run16_eq))

def box36653_10_gram551 : Tree 11 := .close 17 0x85328241324142314321438032104286645365824081423153804380318082508150
private theorem box36653_10_gram551_checked : box36653_10_gram551.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram550_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram551_run (by decide +kernel)

private def box36653_10_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram550_right.bind (run row36653Orientation.signs 8 0x216521a465846184a1545463645361536582824154314321321053a84286a285a3846483423153804380318082508150))).map Grid.toRows)
private def box36653_10_gram552_run0 : Option (Grid 11) := box36653_10_gram552_run0Rows.map Grid.ofRows
private theorem box36653_10_gram552_run0_eq : (box36653_10_gram550_right.bind (run row36653Orientation.signs 8 0x216521a465846184a1545463645361536582824154314321321053a84286a285a3846483423153804380318082508150)) = box36653_10_gram552_run0 := by decide +kernel

private def box36653_10_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram552_run0.bind (run row36653Orientation.signs 8 0x216521a465846184a1545463645361536582824154314321321053a84286a285))).map Grid.toRows)
private def box36653_10_gram552_run8 : Option (Grid 11) := box36653_10_gram552_run8Rows.map Grid.ofRows
private theorem box36653_10_gram552_run8_eq : (box36653_10_gram552_run0.bind (run row36653Orientation.signs 8 0x216521a465846184a1545463645361536582824154314321321053a84286a285)) = box36653_10_gram552_run8 := by decide +kernel

private def box36653_10_gram552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram552_run8.bind (run row36653Orientation.signs 8 0x216521a465846184a154546364536153))).map Grid.toRows)
private def box36653_10_gram552_run16 : Option (Grid 11) := box36653_10_gram552_run16Rows.map Grid.ofRows
private theorem box36653_10_gram552_run16_eq : (box36653_10_gram552_run8.bind (run row36653Orientation.signs 8 0x216521a465846184a154546364536153)) = box36653_10_gram552_run16 := by decide +kernel

private theorem box36653_10_gram552_run : box36653_10_gram550_right.bind (run row36653Orientation.signs 24 0x216521a465846184a1545463645361536582824154314321321053a84286a285a3846483423153804380318082508150) = box36653_10_gram552_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x216521a465846184a1545463645361536582824154314321321053a84286a285a3846483423153804380318082508150 box36653_10_gram552_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x216521a465846184a1545463645361536582824154314321321053a84286a285 box36653_10_gram552_run8_eq (box36653_10_gram552_run16_eq))

def box36653_10_gram552 : Tree 11 := .close 24 0x216521a465846184a1545463645361536582824154314321321053a84286a285a3846483423153804380318082508150
private theorem box36653_10_gram552_checked : box36653_10_gram552.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram550_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram552_run (by decide +kernel)

def box36653_10_gram550 : Tree 11 := .split 9 0x326054a161205310a1854051318081502150 0 8 (111268983051703) box36653_10_gram551 box36653_10_gram552
private theorem box36653_10_gram550_checked : box36653_10_gram550.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram549_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram550_run box36653_10_gram550_left_eq box36653_10_gram550_right_eq box36653_10_gram551_checked box36653_10_gram552_checked

private def box36653_10_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram549_right.bind (run row36653Orientation.signs 6 0x531031204051326031802150))).map Grid.toRows)
private def box36653_10_gram553_run0 : Option (Grid 11) := box36653_10_gram553_run0Rows.map Grid.ofRows
private theorem box36653_10_gram553_run0_eq : (box36653_10_gram549_right.bind (run row36653Orientation.signs 6 0x531031204051326031802150)) = box36653_10_gram553_run0 := by decide +kernel

private theorem box36653_10_gram553_run : box36653_10_gram549_right.bind (run row36653Orientation.signs 6 0x531031204051326031802150) = box36653_10_gram553_run0 :=
  box36653_10_gram553_run0_eq

private def box36653_10_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram553_run0 0 0 0 8 (111268983051703) false).map Grid.toRows)
private def box36653_10_gram553_left : Option (Grid 11) := box36653_10_gram553_leftRows.map Grid.ofRows
private theorem box36653_10_gram553_left_eq : splitChild? row36653Orientation.signs box36653_10_gram553_run0 0 0 0 8 (111268983051703) false = box36653_10_gram553_left := by decide +kernel

private def box36653_10_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram553_run0 0 0 0 8 (111268983051703) true).map Grid.toRows)
private def box36653_10_gram553_right : Option (Grid 11) := box36653_10_gram553_rightRows.map Grid.ofRows
private theorem box36653_10_gram553_right_eq : splitChild? row36653Orientation.signs box36653_10_gram553_run0 0 0 0 8 (111268983051703) true = box36653_10_gram553_right := by decide +kernel

private def box36653_10_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram553_left.bind (run row36653Orientation.signs 8 0x43214380318042864085316581a46184546364536582a142405182414286a285645365825431423153804380318082508150))).map Grid.toRows)
private def box36653_10_gram554_run0 : Option (Grid 11) := box36653_10_gram554_run0Rows.map Grid.ofRows
private theorem box36653_10_gram554_run0_eq : (box36653_10_gram553_left.bind (run row36653Orientation.signs 8 0x43214380318042864085316581a46184546364536582a142405182414286a285645365825431423153804380318082508150)) = box36653_10_gram554_run0 := by decide +kernel

private def box36653_10_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram554_run0.bind (run row36653Orientation.signs 8 0x43214380318042864085316581a46184546364536582a142405182414286a2856453))).map Grid.toRows)
private def box36653_10_gram554_run8 : Option (Grid 11) := box36653_10_gram554_run8Rows.map Grid.ofRows
private theorem box36653_10_gram554_run8_eq : (box36653_10_gram554_run0.bind (run row36653Orientation.signs 8 0x43214380318042864085316581a46184546364536582a142405182414286a2856453)) = box36653_10_gram554_run8 := by decide +kernel

private def box36653_10_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram554_run8.bind (run row36653Orientation.signs 8 0x43214380318042864085316581a461845463))).map Grid.toRows)
private def box36653_10_gram554_run16 : Option (Grid 11) := box36653_10_gram554_run16Rows.map Grid.ofRows
private theorem box36653_10_gram554_run16_eq : (box36653_10_gram554_run8.bind (run row36653Orientation.signs 8 0x43214380318042864085316581a461845463)) = box36653_10_gram554_run16 := by decide +kernel

private def box36653_10_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram554_run16.bind (run row36653Orientation.signs 1 0x4321))).map Grid.toRows)
private def box36653_10_gram554_run24 : Option (Grid 11) := box36653_10_gram554_run24Rows.map Grid.ofRows
private theorem box36653_10_gram554_run24_eq : (box36653_10_gram554_run16.bind (run row36653Orientation.signs 1 0x4321)) = box36653_10_gram554_run24 := by decide +kernel

private theorem box36653_10_gram554_run : box36653_10_gram553_left.bind (run row36653Orientation.signs 25 0x43214380318042864085316581a46184546364536582a142405182414286a285645365825431423153804380318082508150) = box36653_10_gram554_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x43214380318042864085316581a46184546364536582a142405182414286a285645365825431423153804380318082508150 box36653_10_gram554_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x43214380318042864085316581a46184546364536582a142405182414286a2856453 box36653_10_gram554_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x43214380318042864085316581a461845463 box36653_10_gram554_run16_eq (box36653_10_gram554_run24_eq)))

def box36653_10_gram554 : Tree 11 := .close 25 0x43214380318042864085316581a46184546364536582a142405182414286a285645365825431423153804380318082508150
private theorem box36653_10_gram554_checked : box36653_10_gram554.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram553_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram554_run (by decide +kernel)

private def box36653_10_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram553_right.bind (run row36653Orientation.signs 8 0x50424032405132415431423143214380318081404286408364534051543143214380321053a84286a354645340515431423153804380318082508150))).map Grid.toRows)
private def box36653_10_gram555_run0 : Option (Grid 11) := box36653_10_gram555_run0Rows.map Grid.ofRows
private theorem box36653_10_gram555_run0_eq : (box36653_10_gram553_right.bind (run row36653Orientation.signs 8 0x50424032405132415431423143214380318081404286408364534051543143214380321053a84286a354645340515431423153804380318082508150)) = box36653_10_gram555_run0 := by decide +kernel

private def box36653_10_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram555_run0.bind (run row36653Orientation.signs 8 0x50424032405132415431423143214380318081404286408364534051543143214380321053a84286a3546453))).map Grid.toRows)
private def box36653_10_gram555_run8 : Option (Grid 11) := box36653_10_gram555_run8Rows.map Grid.ofRows
private theorem box36653_10_gram555_run8_eq : (box36653_10_gram555_run0.bind (run row36653Orientation.signs 8 0x50424032405132415431423143214380318081404286408364534051543143214380321053a84286a3546453)) = box36653_10_gram555_run8 := by decide +kernel

private def box36653_10_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram555_run8.bind (run row36653Orientation.signs 8 0x50424032405132415431423143214380318081404286408364534051))).map Grid.toRows)
private def box36653_10_gram555_run16 : Option (Grid 11) := box36653_10_gram555_run16Rows.map Grid.ofRows
private theorem box36653_10_gram555_run16_eq : (box36653_10_gram555_run8.bind (run row36653Orientation.signs 8 0x50424032405132415431423143214380318081404286408364534051)) = box36653_10_gram555_run16 := by decide +kernel

private def box36653_10_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram555_run16.bind (run row36653Orientation.signs 6 0x504240324051324154314231))).map Grid.toRows)
private def box36653_10_gram555_run24 : Option (Grid 11) := box36653_10_gram555_run24Rows.map Grid.ofRows
private theorem box36653_10_gram555_run24_eq : (box36653_10_gram555_run16.bind (run row36653Orientation.signs 6 0x504240324051324154314231)) = box36653_10_gram555_run24 := by decide +kernel

private theorem box36653_10_gram555_run : box36653_10_gram553_right.bind (run row36653Orientation.signs 30 0x50424032405132415431423143214380318081404286408364534051543143214380321053a84286a354645340515431423153804380318082508150) = box36653_10_gram555_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x50424032405132415431423143214380318081404286408364534051543143214380321053a84286a354645340515431423153804380318082508150 box36653_10_gram555_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x50424032405132415431423143214380318081404286408364534051543143214380321053a84286a3546453 box36653_10_gram555_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x50424032405132415431423143214380318081404286408364534051 box36653_10_gram555_run16_eq (box36653_10_gram555_run24_eq)))

def box36653_10_gram555 : Tree 11 := .close 30 0x50424032405132415431423143214380318081404286408364534051543143214380321053a84286a354645340515431423153804380318082508150
private theorem box36653_10_gram555_checked : box36653_10_gram555.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram553_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram555_run (by decide +kernel)

def box36653_10_gram553 : Tree 11 := .split 6 0x531031204051326031802150 0 8 (111268983051703) box36653_10_gram554 box36653_10_gram555
private theorem box36653_10_gram553_checked : box36653_10_gram553.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram549_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram553_run box36653_10_gram553_left_eq box36653_10_gram553_right_eq box36653_10_gram554_checked box36653_10_gram555_checked

def box36653_10_gram549 : Tree 11 := .split 0 0x0 0 5 (186420925855643) box36653_10_gram550 box36653_10_gram553
private theorem box36653_10_gram549_checked : box36653_10_gram549.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram543_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram549_run box36653_10_gram549_left_eq box36653_10_gram549_right_eq box36653_10_gram550_checked box36653_10_gram553_checked

def box36653_10_gram543 : Tree 11 := .split 0 0x0 5 8 (-73693011649734) box36653_10_gram544 box36653_10_gram549
private theorem box36653_10_gram543_checked : box36653_10_gram543.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram542_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram543_run box36653_10_gram543_left_eq box36653_10_gram543_right_eq box36653_10_gram544_checked box36653_10_gram549_checked

private def box36653_10_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram542_right.bind (run row36653Orientation.signs 8 0xa38443804051813031205410405132603210608340833180))).map Grid.toRows)
private def box36653_10_gram556_run0 : Option (Grid 11) := box36653_10_gram556_run0Rows.map Grid.ofRows
private theorem box36653_10_gram556_run0_eq : (box36653_10_gram542_right.bind (run row36653Orientation.signs 8 0xa38443804051813031205410405132603210608340833180)) = box36653_10_gram556_run0 := by decide +kernel

private def box36653_10_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram556_run0.bind (run row36653Orientation.signs 4 0xa384438040518130))).map Grid.toRows)
private def box36653_10_gram556_run8 : Option (Grid 11) := box36653_10_gram556_run8Rows.map Grid.ofRows
private theorem box36653_10_gram556_run8_eq : (box36653_10_gram556_run0.bind (run row36653Orientation.signs 4 0xa384438040518130)) = box36653_10_gram556_run8 := by decide +kernel

private theorem box36653_10_gram556_run : box36653_10_gram542_right.bind (run row36653Orientation.signs 12 0xa38443804051813031205410405132603210608340833180) = box36653_10_gram556_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa38443804051813031205410405132603210608340833180 box36653_10_gram556_run0_eq (box36653_10_gram556_run8_eq)

private def box36653_10_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram556_run8 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram556_left : Option (Grid 11) := box36653_10_gram556_leftRows.map Grid.ofRows
private theorem box36653_10_gram556_left_eq : splitChild? row36653Orientation.signs box36653_10_gram556_run8 0 0 5 8 (-73693011649734) false = box36653_10_gram556_left := by decide +kernel

private def box36653_10_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram556_run8 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram556_right : Option (Grid 11) := box36653_10_gram556_rightRows.map Grid.ofRows
private theorem box36653_10_gram556_right_eq : splitChild? row36653Orientation.signs box36653_10_gram556_run8 0 0 5 8 (-73693011649734) true = box36653_10_gram556_right := by decide +kernel

private def box36653_10_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram556_left.bind (run row36653Orientation.signs 8 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063a643605240515431438064306520532053a84085605240516580548031808150))).map Grid.toRows)
private def box36653_10_gram557_run0 : Option (Grid 11) := box36653_10_gram557_run0Rows.map Grid.ofRows
private theorem box36653_10_gram557_run0_eq : (box36653_10_gram556_left.bind (run row36653Orientation.signs 8 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063a643605240515431438064306520532053a84085605240516580548031808150)) = box36653_10_gram557_run0 := by decide +kernel

private def box36653_10_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram557_run0.bind (run row36653Orientation.signs 8 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063a6436052405154314380643065205320))).map Grid.toRows)
private def box36653_10_gram557_run8 : Option (Grid 11) := box36653_10_gram557_run8Rows.map Grid.ofRows
private theorem box36653_10_gram557_run8_eq : (box36653_10_gram557_run0.bind (run row36653Orientation.signs 8 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063a6436052405154314380643065205320)) = box36653_10_gram557_run8 := by decide +kernel

private def box36653_10_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram557_run8.bind (run row36653Orientation.signs 8 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063))).map Grid.toRows)
private def box36653_10_gram557_run16 : Option (Grid 11) := box36653_10_gram557_run16Rows.map Grid.ofRows
private theorem box36653_10_gram557_run16_eq : (box36653_10_gram557_run8.bind (run row36653Orientation.signs 8 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063)) = box36653_10_gram557_run16 := by decide +kernel

private def box36653_10_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram557_run16.bind (run row36653Orientation.signs 8 0x50626531316053a8a35461436052643154314380))).map Grid.toRows)
private def box36653_10_gram557_run24 : Option (Grid 11) := box36653_10_gram557_run24Rows.map Grid.ofRows
private theorem box36653_10_gram557_run24_eq : (box36653_10_gram557_run16.bind (run row36653Orientation.signs 8 0x50626531316053a8a35461436052643154314380)) = box36653_10_gram557_run24 := by decide +kernel

private def box36653_10_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram557_run24.bind (run row36653Orientation.signs 2 0x50626531))).map Grid.toRows)
private def box36653_10_gram557_run32 : Option (Grid 11) := box36653_10_gram557_run32Rows.map Grid.ofRows
private theorem box36653_10_gram557_run32_eq : (box36653_10_gram557_run24.bind (run row36653Orientation.signs 2 0x50626531)) = box36653_10_gram557_run32 := by decide +kernel

private theorem box36653_10_gram557_run : box36653_10_gram556_left.bind (run row36653Orientation.signs 34 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063a643605240515431438064306520532053a84085605240516580548031808150) = box36653_10_gram557_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063a643605240515431438064306520532053a84085605240516580548031808150 box36653_10_gram557_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063a6436052405154314380643065205320 box36653_10_gram557_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063 box36653_10_gram557_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x50626531316053a8a35461436052643154314380 box36653_10_gram557_run24_eq (box36653_10_gram557_run32_eq))))

def box36653_10_gram557 : Tree 11 := .close 34 0x50626531316053a8a3546143605264315431438053606520612065a853a86184a3544063a643605240515431438064306520532053a84085605240516580548031808150
private theorem box36653_10_gram557_checked : box36653_10_gram557.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram556_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram557_run (by decide +kernel)

private def box36653_10_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram556_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram558_run0 : Option (Grid 11) := box36653_10_gram558_run0Rows.map Grid.ofRows
private theorem box36653_10_gram558_run0_eq : (box36653_10_gram556_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram558_run0 := by decide +kernel

private theorem box36653_10_gram558_run : box36653_10_gram556_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram558_run0 :=
  box36653_10_gram558_run0_eq

private def box36653_10_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram558_run0 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram558_left : Option (Grid 11) := box36653_10_gram558_leftRows.map Grid.ofRows
private theorem box36653_10_gram558_left_eq : splitChild? row36653Orientation.signs box36653_10_gram558_run0 0 0 0 5 (186420925855643) false = box36653_10_gram558_left := by decide +kernel

private def box36653_10_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram558_run0 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram558_right : Option (Grid 11) := box36653_10_gram558_rightRows.map Grid.ofRows
private theorem box36653_10_gram558_right_eq : splitChild? row36653Orientation.signs box36653_10_gram558_run0 0 0 0 5 (186420925855643) true = box36653_10_gram558_right := by decide +kernel

private def box36653_10_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram558_left.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a3546483654340515431438081508130532061203120321040515431318081502150652053205410))).map Grid.toRows)
private def box36653_10_gram559_run0 : Option (Grid 11) := box36653_10_gram559_run0Rows.map Grid.ofRows
private theorem box36653_10_gram559_run0_eq : (box36653_10_gram558_left.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a3546483654340515431438081508130532061203120321040515431318081502150652053205410)) = box36653_10_gram559_run0 := by decide +kernel

private def box36653_10_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram559_run0.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a35464836543405154314380815081305320612031203210))).map Grid.toRows)
private def box36653_10_gram559_run8 : Option (Grid 11) := box36653_10_gram559_run8Rows.map Grid.ofRows
private theorem box36653_10_gram559_run8_eq : (box36653_10_gram559_run0.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a35464836543405154314380815081305320612031203210)) = box36653_10_gram559_run8 := by decide +kernel

private def box36653_10_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram559_run8.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a354648365434051))).map Grid.toRows)
private def box36653_10_gram559_run16 : Option (Grid 11) := box36653_10_gram559_run16Rows.map Grid.ofRows
private theorem box36653_10_gram559_run16_eq : (box36653_10_gram559_run8.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a354648365434051)) = box36653_10_gram559_run16 := by decide +kernel

private def box36653_10_gram559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram559_run16.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a3546543605240516431))).map Grid.toRows)
private def box36653_10_gram559_run24 : Option (Grid 11) := box36653_10_gram559_run24Rows.map Grid.ofRows
private theorem box36653_10_gram559_run24_eq : (box36653_10_gram559_run16.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a3546543605240516431)) = box36653_10_gram559_run24 := by decide +kernel

private def box36653_10_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram559_run24.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520))).map Grid.toRows)
private def box36653_10_gram559_run32 : Option (Grid 11) := box36653_10_gram559_run32Rows.map Grid.ofRows
private theorem box36653_10_gram559_run32_eq : (box36653_10_gram559_run24.bind (run row36653Orientation.signs 8 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520)) = box36653_10_gram559_run32 := by decide +kernel

private def box36653_10_gram559_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram559_run32.bind (run row36653Orientation.signs 8 0x54606520651054104086648540636052405165315431316065206120))).map Grid.toRows)
private def box36653_10_gram559_run40 : Option (Grid 11) := box36653_10_gram559_run40Rows.map Grid.ofRows
private theorem box36653_10_gram559_run40_eq : (box36653_10_gram559_run32.bind (run row36653Orientation.signs 8 0x54606520651054104086648540636052405165315431316065206120)) = box36653_10_gram559_run40 := by decide +kernel

private def box36653_10_gram559_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram559_run40.bind (run row36653Orientation.signs 6 0x546065206510541040866485))).map Grid.toRows)
private def box36653_10_gram559_run48 : Option (Grid 11) := box36653_10_gram559_run48Rows.map Grid.ofRows
private theorem box36653_10_gram559_run48_eq : (box36653_10_gram559_run40.bind (run row36653Orientation.signs 6 0x546065206510541040866485)) = box36653_10_gram559_run48 := by decide +kernel

private theorem box36653_10_gram559_run : box36653_10_gram558_left.bind (run row36653Orientation.signs 54 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a3546483654340515431438081508130532061203120321040515431318081502150652053205410) = box36653_10_gram559_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a3546483654340515431438081508130532061203120321040515431318081502150652053205410 box36653_10_gram559_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a35464836543405154314380815081305320612031203210 box36653_10_gram559_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a354648365434051 box36653_10_gram559_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a3546543605240516431 box36653_10_gram559_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520 box36653_10_gram559_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x54606520651054104086648540636052405165315431316065206120 box36653_10_gram559_run40_eq (box36653_10_gram559_run48_eq))))))

def box36653_10_gram559 : Tree 11 := .close 54 0x5460652065105410408664854063605240516531543131606520612053a8a354614360526431543143806520612053a86184a35465436052405164315431438053a86184a3546483654340515431438081508130532061203120321040515431318081502150652053205410
private theorem box36653_10_gram559_checked : box36653_10_gram559.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram558_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram559_run (by decide +kernel)

private def box36653_10_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram558_right.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a35464536052405154314380813065205320612031203210605240515431658031808150215065205320))).map Grid.toRows)
private def box36653_10_gram560_run0 : Option (Grid 11) := box36653_10_gram560_run0Rows.map Grid.ofRows
private theorem box36653_10_gram560_run0_eq : (box36653_10_gram558_right.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a35464536052405154314380813065205320612031203210605240515431658031808150215065205320)) = box36653_10_gram560_run0 := by decide +kernel

private def box36653_10_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram560_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a354645360524051543143808130652053206120312032106052))).map Grid.toRows)
private def box36653_10_gram560_run8 : Option (Grid 11) := box36653_10_gram560_run8Rows.map Grid.ofRows
private theorem box36653_10_gram560_run8_eq : (box36653_10_gram560_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a354645360524051543143808130652053206120312032106052)) = box36653_10_gram560_run8 := by decide +kernel

private def box36653_10_gram560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram560_run8.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a3546453605240515431))).map Grid.toRows)
private def box36653_10_gram560_run16 : Option (Grid 11) := box36653_10_gram560_run16Rows.map Grid.ofRows
private theorem box36653_10_gram560_run16_eq : (box36653_10_gram560_run8.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a3546453605240515431)) = box36653_10_gram560_run16 := by decide +kernel

private def box36653_10_gram560_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram560_run16.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380))).map Grid.toRows)
private def box36653_10_gram560_run24 : Option (Grid 11) := box36653_10_gram560_run24Rows.map Grid.ofRows
private theorem box36653_10_gram560_run24_eq : (box36653_10_gram560_run16.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380)) = box36653_10_gram560_run24 := by decide +kernel

private def box36653_10_gram560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram560_run24.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a3544063))).map Grid.toRows)
private def box36653_10_gram560_run32 : Option (Grid 11) := box36653_10_gram560_run32Rows.map Grid.ofRows
private theorem box36653_10_gram560_run32_eq : (box36653_10_gram560_run24.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380316065205320612053a8548664856584a3544063)) = box36653_10_gram560_run32 := by decide +kernel

private def box36653_10_gram560_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram560_run32.bind (run row36653Orientation.signs 8 0x6084406364536052405165315431438031606520))).map Grid.toRows)
private def box36653_10_gram560_run40 : Option (Grid 11) := box36653_10_gram560_run40Rows.map Grid.ofRows
private theorem box36653_10_gram560_run40_eq : (box36653_10_gram560_run32.bind (run row36653Orientation.signs 8 0x6084406364536052405165315431438031606520)) = box36653_10_gram560_run40 := by decide +kernel

private def box36653_10_gram560_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram560_run40.bind (run row36653Orientation.signs 2 0x60844063))).map Grid.toRows)
private def box36653_10_gram560_run48 : Option (Grid 11) := box36653_10_gram560_run48Rows.map Grid.ofRows
private theorem box36653_10_gram560_run48_eq : (box36653_10_gram560_run40.bind (run row36653Orientation.signs 2 0x60844063)) = box36653_10_gram560_run48 := by decide +kernel

private theorem box36653_10_gram560_run : box36653_10_gram558_right.bind (run row36653Orientation.signs 50 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a35464536052405154314380813065205320612031203210605240515431658031808150215065205320) = box36653_10_gram560_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a35464536052405154314380813065205320612031203210605240515431658031808150215065205320 box36653_10_gram560_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a354645360524051543143808130652053206120312032106052 box36653_10_gram560_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a3546453605240515431 box36653_10_gram560_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380 box36653_10_gram560_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x60844063645360524051653154314380316065205320612053a8548664856584a3544063 box36653_10_gram560_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x6084406364536052405165315431438031606520 box36653_10_gram560_run40_eq (box36653_10_gram560_run48_eq))))))

def box36653_10_gram560 : Tree 11 := .close 50 0x60844063645360524051653154314380316065205320612053a8548664856584a354406361436052326140516531643154314380652053a86184a35464536052405154314380813065205320612031203210605240515431658031808150215065205320
private theorem box36653_10_gram560_checked : box36653_10_gram560.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram558_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram560_run (by decide +kernel)

def box36653_10_gram558 : Tree 11 := .split 1 0x53a8 0 5 (186420925855643) box36653_10_gram559 box36653_10_gram560
private theorem box36653_10_gram558_checked : box36653_10_gram558.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram556_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram558_run box36653_10_gram558_left_eq box36653_10_gram558_right_eq box36653_10_gram559_checked box36653_10_gram560_checked

def box36653_10_gram556 : Tree 11 := .split 12 0xa38443804051813031205410405132603210608340833180 5 8 (-73693011649734) box36653_10_gram557 box36653_10_gram558
private theorem box36653_10_gram556_checked : box36653_10_gram556.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram542_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram556_run box36653_10_gram556_left_eq box36653_10_gram556_right_eq box36653_10_gram557_checked box36653_10_gram558_checked

def box36653_10_gram542 : Tree 11 := .split 2 0x42512150 0 8 (123794306852360) box36653_10_gram543 box36653_10_gram556
private theorem box36653_10_gram542_checked : box36653_10_gram542.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram520_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram542_run box36653_10_gram542_left_eq box36653_10_gram542_right_eq box36653_10_gram543_checked box36653_10_gram556_checked

def box36653_10_gram520 : Tree 11 := .split 0 0x0 0 5 (173895602054986) box36653_10_gram521 box36653_10_gram542
theorem box36653_10_gram520_checked : box36653_10_gram520.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram519_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram520_run box36653_10_gram520_left_eq box36653_10_gram520_right_eq box36653_10_gram521_checked box36653_10_gram542_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
