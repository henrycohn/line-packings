module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.Bounds

/-! # Gram checks for row 5498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5498_13_gram2_run : box5498_13_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram1_left

private def box5498_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram1_left 0 0 2 8 (-163640562402262) false).map Grid.toRows)
private def box5498_13_gram2_left : Option (Grid 12) := box5498_13_gram2_leftRows.map Grid.ofRows
private theorem box5498_13_gram2_left_eq : splitChild? row5498Orientation.signs box5498_13_gram1_left 0 0 2 8 (-163640562402262) false = box5498_13_gram2_left := by decide +kernel

private def box5498_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram1_left 0 0 2 8 (-163640562402262) true).map Grid.toRows)
private def box5498_13_gram2_right : Option (Grid 12) := box5498_13_gram2_rightRows.map Grid.ofRows
private theorem box5498_13_gram2_right_eq : splitChild? row5498Orientation.signs box5498_13_gram1_left 0 0 2 8 (-163640562402262) true = box5498_13_gram2_right := by decide +kernel

private def box5498_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram2_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_13_gram3_run0 : Option (Grid 12) := box5498_13_gram3_run0Rows.map Grid.ofRows
private theorem box5498_13_gram3_run0_eq : (box5498_13_gram2_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_13_gram3_run0 := by decide +kernel

private theorem box5498_13_gram3_run : box5498_13_gram2_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_13_gram3_run0 :=
  box5498_13_gram3_run0_eq

private def box5498_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram3_run0 0 0 3 8 (71446237879838) false).map Grid.toRows)
private def box5498_13_gram3_left : Option (Grid 12) := box5498_13_gram3_leftRows.map Grid.ofRows
private theorem box5498_13_gram3_left_eq : splitChild? row5498Orientation.signs box5498_13_gram3_run0 0 0 3 8 (71446237879838) false = box5498_13_gram3_left := by decide +kernel

private def box5498_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram3_run0 0 0 3 8 (71446237879838) true).map Grid.toRows)
private def box5498_13_gram3_right : Option (Grid 12) := box5498_13_gram3_rightRows.map Grid.ofRows
private theorem box5498_13_gram3_right_eq : splitChild? row5498Orientation.signs box5498_13_gram3_run0 0 0 3 8 (71446237879838) true = box5498_13_gram3_right := by decide +kernel

private def box5498_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_13_gram4_run0 : Option (Grid 12) := box5498_13_gram4_run0Rows.map Grid.ofRows
private theorem box5498_13_gram4_run0_eq : (box5498_13_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_13_gram4_run0 := by decide +kernel

private theorem box5498_13_gram4_run : box5498_13_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_13_gram4_run0 :=
  box5498_13_gram4_run0_eq

private def box5498_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram4_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5498_13_gram4_left : Option (Grid 12) := box5498_13_gram4_leftRows.map Grid.ofRows
private theorem box5498_13_gram4_left_eq : splitChild? row5498Orientation.signs box5498_13_gram4_run0 0 0 2 3 (86627610992118) false = box5498_13_gram4_left := by decide +kernel

private def box5498_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram4_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5498_13_gram4_right : Option (Grid 12) := box5498_13_gram4_rightRows.map Grid.ofRows
private theorem box5498_13_gram4_right_eq : splitChild? row5498Orientation.signs box5498_13_gram4_run0 0 0 2 3 (86627610992118) true = box5498_13_gram4_right := by decide +kernel

private theorem box5498_13_gram5_run : box5498_13_gram4_left.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram4_left :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram4_left

private def box5498_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram4_left 0 0 2 8 (-186300274118918) false).map Grid.toRows)
private def box5498_13_gram5_left : Option (Grid 12) := box5498_13_gram5_leftRows.map Grid.ofRows
private theorem box5498_13_gram5_left_eq : splitChild? row5498Orientation.signs box5498_13_gram4_left 0 0 2 8 (-186300274118918) false = box5498_13_gram5_left := by decide +kernel

private def box5498_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram4_left 0 0 2 8 (-186300274118918) true).map Grid.toRows)
private def box5498_13_gram5_right : Option (Grid 12) := box5498_13_gram5_rightRows.map Grid.ofRows
private theorem box5498_13_gram5_right_eq : splitChild? row5498Orientation.signs box5498_13_gram4_left 0 0 2 8 (-186300274118918) true = box5498_13_gram5_right := by decide +kernel

private def box5498_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652))).map Grid.toRows)
private def box5498_13_gram6_run0 : Option (Grid 12) := box5498_13_gram6_run0Rows.map Grid.ofRows
private theorem box5498_13_gram6_run0_eq : (box5498_13_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652)) = box5498_13_gram6_run0 := by decide +kernel

private theorem box5498_13_gram6_run : box5498_13_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652) = box5498_13_gram6_run0 :=
  box5498_13_gram6_run0_eq

private def box5498_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram6_run0 0 0 3 8 (49564264991083) false).map Grid.toRows)
private def box5498_13_gram6_left : Option (Grid 12) := box5498_13_gram6_leftRows.map Grid.ofRows
private theorem box5498_13_gram6_left_eq : splitChild? row5498Orientation.signs box5498_13_gram6_run0 0 0 3 8 (49564264991083) false = box5498_13_gram6_left := by decide +kernel

private def box5498_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram6_run0 0 0 3 8 (49564264991083) true).map Grid.toRows)
private def box5498_13_gram6_right : Option (Grid 12) := box5498_13_gram6_rightRows.map Grid.ofRows
private theorem box5498_13_gram6_right_eq : splitChild? row5498Orientation.signs box5498_13_gram6_run0 0 0 3 8 (49564264991083) true = box5498_13_gram6_right := by decide +kernel

private def box5498_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram6_left.bind (run row5498Orientation.signs 8 0x317271327285758272317583718353828132213072853285758353875382))).map Grid.toRows)
private def box5498_13_gram7_run0 : Option (Grid 12) := box5498_13_gram7_run0Rows.map Grid.ofRows
private theorem box5498_13_gram7_run0_eq : (box5498_13_gram6_left.bind (run row5498Orientation.signs 8 0x317271327285758272317583718353828132213072853285758353875382)) = box5498_13_gram7_run0 := by decide +kernel

private def box5498_13_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram7_run0.bind (run row5498Orientation.signs 7 0x3172713272857582723175837183))).map Grid.toRows)
private def box5498_13_gram7_run8 : Option (Grid 12) := box5498_13_gram7_run8Rows.map Grid.ofRows
private theorem box5498_13_gram7_run8_eq : (box5498_13_gram7_run0.bind (run row5498Orientation.signs 7 0x3172713272857582723175837183)) = box5498_13_gram7_run8 := by decide +kernel

private theorem box5498_13_gram7_run : box5498_13_gram6_left.bind (run row5498Orientation.signs 15 0x317271327285758272317583718353828132213072853285758353875382) = box5498_13_gram7_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x317271327285758272317583718353828132213072853285758353875382 box5498_13_gram7_run0_eq (box5498_13_gram7_run8_eq)

def box5498_13_gram7 : Tree 12 := .close 15 0x317271327285758272317583718353828132213072853285758353875382
private theorem box5498_13_gram7_checked : box5498_13_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram7_run (by decide +kernel)

private def box5498_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram6_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_13_gram8_run0 : Option (Grid 12) := box5498_13_gram8_run0Rows.map Grid.ofRows
private theorem box5498_13_gram8_run0_eq : (box5498_13_gram6_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_13_gram8_run0 := by decide +kernel

private theorem box5498_13_gram8_run : box5498_13_gram6_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_13_gram8_run0 :=
  box5498_13_gram8_run0_eq

def box5498_13_gram8 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_13_gram8_checked : box5498_13_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram8_run (by decide +kernel)

def box5498_13_gram6 : Tree 12 := .split 3 0x536265828652 3 8 (49564264991083) box5498_13_gram7 box5498_13_gram8
private theorem box5498_13_gram6_checked : box5498_13_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram6_run box5498_13_gram6_left_eq box5498_13_gram6_right_eq box5498_13_gram7_checked box5498_13_gram8_checked

private def box5498_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram5_right.bind (run row5498Orientation.signs 2 0x53626582))).map Grid.toRows)
private def box5498_13_gram9_run0 : Option (Grid 12) := box5498_13_gram9_run0Rows.map Grid.ofRows
private theorem box5498_13_gram9_run0_eq : (box5498_13_gram5_right.bind (run row5498Orientation.signs 2 0x53626582)) = box5498_13_gram9_run0 := by decide +kernel

private theorem box5498_13_gram9_run : box5498_13_gram5_right.bind (run row5498Orientation.signs 2 0x53626582) = box5498_13_gram9_run0 :=
  box5498_13_gram9_run0_eq

private def box5498_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram9_run0 0 0 3 8 (49564264991083) false).map Grid.toRows)
private def box5498_13_gram9_left : Option (Grid 12) := box5498_13_gram9_leftRows.map Grid.ofRows
private theorem box5498_13_gram9_left_eq : splitChild? row5498Orientation.signs box5498_13_gram9_run0 0 0 3 8 (49564264991083) false = box5498_13_gram9_left := by decide +kernel

private def box5498_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram9_run0 0 0 3 8 (49564264991083) true).map Grid.toRows)
private def box5498_13_gram9_right : Option (Grid 12) := box5498_13_gram9_rightRows.map Grid.ofRows
private theorem box5498_13_gram9_right_eq : splitChild? row5498Orientation.signs box5498_13_gram9_run0 0 0 3 8 (49564264991083) true = box5498_13_gram9_right := by decide +kernel

private def box5498_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram9_left.bind (run row5498Orientation.signs 8 0x713272312130728532857583718353828132))).map Grid.toRows)
private def box5498_13_gram10_run0 : Option (Grid 12) := box5498_13_gram10_run0Rows.map Grid.ofRows
private theorem box5498_13_gram10_run0_eq : (box5498_13_gram9_left.bind (run row5498Orientation.signs 8 0x713272312130728532857583718353828132)) = box5498_13_gram10_run0 := by decide +kernel

private def box5498_13_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram10_run0.bind (run row5498Orientation.signs 1 0x7132))).map Grid.toRows)
private def box5498_13_gram10_run8 : Option (Grid 12) := box5498_13_gram10_run8Rows.map Grid.ofRows
private theorem box5498_13_gram10_run8_eq : (box5498_13_gram10_run0.bind (run row5498Orientation.signs 1 0x7132)) = box5498_13_gram10_run8 := by decide +kernel

private theorem box5498_13_gram10_run : box5498_13_gram9_left.bind (run row5498Orientation.signs 9 0x713272312130728532857583718353828132) = box5498_13_gram10_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x713272312130728532857583718353828132 box5498_13_gram10_run0_eq (box5498_13_gram10_run8_eq)

def box5498_13_gram10 : Tree 12 := .close 9 0x713272312130728532857583718353828132
private theorem box5498_13_gram10_checked : box5498_13_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram10_run (by decide +kernel)

private def box5498_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram9_right.bind (run row5498Orientation.signs 4 0x8532538732855382))).map Grid.toRows)
private def box5498_13_gram11_run0 : Option (Grid 12) := box5498_13_gram11_run0Rows.map Grid.ofRows
private theorem box5498_13_gram11_run0_eq : (box5498_13_gram9_right.bind (run row5498Orientation.signs 4 0x8532538732855382)) = box5498_13_gram11_run0 := by decide +kernel

private theorem box5498_13_gram11_run : box5498_13_gram9_right.bind (run row5498Orientation.signs 4 0x8532538732855382) = box5498_13_gram11_run0 :=
  box5498_13_gram11_run0_eq

def box5498_13_gram11 : Tree 12 := .close 4 0x8532538732855382
private theorem box5498_13_gram11_checked : box5498_13_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram11_run (by decide +kernel)

def box5498_13_gram9 : Tree 12 := .split 2 0x53626582 3 8 (49564264991083) box5498_13_gram10 box5498_13_gram11
private theorem box5498_13_gram9_checked : box5498_13_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram9_run box5498_13_gram9_left_eq box5498_13_gram9_right_eq box5498_13_gram10_checked box5498_13_gram11_checked

def box5498_13_gram5 : Tree 12 := .split 0 0x0 2 8 (-186300274118918) box5498_13_gram6 box5498_13_gram9
private theorem box5498_13_gram5_checked : box5498_13_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram5_run box5498_13_gram5_left_eq box5498_13_gram5_right_eq box5498_13_gram6_checked box5498_13_gram9_checked

private def box5498_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram4_right.bind (run row5498Orientation.signs 8 0x61326032321021303210213032102130))).map Grid.toRows)
private def box5498_13_gram12_run0 : Option (Grid 12) := box5498_13_gram12_run0Rows.map Grid.ofRows
private theorem box5498_13_gram12_run0_eq : (box5498_13_gram4_right.bind (run row5498Orientation.signs 8 0x61326032321021303210213032102130)) = box5498_13_gram12_run0 := by decide +kernel

private theorem box5498_13_gram12_run : box5498_13_gram4_right.bind (run row5498Orientation.signs 8 0x61326032321021303210213032102130) = box5498_13_gram12_run0 :=
  box5498_13_gram12_run0_eq

private def box5498_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram12_run0 0 0 2 8 (-186300274118918) false).map Grid.toRows)
private def box5498_13_gram12_left : Option (Grid 12) := box5498_13_gram12_leftRows.map Grid.ofRows
private theorem box5498_13_gram12_left_eq : splitChild? row5498Orientation.signs box5498_13_gram12_run0 0 0 2 8 (-186300274118918) false = box5498_13_gram12_left := by decide +kernel

private def box5498_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram12_run0 0 0 2 8 (-186300274118918) true).map Grid.toRows)
private def box5498_13_gram12_right : Option (Grid 12) := box5498_13_gram12_rightRows.map Grid.ofRows
private theorem box5498_13_gram12_right_eq : splitChild? row5498Orientation.signs box5498_13_gram12_run0 0 0 2 8 (-186300274118918) true = box5498_13_gram12_right := by decide +kernel

private def box5498_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram12_left.bind (run row5498Orientation.signs 8 0xb582b285b5825362b285658280628652))).map Grid.toRows)
private def box5498_13_gram13_run0 : Option (Grid 12) := box5498_13_gram13_run0Rows.map Grid.ofRows
private theorem box5498_13_gram13_run0_eq : (box5498_13_gram12_left.bind (run row5498Orientation.signs 8 0xb582b285b5825362b285658280628652)) = box5498_13_gram13_run0 := by decide +kernel

private theorem box5498_13_gram13_run : box5498_13_gram12_left.bind (run row5498Orientation.signs 8 0xb582b285b5825362b285658280628652) = box5498_13_gram13_run0 :=
  box5498_13_gram13_run0_eq

private def box5498_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram13_run0 0 0 3 8 (49564264991083) false).map Grid.toRows)
private def box5498_13_gram13_left : Option (Grid 12) := box5498_13_gram13_leftRows.map Grid.ofRows
private theorem box5498_13_gram13_left_eq : splitChild? row5498Orientation.signs box5498_13_gram13_run0 0 0 3 8 (49564264991083) false = box5498_13_gram13_left := by decide +kernel

private def box5498_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram13_run0 0 0 3 8 (49564264991083) true).map Grid.toRows)
private def box5498_13_gram13_right : Option (Grid 12) := box5498_13_gram13_rightRows.map Grid.ofRows
private theorem box5498_13_gram13_right_eq : splitChild? row5498Orientation.signs box5498_13_gram13_run0 0 0 3 8 (49564264991083) true = box5498_13_gram13_right := by decide +kernel

private def box5498_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram13_left.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b497508775837483518364528632438142518630512053875087758371835183708381738073538281328032))).map Grid.toRows)
private def box5498_13_gram14_run0 : Option (Grid 12) := box5498_13_gram14_run0Rows.map Grid.ofRows
private theorem box5498_13_gram14_run0_eq : (box5498_13_gram13_left.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b497508775837483518364528632438142518630512053875087758371835183708381738073538281328032)) = box5498_13_gram14_run0 := by decide +kernel

private def box5498_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram14_run0.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b4975087758374835183645286324381425186305120538750877583))).map Grid.toRows)
private def box5498_13_gram14_run8 : Option (Grid 12) := box5498_13_gram14_run8Rows.map Grid.ofRows
private theorem box5498_13_gram14_run8_eq : (box5498_13_gram14_run0.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b4975087758374835183645286324381425186305120538750877583)) = box5498_13_gram14_run8 := by decide +kernel

private def box5498_13_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram14_run8.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b49750877583748351836452))).map Grid.toRows)
private def box5498_13_gram14_run16 : Option (Grid 12) := box5498_13_gram14_run16Rows.map Grid.ofRows
private theorem box5498_13_gram14_run16_eq : (box5498_13_gram14_run8.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b49750877583748351836452)) = box5498_13_gram14_run16 := by decide +kernel

private def box5498_13_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram14_run16.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b465428364514251652143215120))).map Grid.toRows)
private def box5498_13_gram14_run24 : Option (Grid 12) := box5498_13_gram14_run24Rows.map Grid.ofRows
private theorem box5498_13_gram14_run24_eq : (box5498_13_gram14_run16.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b465428364514251652143215120)) = box5498_13_gram14_run24 := by decide +kernel

private def box5498_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram14_run24.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b46551647583428353425142403164214321))).map Grid.toRows)
private def box5498_13_gram14_run32 : Option (Grid 12) := box5498_13_gram14_run32Rows.map Grid.ofRows
private theorem box5498_13_gram14_run32_eq : (box5498_13_gram14_run24.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b46551647583428353425142403164214321)) = box5498_13_gram14_run32 := by decide +kernel

private def box5498_13_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram14_run32.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b465))).map Grid.toRows)
private def box5498_13_gram14_run40 : Option (Grid 12) := box5498_13_gram14_run40Rows.map Grid.ofRows
private theorem box5498_13_gram14_run40_eq : (box5498_13_gram14_run32.bind (run row5498Orientation.signs 8 0x517353425142546142616451652143214230512064b85087b465)) = box5498_13_gram14_run40 := by decide +kernel

private def box5498_13_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram14_run40.bind (run row5498Orientation.signs 5 0x51735342514254614261))).map Grid.toRows)
private def box5498_13_gram14_run48 : Option (Grid 12) := box5498_13_gram14_run48Rows.map Grid.ofRows
private theorem box5498_13_gram14_run48_eq : (box5498_13_gram14_run40.bind (run row5498Orientation.signs 5 0x51735342514254614261)) = box5498_13_gram14_run48 := by decide +kernel

private theorem box5498_13_gram14_run : box5498_13_gram13_left.bind (run row5498Orientation.signs 53 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b497508775837483518364528632438142518630512053875087758371835183708381738073538281328032) = box5498_13_gram14_run48 :=
  run_from_eq row5498Orientation.signs 8 45 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b497508775837483518364528632438142518630512053875087758371835183708381738073538281328032 box5498_13_gram14_run0_eq (run_from_eq row5498Orientation.signs 8 37 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b4975087758374835183645286324381425186305120538750877583 box5498_13_gram14_run8_eq (run_from_eq row5498Orientation.signs 8 29 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b49750877583748351836452 box5498_13_gram14_run16_eq (run_from_eq row5498Orientation.signs 8 21 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b465428364514251652143215120 box5498_13_gram14_run24_eq (run_from_eq row5498Orientation.signs 8 13 0x517353425142546142616451652143214230512064b85087b46551647583428353425142403164214321 box5498_13_gram14_run32_eq (run_from_eq row5498Orientation.signs 8 5 0x517353425142546142616451652143214230512064b85087b465 box5498_13_gram14_run40_eq (box5498_13_gram14_run48_eq))))))

def box5498_13_gram14 : Tree 12 := .close 53 0x517353425142546142616451652143214230512064b85087b4655164758342835342514240316421432164b8b46542836451425165214321512064b842b8b497508775837483518364528632438142518630512053875087758371835183708381738073538281328032
private theorem box5498_13_gram14_checked : box5498_13_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram14_run (by decide +kernel)

private def box5498_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram13_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_13_gram15_run0 : Option (Grid 12) := box5498_13_gram15_run0Rows.map Grid.ofRows
private theorem box5498_13_gram15_run0_eq : (box5498_13_gram13_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_13_gram15_run0 := by decide +kernel

private theorem box5498_13_gram15_run : box5498_13_gram13_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_13_gram15_run0 :=
  box5498_13_gram15_run0_eq

private def box5498_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram15_run0 0 0 2 8 (-197630129977246) false).map Grid.toRows)
private def box5498_13_gram15_left : Option (Grid 12) := box5498_13_gram15_leftRows.map Grid.ofRows
private theorem box5498_13_gram15_left_eq : splitChild? row5498Orientation.signs box5498_13_gram15_run0 0 0 2 8 (-197630129977246) false = box5498_13_gram15_left := by decide +kernel

private def box5498_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram15_run0 0 0 2 8 (-197630129977246) true).map Grid.toRows)
private def box5498_13_gram15_right : Option (Grid 12) := box5498_13_gram15_rightRows.map Grid.ofRows
private theorem box5498_13_gram15_right_eq : splitChild? row5498Orientation.signs box5498_13_gram15_run0 0 0 2 8 (-197630129977246) true = box5498_13_gram15_right := by decide +kernel

private def box5498_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram15_left.bind (run row5498Orientation.signs 8 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365b583b45375b8b365b582653243815387b28542857583b5826582538281628632))).map Grid.toRows)
private def box5498_13_gram16_run0 : Option (Grid 12) := box5498_13_gram16_run0Rows.map Grid.ofRows
private theorem box5498_13_gram16_run0_eq : (box5498_13_gram15_left.bind (run row5498Orientation.signs 8 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365b583b45375b8b365b582653243815387b28542857583b5826582538281628632)) = box5498_13_gram16_run0 := by decide +kernel

private def box5498_13_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram16_run0.bind (run row5498Orientation.signs 8 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365b583b45375b8b365b582653243815387))).map Grid.toRows)
private def box5498_13_gram16_run8 : Option (Grid 12) := box5498_13_gram16_run8Rows.map Grid.ofRows
private theorem box5498_13_gram16_run8_eq : (box5498_13_gram16_run0.bind (run row5498Orientation.signs 8 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365b583b45375b8b365b582653243815387)) = box5498_13_gram16_run8 := by decide +kernel

private def box5498_13_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram16_run8.bind (run row5498Orientation.signs 8 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365))).map Grid.toRows)
private def box5498_13_gram16_run16 : Option (Grid 12) := box5498_13_gram16_run16Rows.map Grid.ofRows
private theorem box5498_13_gram16_run16_eq : (box5498_13_gram16_run8.bind (run row5498Orientation.signs 8 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365)) = box5498_13_gram16_run16 := by decide +kernel

private def box5498_13_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram16_run16.bind (run row5498Orientation.signs 6 0x21b6b184b254b583b4835483))).map Grid.toRows)
private def box5498_13_gram16_run24 : Option (Grid 12) := box5498_13_gram16_run24Rows.map Grid.ofRows
private theorem box5498_13_gram16_run24_eq : (box5498_13_gram16_run16.bind (run row5498Orientation.signs 6 0x21b6b184b254b583b4835483)) = box5498_13_gram16_run24 := by decide +kernel

private theorem box5498_13_gram16_run : box5498_13_gram15_left.bind (run row5498Orientation.signs 30 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365b583b45375b8b365b582653243815387b28542857583b5826582538281628632) = box5498_13_gram16_run24 :=
  run_from_eq row5498Orientation.signs 8 22 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365b583b45375b8b365b582653243815387b28542857583b5826582538281628632 box5498_13_gram16_run0_eq (run_from_eq row5498Orientation.signs 8 14 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365b583b45375b8b365b582653243815387 box5498_13_gram16_run8_eq (run_from_eq row5498Orientation.signs 8 6 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365 box5498_13_gram16_run16_eq (box5498_13_gram16_run24_eq)))

def box5498_13_gram16 : Tree 12 := .close 30 0x21b6b184b254b583b48354834283b4534253432142b85387b285b365b583b45375b8b365b582653243815387b28542857583b5826582538281628632
private theorem box5498_13_gram16_checked : box5498_13_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram16_run (by decide +kernel)

private def box5498_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram15_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_13_gram17_run0 : Option (Grid 12) := box5498_13_gram17_run0Rows.map Grid.ofRows
private theorem box5498_13_gram17_run0_eq : (box5498_13_gram15_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_13_gram17_run0 := by decide +kernel

private theorem box5498_13_gram17_run : box5498_13_gram15_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_13_gram17_run0 :=
  box5498_13_gram17_run0_eq

def box5498_13_gram17 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_13_gram17_checked : box5498_13_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram17_run (by decide +kernel)

def box5498_13_gram15 : Tree 12 := .split 1 0x5387 2 8 (-197630129977246) box5498_13_gram16 box5498_13_gram17
private theorem box5498_13_gram15_checked : box5498_13_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram15_run box5498_13_gram15_left_eq box5498_13_gram15_right_eq box5498_13_gram16_checked box5498_13_gram17_checked

def box5498_13_gram13 : Tree 12 := .split 8 0xb582b285b5825362b285658280628652 3 8 (49564264991083) box5498_13_gram14 box5498_13_gram15
private theorem box5498_13_gram13_checked : box5498_13_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram13_run box5498_13_gram13_left_eq box5498_13_gram13_right_eq box5498_13_gram14_checked box5498_13_gram15_checked

private def box5498_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram12_right.bind (run row5498Orientation.signs 3 0x536265828062))).map Grid.toRows)
private def box5498_13_gram18_run0 : Option (Grid 12) := box5498_13_gram18_run0Rows.map Grid.ofRows
private theorem box5498_13_gram18_run0_eq : (box5498_13_gram12_right.bind (run row5498Orientation.signs 3 0x536265828062)) = box5498_13_gram18_run0 := by decide +kernel

private theorem box5498_13_gram18_run : box5498_13_gram12_right.bind (run row5498Orientation.signs 3 0x536265828062) = box5498_13_gram18_run0 :=
  box5498_13_gram18_run0_eq

private def box5498_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram18_run0 0 0 3 8 (49564264991083) false).map Grid.toRows)
private def box5498_13_gram18_left : Option (Grid 12) := box5498_13_gram18_leftRows.map Grid.ofRows
private theorem box5498_13_gram18_left_eq : splitChild? row5498Orientation.signs box5498_13_gram18_run0 0 0 3 8 (49564264991083) false = box5498_13_gram18_left := by decide +kernel

private def box5498_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram18_run0 0 0 3 8 (49564264991083) true).map Grid.toRows)
private def box5498_13_gram18_right : Option (Grid 12) := box5498_13_gram18_rightRows.map Grid.ofRows
private theorem box5498_13_gram18_right_eq : splitChild? row5498Orientation.signs box5498_13_gram18_run0 0 0 3 8 (49564264991083) true = box5498_13_gram18_right := by decide +kernel

private def box5498_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram18_left.bind (run row5498Orientation.signs 3 0x832080738032))).map Grid.toRows)
private def box5498_13_gram19_run0 : Option (Grid 12) := box5498_13_gram19_run0Rows.map Grid.ofRows
private theorem box5498_13_gram19_run0_eq : (box5498_13_gram18_left.bind (run row5498Orientation.signs 3 0x832080738032)) = box5498_13_gram19_run0 := by decide +kernel

private theorem box5498_13_gram19_run : box5498_13_gram18_left.bind (run row5498Orientation.signs 3 0x832080738032) = box5498_13_gram19_run0 :=
  box5498_13_gram19_run0_eq

def box5498_13_gram19 : Tree 12 := .close 3 0x832080738032
private theorem box5498_13_gram19_checked : box5498_13_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram19_run (by decide +kernel)

private def box5498_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram18_right.bind (run row5498Orientation.signs 5 0x32858352538775835382))).map Grid.toRows)
private def box5498_13_gram20_run0 : Option (Grid 12) := box5498_13_gram20_run0Rows.map Grid.ofRows
private theorem box5498_13_gram20_run0_eq : (box5498_13_gram18_right.bind (run row5498Orientation.signs 5 0x32858352538775835382)) = box5498_13_gram20_run0 := by decide +kernel

private theorem box5498_13_gram20_run : box5498_13_gram18_right.bind (run row5498Orientation.signs 5 0x32858352538775835382) = box5498_13_gram20_run0 :=
  box5498_13_gram20_run0_eq

def box5498_13_gram20 : Tree 12 := .close 5 0x32858352538775835382
private theorem box5498_13_gram20_checked : box5498_13_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram20_run (by decide +kernel)

def box5498_13_gram18 : Tree 12 := .split 3 0x536265828062 3 8 (49564264991083) box5498_13_gram19 box5498_13_gram20
private theorem box5498_13_gram18_checked : box5498_13_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram18_run box5498_13_gram18_left_eq box5498_13_gram18_right_eq box5498_13_gram19_checked box5498_13_gram20_checked

def box5498_13_gram12 : Tree 12 := .split 8 0x61326032321021303210213032102130 2 8 (-186300274118918) box5498_13_gram13 box5498_13_gram18
private theorem box5498_13_gram12_checked : box5498_13_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram12_run box5498_13_gram12_left_eq box5498_13_gram12_right_eq box5498_13_gram13_checked box5498_13_gram18_checked

def box5498_13_gram4 : Tree 12 := .split 1 0x5387 2 3 (86627610992118) box5498_13_gram5 box5498_13_gram12
private theorem box5498_13_gram4_checked : box5498_13_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram4_run box5498_13_gram4_left_eq box5498_13_gram4_right_eq box5498_13_gram5_checked box5498_13_gram12_checked

private def box5498_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram3_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_13_gram21_run0 : Option (Grid 12) := box5498_13_gram21_run0Rows.map Grid.ofRows
private theorem box5498_13_gram21_run0_eq : (box5498_13_gram3_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_13_gram21_run0 := by decide +kernel

private theorem box5498_13_gram21_run : box5498_13_gram3_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_13_gram21_run0 :=
  box5498_13_gram21_run0_eq

private def box5498_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram21_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5498_13_gram21_left : Option (Grid 12) := box5498_13_gram21_leftRows.map Grid.ofRows
private theorem box5498_13_gram21_left_eq : splitChild? row5498Orientation.signs box5498_13_gram21_run0 0 0 2 3 (86627610992118) false = box5498_13_gram21_left := by decide +kernel

private def box5498_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram21_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5498_13_gram21_right : Option (Grid 12) := box5498_13_gram21_rightRows.map Grid.ofRows
private theorem box5498_13_gram21_right_eq : splitChild? row5498Orientation.signs box5498_13_gram21_run0 0 0 2 3 (86627610992118) true = box5498_13_gram21_right := by decide +kernel

private def box5498_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram21_left.bind (run row5498Orientation.signs 8 0x326161302130603232616130603232612130))).map Grid.toRows)
private def box5498_13_gram22_run0 : Option (Grid 12) := box5498_13_gram22_run0Rows.map Grid.ofRows
private theorem box5498_13_gram22_run0_eq : (box5498_13_gram21_left.bind (run row5498Orientation.signs 8 0x326161302130603232616130603232612130)) = box5498_13_gram22_run0 := by decide +kernel

private def box5498_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram22_run0.bind (run row5498Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5498_13_gram22_run8 : Option (Grid 12) := box5498_13_gram22_run8Rows.map Grid.ofRows
private theorem box5498_13_gram22_run8_eq : (box5498_13_gram22_run0.bind (run row5498Orientation.signs 1 0x3261)) = box5498_13_gram22_run8 := by decide +kernel

private theorem box5498_13_gram22_run : box5498_13_gram21_left.bind (run row5498Orientation.signs 9 0x326161302130603232616130603232612130) = box5498_13_gram22_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x326161302130603232616130603232612130 box5498_13_gram22_run0_eq (box5498_13_gram22_run8_eq)

private def box5498_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram22_run8 0 0 2 8 (-186300274118918) false).map Grid.toRows)
private def box5498_13_gram22_left : Option (Grid 12) := box5498_13_gram22_leftRows.map Grid.ofRows
private theorem box5498_13_gram22_left_eq : splitChild? row5498Orientation.signs box5498_13_gram22_run8 0 0 2 8 (-186300274118918) false = box5498_13_gram22_left := by decide +kernel

private def box5498_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram22_run8 0 0 2 8 (-186300274118918) true).map Grid.toRows)
private def box5498_13_gram22_right : Option (Grid 12) := box5498_13_gram22_rightRows.map Grid.ofRows
private theorem box5498_13_gram22_right_eq : splitChild? row5498Orientation.signs box5498_13_gram22_run8 0 0 2 8 (-186300274118918) true = box5498_13_gram22_right := by decide +kernel

private def box5498_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram22_left.bind (run row5498Orientation.signs 4 0x5362658286528632))).map Grid.toRows)
private def box5498_13_gram23_run0 : Option (Grid 12) := box5498_13_gram23_run0Rows.map Grid.ofRows
private theorem box5498_13_gram23_run0_eq : (box5498_13_gram22_left.bind (run row5498Orientation.signs 4 0x5362658286528632)) = box5498_13_gram23_run0 := by decide +kernel

private theorem box5498_13_gram23_run : box5498_13_gram22_left.bind (run row5498Orientation.signs 4 0x5362658286528632) = box5498_13_gram23_run0 :=
  box5498_13_gram23_run0_eq

private def box5498_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram23_run0 0 0 3 8 (93328210768593) false).map Grid.toRows)
private def box5498_13_gram23_left : Option (Grid 12) := box5498_13_gram23_leftRows.map Grid.ofRows
private theorem box5498_13_gram23_left_eq : splitChild? row5498Orientation.signs box5498_13_gram23_run0 0 0 3 8 (93328210768593) false = box5498_13_gram23_left := by decide +kernel

private def box5498_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram23_run0 0 0 3 8 (93328210768593) true).map Grid.toRows)
private def box5498_13_gram23_right : Option (Grid 12) := box5498_13_gram23_rightRows.map Grid.ofRows
private theorem box5498_13_gram23_right_eq : splitChild? row5498Orientation.signs box5498_13_gram23_run0 0 0 3 8 (93328210768593) true = box5498_13_gram23_right := by decide +kernel

private def box5498_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram23_left.bind (run row5498Orientation.signs 5 0x32855382328553825387))).map Grid.toRows)
private def box5498_13_gram24_run0 : Option (Grid 12) := box5498_13_gram24_run0Rows.map Grid.ofRows
private theorem box5498_13_gram24_run0_eq : (box5498_13_gram23_left.bind (run row5498Orientation.signs 5 0x32855382328553825387)) = box5498_13_gram24_run0 := by decide +kernel

private theorem box5498_13_gram24_run : box5498_13_gram23_left.bind (run row5498Orientation.signs 5 0x32855382328553825387) = box5498_13_gram24_run0 :=
  box5498_13_gram24_run0_eq

private def box5498_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram24_run0 0 0 2 8 (-197630129977246) false).map Grid.toRows)
private def box5498_13_gram24_left : Option (Grid 12) := box5498_13_gram24_leftRows.map Grid.ofRows
private theorem box5498_13_gram24_left_eq : splitChild? row5498Orientation.signs box5498_13_gram24_run0 0 0 2 8 (-197630129977246) false = box5498_13_gram24_left := by decide +kernel

private def box5498_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram24_run0 0 0 2 8 (-197630129977246) true).map Grid.toRows)
private def box5498_13_gram24_right : Option (Grid 12) := box5498_13_gram24_rightRows.map Grid.ofRows
private theorem box5498_13_gram24_right_eq : splitChild? row5498Orientation.signs box5498_13_gram24_run0 0 0 2 8 (-197630129977246) true = box5498_13_gram24_right := by decide +kernel

private def box5498_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram24_left.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_13_gram25_run0 : Option (Grid 12) := box5498_13_gram25_run0Rows.map Grid.ofRows
private theorem box5498_13_gram25_run0_eq : (box5498_13_gram24_left.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_13_gram25_run0 := by decide +kernel

private theorem box5498_13_gram25_run : box5498_13_gram24_left.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_13_gram25_run0 :=
  box5498_13_gram25_run0_eq

def box5498_13_gram25 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_13_gram25_checked : box5498_13_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram25_run (by decide +kernel)

private def box5498_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram24_right.bind (run row5498Orientation.signs 1 0x8532))).map Grid.toRows)
private def box5498_13_gram26_run0 : Option (Grid 12) := box5498_13_gram26_run0Rows.map Grid.ofRows
private theorem box5498_13_gram26_run0_eq : (box5498_13_gram24_right.bind (run row5498Orientation.signs 1 0x8532)) = box5498_13_gram26_run0 := by decide +kernel

private theorem box5498_13_gram26_run : box5498_13_gram24_right.bind (run row5498Orientation.signs 1 0x8532) = box5498_13_gram26_run0 :=
  box5498_13_gram26_run0_eq

def box5498_13_gram26 : Tree 12 := .close 1 0x8532
private theorem box5498_13_gram26_checked : box5498_13_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram26_run (by decide +kernel)

def box5498_13_gram24 : Tree 12 := .split 5 0x32855382328553825387 2 8 (-197630129977246) box5498_13_gram25 box5498_13_gram26
private theorem box5498_13_gram24_checked : box5498_13_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram24_run box5498_13_gram24_left_eq box5498_13_gram24_right_eq box5498_13_gram25_checked box5498_13_gram26_checked

private def box5498_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram23_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632))).map Grid.toRows)
private def box5498_13_gram27_run0 : Option (Grid 12) := box5498_13_gram27_run0Rows.map Grid.ofRows
private theorem box5498_13_gram27_run0_eq : (box5498_13_gram23_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632)) = box5498_13_gram27_run0 := by decide +kernel

private theorem box5498_13_gram27_run : box5498_13_gram23_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632) = box5498_13_gram27_run0 :=
  box5498_13_gram27_run0_eq

private def box5498_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram27_run0 0 0 2 3 (71370373839954) false).map Grid.toRows)
private def box5498_13_gram27_left : Option (Grid 12) := box5498_13_gram27_leftRows.map Grid.ofRows
private theorem box5498_13_gram27_left_eq : splitChild? row5498Orientation.signs box5498_13_gram27_run0 0 0 2 3 (71370373839954) false = box5498_13_gram27_left := by decide +kernel

private def box5498_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram27_run0 0 0 2 3 (71370373839954) true).map Grid.toRows)
private def box5498_13_gram27_right : Option (Grid 12) := box5498_13_gram27_rightRows.map Grid.ofRows
private theorem box5498_13_gram27_right_eq : splitChild? row5498Orientation.signs box5498_13_gram27_run0 0 0 2 3 (71370373839954) true = box5498_13_gram27_right := by decide +kernel

private def box5498_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram27_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_13_gram28_run0 : Option (Grid 12) := box5498_13_gram28_run0Rows.map Grid.ofRows
private theorem box5498_13_gram28_run0_eq : (box5498_13_gram27_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_13_gram28_run0 := by decide +kernel

private theorem box5498_13_gram28_run : box5498_13_gram27_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_13_gram28_run0 :=
  box5498_13_gram28_run0_eq

def box5498_13_gram28 : Tree 12 := .close 2 0x32102163
private theorem box5498_13_gram28_checked : box5498_13_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram28_run (by decide +kernel)

private def box5498_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram27_right.bind (run row5498Orientation.signs 8 0x2163615251325320512053875063536265327560506353625062653260322130))).map Grid.toRows)
private def box5498_13_gram29_run0 : Option (Grid 12) := box5498_13_gram29_run0Rows.map Grid.ofRows
private theorem box5498_13_gram29_run0_eq : (box5498_13_gram27_right.bind (run row5498Orientation.signs 8 0x2163615251325320512053875063536265327560506353625062653260322130)) = box5498_13_gram29_run0 := by decide +kernel

private def box5498_13_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram29_run0.bind (run row5498Orientation.signs 8 0x21636152513253205120538750635362))).map Grid.toRows)
private def box5498_13_gram29_run8 : Option (Grid 12) := box5498_13_gram29_run8Rows.map Grid.ofRows
private theorem box5498_13_gram29_run8_eq : (box5498_13_gram29_run0.bind (run row5498Orientation.signs 8 0x21636152513253205120538750635362)) = box5498_13_gram29_run8 := by decide +kernel

private theorem box5498_13_gram29_run : box5498_13_gram27_right.bind (run row5498Orientation.signs 16 0x2163615251325320512053875063536265327560506353625062653260322130) = box5498_13_gram29_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x2163615251325320512053875063536265327560506353625062653260322130 box5498_13_gram29_run0_eq (box5498_13_gram29_run8_eq)

def box5498_13_gram29 : Tree 12 := .close 16 0x2163615251325320512053875063536265327560506353625062653260322130
private theorem box5498_13_gram29_checked : box5498_13_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram29_run (by decide +kernel)

def box5498_13_gram27 : Tree 12 := .split 7 0x538775b8b5825362b28365828632 2 3 (71370373839954) box5498_13_gram28 box5498_13_gram29
private theorem box5498_13_gram27_checked : box5498_13_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram27_run box5498_13_gram27_left_eq box5498_13_gram27_right_eq box5498_13_gram28_checked box5498_13_gram29_checked

def box5498_13_gram23 : Tree 12 := .split 4 0x5362658286528632 3 8 (93328210768593) box5498_13_gram24 box5498_13_gram27
private theorem box5498_13_gram23_checked : box5498_13_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram23_run box5498_13_gram23_left_eq box5498_13_gram23_right_eq box5498_13_gram24_checked box5498_13_gram27_checked

private def box5498_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram22_right.bind (run row5498Orientation.signs 2 0x53626582))).map Grid.toRows)
private def box5498_13_gram30_run0 : Option (Grid 12) := box5498_13_gram30_run0Rows.map Grid.ofRows
private theorem box5498_13_gram30_run0_eq : (box5498_13_gram22_right.bind (run row5498Orientation.signs 2 0x53626582)) = box5498_13_gram30_run0 := by decide +kernel

private theorem box5498_13_gram30_run : box5498_13_gram22_right.bind (run row5498Orientation.signs 2 0x53626582) = box5498_13_gram30_run0 :=
  box5498_13_gram30_run0_eq

private def box5498_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram30_run0 0 0 3 8 (93328210768593) false).map Grid.toRows)
private def box5498_13_gram30_left : Option (Grid 12) := box5498_13_gram30_leftRows.map Grid.ofRows
private theorem box5498_13_gram30_left_eq : splitChild? row5498Orientation.signs box5498_13_gram30_run0 0 0 3 8 (93328210768593) false = box5498_13_gram30_left := by decide +kernel

private def box5498_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram30_run0 0 0 3 8 (93328210768593) true).map Grid.toRows)
private def box5498_13_gram30_right : Option (Grid 12) := box5498_13_gram30_rightRows.map Grid.ofRows
private theorem box5498_13_gram30_right_eq : splitChild? row5498Orientation.signs box5498_13_gram30_run0 0 0 3 8 (93328210768593) true = box5498_13_gram30_right := by decide +kernel

private def box5498_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram30_left.bind (run row5498Orientation.signs 3 0x853232855382))).map Grid.toRows)
private def box5498_13_gram31_run0 : Option (Grid 12) := box5498_13_gram31_run0Rows.map Grid.ofRows
private theorem box5498_13_gram31_run0_eq : (box5498_13_gram30_left.bind (run row5498Orientation.signs 3 0x853232855382)) = box5498_13_gram31_run0 := by decide +kernel

private theorem box5498_13_gram31_run : box5498_13_gram30_left.bind (run row5498Orientation.signs 3 0x853232855382) = box5498_13_gram31_run0 :=
  box5498_13_gram31_run0_eq

def box5498_13_gram31 : Tree 12 := .close 3 0x853232855382
private theorem box5498_13_gram31_checked : box5498_13_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram31_run (by decide +kernel)

private def box5498_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram30_right.bind (run row5498Orientation.signs 7 0x8532328553825362538765828632))).map Grid.toRows)
private def box5498_13_gram32_run0 : Option (Grid 12) := box5498_13_gram32_run0Rows.map Grid.ofRows
private theorem box5498_13_gram32_run0_eq : (box5498_13_gram30_right.bind (run row5498Orientation.signs 7 0x8532328553825362538765828632)) = box5498_13_gram32_run0 := by decide +kernel

private theorem box5498_13_gram32_run : box5498_13_gram30_right.bind (run row5498Orientation.signs 7 0x8532328553825362538765828632) = box5498_13_gram32_run0 :=
  box5498_13_gram32_run0_eq

def box5498_13_gram32 : Tree 12 := .close 7 0x8532328553825362538765828632
private theorem box5498_13_gram32_checked : box5498_13_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram32_run (by decide +kernel)

def box5498_13_gram30 : Tree 12 := .split 2 0x53626582 3 8 (93328210768593) box5498_13_gram31 box5498_13_gram32
private theorem box5498_13_gram30_checked : box5498_13_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram30_run box5498_13_gram30_left_eq box5498_13_gram30_right_eq box5498_13_gram31_checked box5498_13_gram32_checked

def box5498_13_gram22 : Tree 12 := .split 9 0x326161302130603232616130603232612130 2 8 (-186300274118918) box5498_13_gram23 box5498_13_gram30
private theorem box5498_13_gram22_checked : box5498_13_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram22_run box5498_13_gram22_left_eq box5498_13_gram22_right_eq box5498_13_gram23_checked box5498_13_gram30_checked

private def box5498_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram21_right.bind (run row5498Orientation.signs 8 0x6032213032102130321021303210213032102130))).map Grid.toRows)
private def box5498_13_gram33_run0 : Option (Grid 12) := box5498_13_gram33_run0Rows.map Grid.ofRows
private theorem box5498_13_gram33_run0_eq : (box5498_13_gram21_right.bind (run row5498Orientation.signs 8 0x6032213032102130321021303210213032102130)) = box5498_13_gram33_run0 := by decide +kernel

private def box5498_13_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram33_run0.bind (run row5498Orientation.signs 2 0x60322130))).map Grid.toRows)
private def box5498_13_gram33_run8 : Option (Grid 12) := box5498_13_gram33_run8Rows.map Grid.ofRows
private theorem box5498_13_gram33_run8_eq : (box5498_13_gram33_run0.bind (run row5498Orientation.signs 2 0x60322130)) = box5498_13_gram33_run8 := by decide +kernel

private theorem box5498_13_gram33_run : box5498_13_gram21_right.bind (run row5498Orientation.signs 10 0x6032213032102130321021303210213032102130) = box5498_13_gram33_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x6032213032102130321021303210213032102130 box5498_13_gram33_run0_eq (box5498_13_gram33_run8_eq)

private def box5498_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram33_run8 0 0 2 8 (-186300274118918) false).map Grid.toRows)
private def box5498_13_gram33_left : Option (Grid 12) := box5498_13_gram33_leftRows.map Grid.ofRows
private theorem box5498_13_gram33_left_eq : splitChild? row5498Orientation.signs box5498_13_gram33_run8 0 0 2 8 (-186300274118918) false = box5498_13_gram33_left := by decide +kernel

private def box5498_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram33_run8 0 0 2 8 (-186300274118918) true).map Grid.toRows)
private def box5498_13_gram33_right : Option (Grid 12) := box5498_13_gram33_rightRows.map Grid.ofRows
private theorem box5498_13_gram33_right_eq : splitChild? row5498Orientation.signs box5498_13_gram33_run8 0 0 2 8 (-186300274118918) true = box5498_13_gram33_right := by decide +kernel

private def box5498_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram33_left.bind (run row5498Orientation.signs 8 0x75b8b5825362b2836582816286528632))).map Grid.toRows)
private def box5498_13_gram34_run0 : Option (Grid 12) := box5498_13_gram34_run0Rows.map Grid.ofRows
private theorem box5498_13_gram34_run0_eq : (box5498_13_gram33_left.bind (run row5498Orientation.signs 8 0x75b8b5825362b2836582816286528632)) = box5498_13_gram34_run0 := by decide +kernel

private theorem box5498_13_gram34_run : box5498_13_gram33_left.bind (run row5498Orientation.signs 8 0x75b8b5825362b2836582816286528632) = box5498_13_gram34_run0 :=
  box5498_13_gram34_run0_eq

private def box5498_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram34_run0 0 0 3 8 (93328210768593) false).map Grid.toRows)
private def box5498_13_gram34_left : Option (Grid 12) := box5498_13_gram34_leftRows.map Grid.ofRows
private theorem box5498_13_gram34_left_eq : splitChild? row5498Orientation.signs box5498_13_gram34_run0 0 0 3 8 (93328210768593) false = box5498_13_gram34_left := by decide +kernel

private def box5498_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram34_run0 0 0 3 8 (93328210768593) true).map Grid.toRows)
private def box5498_13_gram34_right : Option (Grid 12) := box5498_13_gram34_rightRows.map Grid.ofRows
private theorem box5498_13_gram34_right_eq : splitChild? row5498Orientation.signs box5498_13_gram34_run0 0 0 3 8 (93328210768593) true = box5498_13_gram34_right := by decide +kernel

private def box5498_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram34_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_13_gram35_run0 : Option (Grid 12) := box5498_13_gram35_run0Rows.map Grid.ofRows
private theorem box5498_13_gram35_run0_eq : (box5498_13_gram34_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_13_gram35_run0 := by decide +kernel

private theorem box5498_13_gram35_run : box5498_13_gram34_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_13_gram35_run0 :=
  box5498_13_gram35_run0_eq

private def box5498_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram35_run0 0 0 2 8 (-197630129977246) false).map Grid.toRows)
private def box5498_13_gram35_left : Option (Grid 12) := box5498_13_gram35_leftRows.map Grid.ofRows
private theorem box5498_13_gram35_left_eq : splitChild? row5498Orientation.signs box5498_13_gram35_run0 0 0 2 8 (-197630129977246) false = box5498_13_gram35_left := by decide +kernel

private def box5498_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram35_run0 0 0 2 8 (-197630129977246) true).map Grid.toRows)
private def box5498_13_gram35_right : Option (Grid 12) := box5498_13_gram35_rightRows.map Grid.ofRows
private theorem box5498_13_gram35_right_eq : splitChild? row5498Orientation.signs box5498_13_gram35_run0 0 0 2 8 (-197630129977246) true = box5498_13_gram35_right := by decide +kernel

private def box5498_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram35_left.bind (run row5498Orientation.signs 8 0x642164b842b8b453645342536431432142b853874283b453b582438175b8b365b283b5826582816286528632))).map Grid.toRows)
private def box5498_13_gram36_run0 : Option (Grid 12) := box5498_13_gram36_run0Rows.map Grid.ofRows
private theorem box5498_13_gram36_run0_eq : (box5498_13_gram35_left.bind (run row5498Orientation.signs 8 0x642164b842b8b453645342536431432142b853874283b453b582438175b8b365b283b5826582816286528632)) = box5498_13_gram36_run0 := by decide +kernel

private def box5498_13_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram36_run0.bind (run row5498Orientation.signs 8 0x642164b842b8b453645342536431432142b853874283b453b5824381))).map Grid.toRows)
private def box5498_13_gram36_run8 : Option (Grid 12) := box5498_13_gram36_run8Rows.map Grid.ofRows
private theorem box5498_13_gram36_run8_eq : (box5498_13_gram36_run0.bind (run row5498Orientation.signs 8 0x642164b842b8b453645342536431432142b853874283b453b5824381)) = box5498_13_gram36_run8 := by decide +kernel

private def box5498_13_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram36_run8.bind (run row5498Orientation.signs 6 0x642164b842b8b45364534253))).map Grid.toRows)
private def box5498_13_gram36_run16 : Option (Grid 12) := box5498_13_gram36_run16Rows.map Grid.ofRows
private theorem box5498_13_gram36_run16_eq : (box5498_13_gram36_run8.bind (run row5498Orientation.signs 6 0x642164b842b8b45364534253)) = box5498_13_gram36_run16 := by decide +kernel

private theorem box5498_13_gram36_run : box5498_13_gram35_left.bind (run row5498Orientation.signs 22 0x642164b842b8b453645342536431432142b853874283b453b582438175b8b365b283b5826582816286528632) = box5498_13_gram36_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x642164b842b8b453645342536431432142b853874283b453b582438175b8b365b283b5826582816286528632 box5498_13_gram36_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x642164b842b8b453645342536431432142b853874283b453b5824381 box5498_13_gram36_run8_eq (box5498_13_gram36_run16_eq))

def box5498_13_gram36 : Tree 12 := .close 22 0x642164b842b8b453645342536431432142b853874283b453b582438175b8b365b283b5826582816286528632
private theorem box5498_13_gram36_checked : box5498_13_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram36_run (by decide +kernel)

private def box5498_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram35_right.bind (run row5498Orientation.signs 8 0x2164615451836453425381434352514265325432425164314321512064b842b8538742835063b4536532438175b8b3655183b5826582538286328132))).map Grid.toRows)
private def box5498_13_gram37_run0 : Option (Grid 12) := box5498_13_gram37_run0Rows.map Grid.ofRows
private theorem box5498_13_gram37_run0_eq : (box5498_13_gram35_right.bind (run row5498Orientation.signs 8 0x2164615451836453425381434352514265325432425164314321512064b842b8538742835063b4536532438175b8b3655183b5826582538286328132)) = box5498_13_gram37_run0 := by decide +kernel

private def box5498_13_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram37_run0.bind (run row5498Orientation.signs 8 0x2164615451836453425381434352514265325432425164314321512064b842b8538742835063b45365324381))).map Grid.toRows)
private def box5498_13_gram37_run8 : Option (Grid 12) := box5498_13_gram37_run8Rows.map Grid.ofRows
private theorem box5498_13_gram37_run8_eq : (box5498_13_gram37_run0.bind (run row5498Orientation.signs 8 0x2164615451836453425381434352514265325432425164314321512064b842b8538742835063b45365324381)) = box5498_13_gram37_run8 := by decide +kernel

private def box5498_13_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram37_run8.bind (run row5498Orientation.signs 8 0x21646154518364534253814343525142653254324251643143215120))).map Grid.toRows)
private def box5498_13_gram37_run16 : Option (Grid 12) := box5498_13_gram37_run16Rows.map Grid.ofRows
private theorem box5498_13_gram37_run16_eq : (box5498_13_gram37_run8.bind (run row5498Orientation.signs 8 0x21646154518364534253814343525142653254324251643143215120)) = box5498_13_gram37_run16 := by decide +kernel

private def box5498_13_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram37_run16.bind (run row5498Orientation.signs 6 0x216461545183645342538143))).map Grid.toRows)
private def box5498_13_gram37_run24 : Option (Grid 12) := box5498_13_gram37_run24Rows.map Grid.ofRows
private theorem box5498_13_gram37_run24_eq : (box5498_13_gram37_run16.bind (run row5498Orientation.signs 6 0x216461545183645342538143)) = box5498_13_gram37_run24 := by decide +kernel

private theorem box5498_13_gram37_run : box5498_13_gram35_right.bind (run row5498Orientation.signs 30 0x2164615451836453425381434352514265325432425164314321512064b842b8538742835063b4536532438175b8b3655183b5826582538286328132) = box5498_13_gram37_run24 :=
  run_from_eq row5498Orientation.signs 8 22 0x2164615451836453425381434352514265325432425164314321512064b842b8538742835063b4536532438175b8b3655183b5826582538286328132 box5498_13_gram37_run0_eq (run_from_eq row5498Orientation.signs 8 14 0x2164615451836453425381434352514265325432425164314321512064b842b8538742835063b45365324381 box5498_13_gram37_run8_eq (run_from_eq row5498Orientation.signs 8 6 0x21646154518364534253814343525142653254324251643143215120 box5498_13_gram37_run16_eq (box5498_13_gram37_run24_eq)))

def box5498_13_gram37 : Tree 12 := .close 30 0x2164615451836453425381434352514265325432425164314321512064b842b8538742835063b4536532438175b8b3655183b5826582538286328132
private theorem box5498_13_gram37_checked : box5498_13_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram37_run (by decide +kernel)

def box5498_13_gram35 : Tree 12 := .split 1 0x5387 2 8 (-197630129977246) box5498_13_gram36 box5498_13_gram37
private theorem box5498_13_gram35_checked : box5498_13_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram35_run box5498_13_gram35_left_eq box5498_13_gram35_right_eq box5498_13_gram36_checked box5498_13_gram37_checked

private def box5498_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram34_right.bind (run row5498Orientation.signs 8 0xb184b46264514251645281525142513242515320512050636532538775b0b5825362b162b062506264b842b8b28365828632))).map Grid.toRows)
private def box5498_13_gram38_run0 : Option (Grid 12) := box5498_13_gram38_run0Rows.map Grid.ofRows
private theorem box5498_13_gram38_run0_eq : (box5498_13_gram34_right.bind (run row5498Orientation.signs 8 0xb184b46264514251645281525142513242515320512050636532538775b0b5825362b162b062506264b842b8b28365828632)) = box5498_13_gram38_run0 := by decide +kernel

private def box5498_13_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram38_run0.bind (run row5498Orientation.signs 8 0xb184b46264514251645281525142513242515320512050636532538775b0b5825362))).map Grid.toRows)
private def box5498_13_gram38_run8 : Option (Grid 12) := box5498_13_gram38_run8Rows.map Grid.ofRows
private theorem box5498_13_gram38_run8_eq : (box5498_13_gram38_run0.bind (run row5498Orientation.signs 8 0xb184b46264514251645281525142513242515320512050636532538775b0b5825362)) = box5498_13_gram38_run8 := by decide +kernel

private def box5498_13_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram38_run8.bind (run row5498Orientation.signs 8 0xb184b4626451425164528152514251324251))).map Grid.toRows)
private def box5498_13_gram38_run16 : Option (Grid 12) := box5498_13_gram38_run16Rows.map Grid.ofRows
private theorem box5498_13_gram38_run16_eq : (box5498_13_gram38_run8.bind (run row5498Orientation.signs 8 0xb184b4626451425164528152514251324251)) = box5498_13_gram38_run16 := by decide +kernel

private def box5498_13_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram38_run16.bind (run row5498Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5498_13_gram38_run24 : Option (Grid 12) := box5498_13_gram38_run24Rows.map Grid.ofRows
private theorem box5498_13_gram38_run24_eq : (box5498_13_gram38_run16.bind (run row5498Orientation.signs 1 0xb184)) = box5498_13_gram38_run24 := by decide +kernel

private theorem box5498_13_gram38_run : box5498_13_gram34_right.bind (run row5498Orientation.signs 25 0xb184b46264514251645281525142513242515320512050636532538775b0b5825362b162b062506264b842b8b28365828632) = box5498_13_gram38_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0xb184b46264514251645281525142513242515320512050636532538775b0b5825362b162b062506264b842b8b28365828632 box5498_13_gram38_run0_eq (run_from_eq row5498Orientation.signs 8 9 0xb184b46264514251645281525142513242515320512050636532538775b0b5825362 box5498_13_gram38_run8_eq (run_from_eq row5498Orientation.signs 8 1 0xb184b4626451425164528152514251324251 box5498_13_gram38_run16_eq (box5498_13_gram38_run24_eq)))

def box5498_13_gram38 : Tree 12 := .close 25 0xb184b46264514251645281525142513242515320512050636532538775b0b5825362b162b062506264b842b8b28365828632
private theorem box5498_13_gram38_checked : box5498_13_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram38_run (by decide +kernel)

def box5498_13_gram34 : Tree 12 := .split 8 0x75b8b5825362b2836582816286528632 3 8 (93328210768593) box5498_13_gram35 box5498_13_gram38
private theorem box5498_13_gram34_checked : box5498_13_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram34_run box5498_13_gram34_left_eq box5498_13_gram34_right_eq box5498_13_gram35_checked box5498_13_gram38_checked

private def box5498_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram33_right.bind (run row5498Orientation.signs 4 0x5362658281628632))).map Grid.toRows)
private def box5498_13_gram39_run0 : Option (Grid 12) := box5498_13_gram39_run0Rows.map Grid.ofRows
private theorem box5498_13_gram39_run0_eq : (box5498_13_gram33_right.bind (run row5498Orientation.signs 4 0x5362658281628632)) = box5498_13_gram39_run0 := by decide +kernel

private theorem box5498_13_gram39_run : box5498_13_gram33_right.bind (run row5498Orientation.signs 4 0x5362658281628632) = box5498_13_gram39_run0 :=
  box5498_13_gram39_run0_eq

private def box5498_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram39_run0 0 0 3 8 (93328210768593) false).map Grid.toRows)
private def box5498_13_gram39_left : Option (Grid 12) := box5498_13_gram39_leftRows.map Grid.ofRows
private theorem box5498_13_gram39_left_eq : splitChild? row5498Orientation.signs box5498_13_gram39_run0 0 0 3 8 (93328210768593) false = box5498_13_gram39_left := by decide +kernel

private def box5498_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram39_run0 0 0 3 8 (93328210768593) true).map Grid.toRows)
private def box5498_13_gram39_right : Option (Grid 12) := box5498_13_gram39_rightRows.map Grid.ofRows
private theorem box5498_13_gram39_right_eq : splitChild? row5498Orientation.signs box5498_13_gram39_run0 0 0 3 8 (93328210768593) true = box5498_13_gram39_right := by decide +kernel

private def box5498_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram39_left.bind (run row5498Orientation.signs 7 0x8532538775437483438153828132))).map Grid.toRows)
private def box5498_13_gram40_run0 : Option (Grid 12) := box5498_13_gram40_run0Rows.map Grid.ofRows
private theorem box5498_13_gram40_run0_eq : (box5498_13_gram39_left.bind (run row5498Orientation.signs 7 0x8532538775437483438153828132)) = box5498_13_gram40_run0 := by decide +kernel

private theorem box5498_13_gram40_run : box5498_13_gram39_left.bind (run row5498Orientation.signs 7 0x8532538775437483438153828132) = box5498_13_gram40_run0 :=
  box5498_13_gram40_run0_eq

def box5498_13_gram40 : Tree 12 := .close 7 0x8532538775437483438153828132
private theorem box5498_13_gram40_checked : box5498_13_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram40_run (by decide +kernel)

private def box5498_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram39_right.bind (run row5498Orientation.signs 3 0x536265828632))).map Grid.toRows)
private def box5498_13_gram41_run0 : Option (Grid 12) := box5498_13_gram41_run0Rows.map Grid.ofRows
private theorem box5498_13_gram41_run0_eq : (box5498_13_gram39_right.bind (run row5498Orientation.signs 3 0x536265828632)) = box5498_13_gram41_run0 := by decide +kernel

private theorem box5498_13_gram41_run : box5498_13_gram39_right.bind (run row5498Orientation.signs 3 0x536265828632) = box5498_13_gram41_run0 :=
  box5498_13_gram41_run0_eq

private def box5498_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram41_run0 0 0 2 8 (-174970418260590) false).map Grid.toRows)
private def box5498_13_gram41_left : Option (Grid 12) := box5498_13_gram41_leftRows.map Grid.ofRows
private theorem box5498_13_gram41_left_eq : splitChild? row5498Orientation.signs box5498_13_gram41_run0 0 0 2 8 (-174970418260590) false = box5498_13_gram41_left := by decide +kernel

private def box5498_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram41_run0 0 0 2 8 (-174970418260590) true).map Grid.toRows)
private def box5498_13_gram41_right : Option (Grid 12) := box5498_13_gram41_rightRows.map Grid.ofRows
private theorem box5498_13_gram41_right_eq : splitChild? row5498Orientation.signs box5498_13_gram41_run0 0 0 2 8 (-174970418260590) true = box5498_13_gram41_right := by decide +kernel

private def box5498_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram41_left.bind (run row5498Orientation.signs 8 0x5432432142b853874283b453432175b85387b582438142b84285b28381628652))).map Grid.toRows)
private def box5498_13_gram42_run0 : Option (Grid 12) := box5498_13_gram42_run0Rows.map Grid.ofRows
private theorem box5498_13_gram42_run0_eq : (box5498_13_gram41_left.bind (run row5498Orientation.signs 8 0x5432432142b853874283b453432175b85387b582438142b84285b28381628652)) = box5498_13_gram42_run0 := by decide +kernel

private def box5498_13_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram42_run0.bind (run row5498Orientation.signs 8 0x5432432142b853874283b453432175b8))).map Grid.toRows)
private def box5498_13_gram42_run8 : Option (Grid 12) := box5498_13_gram42_run8Rows.map Grid.ofRows
private theorem box5498_13_gram42_run8_eq : (box5498_13_gram42_run0.bind (run row5498Orientation.signs 8 0x5432432142b853874283b453432175b8)) = box5498_13_gram42_run8 := by decide +kernel

private theorem box5498_13_gram42_run : box5498_13_gram41_left.bind (run row5498Orientation.signs 16 0x5432432142b853874283b453432175b85387b582438142b84285b28381628652) = box5498_13_gram42_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x5432432142b853874283b453432175b85387b582438142b84285b28381628652 box5498_13_gram42_run0_eq (box5498_13_gram42_run8_eq)

def box5498_13_gram42 : Tree 12 := .close 16 0x5432432142b853874283b453432175b85387b582438142b84285b28381628652
private theorem box5498_13_gram42_checked : box5498_13_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram42_run (by decide +kernel)

private def box5498_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram41_right.bind (run row5498Orientation.signs 6 0x538775437483438153828132))).map Grid.toRows)
private def box5498_13_gram43_run0 : Option (Grid 12) := box5498_13_gram43_run0Rows.map Grid.ofRows
private theorem box5498_13_gram43_run0_eq : (box5498_13_gram41_right.bind (run row5498Orientation.signs 6 0x538775437483438153828132)) = box5498_13_gram43_run0 := by decide +kernel

private theorem box5498_13_gram43_run : box5498_13_gram41_right.bind (run row5498Orientation.signs 6 0x538775437483438153828132) = box5498_13_gram43_run0 :=
  box5498_13_gram43_run0_eq

def box5498_13_gram43 : Tree 12 := .close 6 0x538775437483438153828132
private theorem box5498_13_gram43_checked : box5498_13_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram43_run (by decide +kernel)

def box5498_13_gram41 : Tree 12 := .split 3 0x536265828632 2 8 (-174970418260590) box5498_13_gram42 box5498_13_gram43
private theorem box5498_13_gram41_checked : box5498_13_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram41_run box5498_13_gram41_left_eq box5498_13_gram41_right_eq box5498_13_gram42_checked box5498_13_gram43_checked

def box5498_13_gram39 : Tree 12 := .split 4 0x5362658281628632 3 8 (93328210768593) box5498_13_gram40 box5498_13_gram41
private theorem box5498_13_gram39_checked : box5498_13_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram39_run box5498_13_gram39_left_eq box5498_13_gram39_right_eq box5498_13_gram40_checked box5498_13_gram41_checked

def box5498_13_gram33 : Tree 12 := .split 10 0x6032213032102130321021303210213032102130 2 8 (-186300274118918) box5498_13_gram34 box5498_13_gram39
private theorem box5498_13_gram33_checked : box5498_13_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram33_run box5498_13_gram33_left_eq box5498_13_gram33_right_eq box5498_13_gram34_checked box5498_13_gram39_checked

def box5498_13_gram21 : Tree 12 := .split 1 0x5387 2 3 (86627610992118) box5498_13_gram22 box5498_13_gram33
private theorem box5498_13_gram21_checked : box5498_13_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram21_run box5498_13_gram21_left_eq box5498_13_gram21_right_eq box5498_13_gram22_checked box5498_13_gram33_checked

def box5498_13_gram3 : Tree 12 := .split 1 0x8652 3 8 (71446237879838) box5498_13_gram4 box5498_13_gram21
private theorem box5498_13_gram3_checked : box5498_13_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram3_run box5498_13_gram3_left_eq box5498_13_gram3_right_eq box5498_13_gram4_checked box5498_13_gram21_checked

private theorem box5498_13_gram44_run : box5498_13_gram2_right.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram2_right :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram2_right

private def box5498_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram2_right 0 0 3 8 (71446237879838) false).map Grid.toRows)
private def box5498_13_gram44_left : Option (Grid 12) := box5498_13_gram44_leftRows.map Grid.ofRows
private theorem box5498_13_gram44_left_eq : splitChild? row5498Orientation.signs box5498_13_gram2_right 0 0 3 8 (71446237879838) false = box5498_13_gram44_left := by decide +kernel

private def box5498_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram2_right 0 0 3 8 (71446237879838) true).map Grid.toRows)
private def box5498_13_gram44_right : Option (Grid 12) := box5498_13_gram44_rightRows.map Grid.ofRows
private theorem box5498_13_gram44_right_eq : splitChild? row5498Orientation.signs box5498_13_gram2_right 0 0 3 8 (71446237879838) true = box5498_13_gram44_right := by decide +kernel

private def box5498_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram44_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_13_gram45_run0 : Option (Grid 12) := box5498_13_gram45_run0Rows.map Grid.ofRows
private theorem box5498_13_gram45_run0_eq : (box5498_13_gram44_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_13_gram45_run0 := by decide +kernel

private theorem box5498_13_gram45_run : box5498_13_gram44_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_13_gram45_run0 :=
  box5498_13_gram45_run0_eq

private def box5498_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram45_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5498_13_gram45_left : Option (Grid 12) := box5498_13_gram45_leftRows.map Grid.ofRows
private theorem box5498_13_gram45_left_eq : splitChild? row5498Orientation.signs box5498_13_gram45_run0 0 0 2 3 (86627610992118) false = box5498_13_gram45_left := by decide +kernel

private def box5498_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram45_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5498_13_gram45_right : Option (Grid 12) := box5498_13_gram45_rightRows.map Grid.ofRows
private theorem box5498_13_gram45_right_eq : splitChild? row5498Orientation.signs box5498_13_gram45_run0 0 0 2 3 (86627610992118) true = box5498_13_gram45_right := by decide +kernel

private def box5498_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram45_left.bind (run row5498Orientation.signs 8 0x506265828672723121307183813232612130326161302130728575a47483603243813261613021308132603232612130))).map Grid.toRows)
private def box5498_13_gram46_run0 : Option (Grid 12) := box5498_13_gram46_run0Rows.map Grid.ofRows
private theorem box5498_13_gram46_run0_eq : (box5498_13_gram45_left.bind (run row5498Orientation.signs 8 0x506265828672723121307183813232612130326161302130728575a47483603243813261613021308132603232612130)) = box5498_13_gram46_run0 := by decide +kernel

private def box5498_13_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram46_run0.bind (run row5498Orientation.signs 8 0x506265828672723121307183813232612130326161302130728575a474836032))).map Grid.toRows)
private def box5498_13_gram46_run8 : Option (Grid 12) := box5498_13_gram46_run8Rows.map Grid.ofRows
private theorem box5498_13_gram46_run8_eq : (box5498_13_gram46_run0.bind (run row5498Orientation.signs 8 0x506265828672723121307183813232612130326161302130728575a474836032)) = box5498_13_gram46_run8 := by decide +kernel

private def box5498_13_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram46_run8.bind (run row5498Orientation.signs 8 0x50626582867272312130718381323261))).map Grid.toRows)
private def box5498_13_gram46_run16 : Option (Grid 12) := box5498_13_gram46_run16Rows.map Grid.ofRows
private theorem box5498_13_gram46_run16_eq : (box5498_13_gram46_run8.bind (run row5498Orientation.signs 8 0x50626582867272312130718381323261)) = box5498_13_gram46_run16 := by decide +kernel

private theorem box5498_13_gram46_run : box5498_13_gram45_left.bind (run row5498Orientation.signs 24 0x506265828672723121307183813232612130326161302130728575a47483603243813261613021308132603232612130) = box5498_13_gram46_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x506265828672723121307183813232612130326161302130728575a47483603243813261613021308132603232612130 box5498_13_gram46_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x506265828672723121307183813232612130326161302130728575a474836032 box5498_13_gram46_run8_eq (box5498_13_gram46_run16_eq))

private def box5498_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram46_run16 0 0 2 8 (-140980850685607) false).map Grid.toRows)
private def box5498_13_gram46_left : Option (Grid 12) := box5498_13_gram46_leftRows.map Grid.ofRows
private theorem box5498_13_gram46_left_eq : splitChild? row5498Orientation.signs box5498_13_gram46_run16 0 0 2 8 (-140980850685607) false = box5498_13_gram46_left := by decide +kernel

private def box5498_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram46_run16 0 0 2 8 (-140980850685607) true).map Grid.toRows)
private def box5498_13_gram46_right : Option (Grid 12) := box5498_13_gram46_rightRows.map Grid.ofRows
private theorem box5498_13_gram46_right_eq : splitChild? row5498Orientation.signs box5498_13_gram46_run16 0 0 2 8 (-140980850685607) true = box5498_13_gram46_right := by decide +kernel

private def box5498_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram46_left.bind (run row5498Orientation.signs 5 0x71327285758353825320))).map Grid.toRows)
private def box5498_13_gram47_run0 : Option (Grid 12) := box5498_13_gram47_run0Rows.map Grid.ofRows
private theorem box5498_13_gram47_run0_eq : (box5498_13_gram46_left.bind (run row5498Orientation.signs 5 0x71327285758353825320)) = box5498_13_gram47_run0 := by decide +kernel

private theorem box5498_13_gram47_run : box5498_13_gram46_left.bind (run row5498Orientation.signs 5 0x71327285758353825320) = box5498_13_gram47_run0 :=
  box5498_13_gram47_run0_eq

def box5498_13_gram47 : Tree 12 := .close 5 0x71327285758353825320
private theorem box5498_13_gram47_checked : box5498_13_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram47_run (by decide +kernel)

private def box5498_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram46_right.bind (run row5498Orientation.signs 7 0x7280728575835382806286325320))).map Grid.toRows)
private def box5498_13_gram48_run0 : Option (Grid 12) := box5498_13_gram48_run0Rows.map Grid.ofRows
private theorem box5498_13_gram48_run0_eq : (box5498_13_gram46_right.bind (run row5498Orientation.signs 7 0x7280728575835382806286325320)) = box5498_13_gram48_run0 := by decide +kernel

private theorem box5498_13_gram48_run : box5498_13_gram46_right.bind (run row5498Orientation.signs 7 0x7280728575835382806286325320) = box5498_13_gram48_run0 :=
  box5498_13_gram48_run0_eq

def box5498_13_gram48 : Tree 12 := .close 7 0x7280728575835382806286325320
private theorem box5498_13_gram48_checked : box5498_13_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram48_run (by decide +kernel)

def box5498_13_gram46 : Tree 12 := .split 24 0x506265828672723121307183813232612130326161302130728575a47483603243813261613021308132603232612130 2 8 (-140980850685607) box5498_13_gram47 box5498_13_gram48
private theorem box5498_13_gram46_checked : box5498_13_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram46_run box5498_13_gram46_left_eq box5498_13_gram46_right_eq box5498_13_gram47_checked box5498_13_gram48_checked

private def box5498_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram45_right.bind (run row5498Orientation.signs 8 0x42103210403121303210b49721303210748381324381213032102130321081322130))).map Grid.toRows)
private def box5498_13_gram49_run0 : Option (Grid 12) := box5498_13_gram49_run0Rows.map Grid.ofRows
private theorem box5498_13_gram49_run0_eq : (box5498_13_gram45_right.bind (run row5498Orientation.signs 8 0x42103210403121303210b49721303210748381324381213032102130321081322130)) = box5498_13_gram49_run0 := by decide +kernel

private def box5498_13_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram49_run0.bind (run row5498Orientation.signs 8 0x42103210403121303210b497213032107483))).map Grid.toRows)
private def box5498_13_gram49_run8 : Option (Grid 12) := box5498_13_gram49_run8Rows.map Grid.ofRows
private theorem box5498_13_gram49_run8_eq : (box5498_13_gram49_run0.bind (run row5498Orientation.signs 8 0x42103210403121303210b497213032107483)) = box5498_13_gram49_run8 := by decide +kernel

private def box5498_13_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram49_run8.bind (run row5498Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5498_13_gram49_run16 : Option (Grid 12) := box5498_13_gram49_run16Rows.map Grid.ofRows
private theorem box5498_13_gram49_run16_eq : (box5498_13_gram49_run8.bind (run row5498Orientation.signs 1 0x4210)) = box5498_13_gram49_run16 := by decide +kernel

private theorem box5498_13_gram49_run : box5498_13_gram45_right.bind (run row5498Orientation.signs 17 0x42103210403121303210b49721303210748381324381213032102130321081322130) = box5498_13_gram49_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x42103210403121303210b49721303210748381324381213032102130321081322130 box5498_13_gram49_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x42103210403121303210b497213032107483 box5498_13_gram49_run8_eq (box5498_13_gram49_run16_eq))

private def box5498_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram49_run16 0 0 2 8 (-140980850685607) false).map Grid.toRows)
private def box5498_13_gram49_left : Option (Grid 12) := box5498_13_gram49_leftRows.map Grid.ofRows
private theorem box5498_13_gram49_left_eq : splitChild? row5498Orientation.signs box5498_13_gram49_run16 0 0 2 8 (-140980850685607) false = box5498_13_gram49_left := by decide +kernel

private def box5498_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram49_run16 0 0 2 8 (-140980850685607) true).map Grid.toRows)
private def box5498_13_gram49_right : Option (Grid 12) := box5498_13_gram49_rightRows.map Grid.ofRows
private theorem box5498_13_gram49_right_eq : splitChild? row5498Orientation.signs box5498_13_gram49_run16 0 0 2 8 (-140980850685607) true = box5498_13_gram49_right := by decide +kernel

private def box5498_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram49_left.bind (run row5498Orientation.signs 8 0x7285758275424230431072857583428340835382536272314031432142b871836582813280328021))).map Grid.toRows)
private def box5498_13_gram50_run0 : Option (Grid 12) := box5498_13_gram50_run0Rows.map Grid.ofRows
private theorem box5498_13_gram50_run0_eq : (box5498_13_gram49_left.bind (run row5498Orientation.signs 8 0x7285758275424230431072857583428340835382536272314031432142b871836582813280328021)) = box5498_13_gram50_run0 := by decide +kernel

private def box5498_13_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram50_run0.bind (run row5498Orientation.signs 8 0x728575827542423043107285758342834083538253627231))).map Grid.toRows)
private def box5498_13_gram50_run8 : Option (Grid 12) := box5498_13_gram50_run8Rows.map Grid.ofRows
private theorem box5498_13_gram50_run8_eq : (box5498_13_gram50_run0.bind (run row5498Orientation.signs 8 0x728575827542423043107285758342834083538253627231)) = box5498_13_gram50_run8 := by decide +kernel

private def box5498_13_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram50_run8.bind (run row5498Orientation.signs 4 0x7285758275424230))).map Grid.toRows)
private def box5498_13_gram50_run16 : Option (Grid 12) := box5498_13_gram50_run16Rows.map Grid.ofRows
private theorem box5498_13_gram50_run16_eq : (box5498_13_gram50_run8.bind (run row5498Orientation.signs 4 0x7285758275424230)) = box5498_13_gram50_run16 := by decide +kernel

private theorem box5498_13_gram50_run : box5498_13_gram49_left.bind (run row5498Orientation.signs 20 0x7285758275424230431072857583428340835382536272314031432142b871836582813280328021) = box5498_13_gram50_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x7285758275424230431072857583428340835382536272314031432142b871836582813280328021 box5498_13_gram50_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x728575827542423043107285758342834083538253627231 box5498_13_gram50_run8_eq (box5498_13_gram50_run16_eq))

def box5498_13_gram50 : Tree 12 := .close 20 0x7285758275424230431072857583428340835382536272314031432142b871836582813280328021
private theorem box5498_13_gram50_checked : box5498_13_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram50_run (by decide +kernel)

private def box5498_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram49_right.bind (run row5498Orientation.signs 4 0x8730832080328021))).map Grid.toRows)
private def box5498_13_gram51_run0 : Option (Grid 12) := box5498_13_gram51_run0Rows.map Grid.ofRows
private theorem box5498_13_gram51_run0_eq : (box5498_13_gram49_right.bind (run row5498Orientation.signs 4 0x8730832080328021)) = box5498_13_gram51_run0 := by decide +kernel

private theorem box5498_13_gram51_run : box5498_13_gram49_right.bind (run row5498Orientation.signs 4 0x8730832080328021) = box5498_13_gram51_run0 :=
  box5498_13_gram51_run0_eq

def box5498_13_gram51 : Tree 12 := .close 4 0x8730832080328021
private theorem box5498_13_gram51_checked : box5498_13_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram51_run (by decide +kernel)

def box5498_13_gram49 : Tree 12 := .split 17 0x42103210403121303210b49721303210748381324381213032102130321081322130 2 8 (-140980850685607) box5498_13_gram50 box5498_13_gram51
private theorem box5498_13_gram49_checked : box5498_13_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram49_run box5498_13_gram49_left_eq box5498_13_gram49_right_eq box5498_13_gram50_checked box5498_13_gram51_checked

def box5498_13_gram45 : Tree 12 := .split 2 0x53878073 2 3 (86627610992118) box5498_13_gram46 box5498_13_gram49
private theorem box5498_13_gram45_checked : box5498_13_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram45_run box5498_13_gram45_left_eq box5498_13_gram45_right_eq box5498_13_gram46_checked box5498_13_gram49_checked

private def box5498_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram44_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_13_gram52_run0 : Option (Grid 12) := box5498_13_gram52_run0Rows.map Grid.ofRows
private theorem box5498_13_gram52_run0_eq : (box5498_13_gram44_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_13_gram52_run0 := by decide +kernel

private theorem box5498_13_gram52_run : box5498_13_gram44_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_13_gram52_run0 :=
  box5498_13_gram52_run0_eq

private def box5498_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram52_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5498_13_gram52_left : Option (Grid 12) := box5498_13_gram52_leftRows.map Grid.ofRows
private theorem box5498_13_gram52_left_eq : splitChild? row5498Orientation.signs box5498_13_gram52_run0 0 0 2 3 (86627610992118) false = box5498_13_gram52_left := by decide +kernel

private def box5498_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram52_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5498_13_gram52_right : Option (Grid 12) := box5498_13_gram52_rightRows.map Grid.ofRows
private theorem box5498_13_gram52_right_eq : splitChild? row5498Orientation.signs box5498_13_gram52_run0 0 0 2 3 (86627610992118) true = box5498_13_gram52_right := by decide +kernel

private theorem box5498_13_gram53_run : box5498_13_gram52_left.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram52_left :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram52_left

private def box5498_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram52_left 0 0 2 8 (-140980850685607) false).map Grid.toRows)
private def box5498_13_gram53_left : Option (Grid 12) := box5498_13_gram53_leftRows.map Grid.ofRows
private theorem box5498_13_gram53_left_eq : splitChild? row5498Orientation.signs box5498_13_gram52_left 0 0 2 8 (-140980850685607) false = box5498_13_gram53_left := by decide +kernel

private def box5498_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram52_left 0 0 2 8 (-140980850685607) true).map Grid.toRows)
private def box5498_13_gram53_right : Option (Grid 12) := box5498_13_gram53_rightRows.map Grid.ofRows
private theorem box5498_13_gram53_right_eq : splitChild? row5498Orientation.signs box5498_13_gram52_left 0 0 2 8 (-140980850685607) true = box5498_13_gram53_right := by decide +kernel

private def box5498_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram53_left.bind (run row5498Orientation.signs 5 0x32855382536265828632))).map Grid.toRows)
private def box5498_13_gram54_run0 : Option (Grid 12) := box5498_13_gram54_run0Rows.map Grid.ofRows
private theorem box5498_13_gram54_run0_eq : (box5498_13_gram53_left.bind (run row5498Orientation.signs 5 0x32855382536265828632)) = box5498_13_gram54_run0 := by decide +kernel

private theorem box5498_13_gram54_run : box5498_13_gram53_left.bind (run row5498Orientation.signs 5 0x32855382536265828632) = box5498_13_gram54_run0 :=
  box5498_13_gram54_run0_eq

def box5498_13_gram54 : Tree 12 := .close 5 0x32855382536265828632
private theorem box5498_13_gram54_checked : box5498_13_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram54_run (by decide +kernel)

private def box5498_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram53_right.bind (run row5498Orientation.signs 5 0x82535382536265828632))).map Grid.toRows)
private def box5498_13_gram55_run0 : Option (Grid 12) := box5498_13_gram55_run0Rows.map Grid.ofRows
private theorem box5498_13_gram55_run0_eq : (box5498_13_gram53_right.bind (run row5498Orientation.signs 5 0x82535382536265828632)) = box5498_13_gram55_run0 := by decide +kernel

private theorem box5498_13_gram55_run : box5498_13_gram53_right.bind (run row5498Orientation.signs 5 0x82535382536265828632) = box5498_13_gram55_run0 :=
  box5498_13_gram55_run0_eq

def box5498_13_gram55 : Tree 12 := .close 5 0x82535382536265828632
private theorem box5498_13_gram55_checked : box5498_13_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram55_run (by decide +kernel)

def box5498_13_gram53 : Tree 12 := .split 0 0x0 2 8 (-140980850685607) box5498_13_gram54 box5498_13_gram55
private theorem box5498_13_gram53_checked : box5498_13_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram53_run box5498_13_gram53_left_eq box5498_13_gram53_right_eq box5498_13_gram54_checked box5498_13_gram55_checked

private def box5498_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram52_right.bind (run row5498Orientation.signs 8 0x40312130321043818062863281326032213032102130321021303210816286322130))).map Grid.toRows)
private def box5498_13_gram56_run0 : Option (Grid 12) := box5498_13_gram56_run0Rows.map Grid.ofRows
private theorem box5498_13_gram56_run0_eq : (box5498_13_gram52_right.bind (run row5498Orientation.signs 8 0x40312130321043818062863281326032213032102130321021303210816286322130)) = box5498_13_gram56_run0 := by decide +kernel

private def box5498_13_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram56_run0.bind (run row5498Orientation.signs 8 0x403121303210438180628632813260322130))).map Grid.toRows)
private def box5498_13_gram56_run8 : Option (Grid 12) := box5498_13_gram56_run8Rows.map Grid.ofRows
private theorem box5498_13_gram56_run8_eq : (box5498_13_gram56_run0.bind (run row5498Orientation.signs 8 0x403121303210438180628632813260322130)) = box5498_13_gram56_run8 := by decide +kernel

private def box5498_13_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram56_run8.bind (run row5498Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5498_13_gram56_run16 : Option (Grid 12) := box5498_13_gram56_run16Rows.map Grid.ofRows
private theorem box5498_13_gram56_run16_eq : (box5498_13_gram56_run8.bind (run row5498Orientation.signs 1 0x4031)) = box5498_13_gram56_run16 := by decide +kernel

private theorem box5498_13_gram56_run : box5498_13_gram52_right.bind (run row5498Orientation.signs 17 0x40312130321043818062863281326032213032102130321021303210816286322130) = box5498_13_gram56_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x40312130321043818062863281326032213032102130321021303210816286322130 box5498_13_gram56_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x403121303210438180628632813260322130 box5498_13_gram56_run8_eq (box5498_13_gram56_run16_eq))

private def box5498_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram56_run16 0 0 2 8 (-140980850685607) false).map Grid.toRows)
private def box5498_13_gram56_left : Option (Grid 12) := box5498_13_gram56_leftRows.map Grid.ofRows
private theorem box5498_13_gram56_left_eq : splitChild? row5498Orientation.signs box5498_13_gram56_run16 0 0 2 8 (-140980850685607) false = box5498_13_gram56_left := by decide +kernel

private def box5498_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram56_run16 0 0 2 8 (-140980850685607) true).map Grid.toRows)
private def box5498_13_gram56_right : Option (Grid 12) := box5498_13_gram56_rightRows.map Grid.ofRows
private theorem box5498_13_gram56_right_eq : splitChild? row5498Orientation.signs box5498_13_gram56_run16 0 0 2 8 (-140980850685607) true = box5498_13_gram56_right := by decide +kernel

private def box5498_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram56_left.bind (run row5498Orientation.signs 4 0x536242b865828132))).map Grid.toRows)
private def box5498_13_gram57_run0 : Option (Grid 12) := box5498_13_gram57_run0Rows.map Grid.ofRows
private theorem box5498_13_gram57_run0_eq : (box5498_13_gram56_left.bind (run row5498Orientation.signs 4 0x536242b865828132)) = box5498_13_gram57_run0 := by decide +kernel

private theorem box5498_13_gram57_run : box5498_13_gram56_left.bind (run row5498Orientation.signs 4 0x536242b865828132) = box5498_13_gram57_run0 :=
  box5498_13_gram57_run0_eq

private def box5498_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram57_run0 0 0 3 8 (93328210768593) false).map Grid.toRows)
private def box5498_13_gram57_left : Option (Grid 12) := box5498_13_gram57_leftRows.map Grid.ofRows
private theorem box5498_13_gram57_left_eq : splitChild? row5498Orientation.signs box5498_13_gram57_run0 0 0 3 8 (93328210768593) false = box5498_13_gram57_left := by decide +kernel

private def box5498_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram57_run0 0 0 3 8 (93328210768593) true).map Grid.toRows)
private def box5498_13_gram57_right : Option (Grid 12) := box5498_13_gram57_rightRows.map Grid.ofRows
private theorem box5498_13_gram57_right_eq : splitChild? row5498Orientation.signs box5498_13_gram57_run0 0 0 3 8 (93328210768593) true = box5498_13_gram57_right := by decide +kernel

private def box5498_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram57_left.bind (run row5498Orientation.signs 8 0x835253424321423021305387328542834083538280324381))).map Grid.toRows)
private def box5498_13_gram58_run0 : Option (Grid 12) := box5498_13_gram58_run0Rows.map Grid.ofRows
private theorem box5498_13_gram58_run0_eq : (box5498_13_gram57_left.bind (run row5498Orientation.signs 8 0x835253424321423021305387328542834083538280324381)) = box5498_13_gram58_run0 := by decide +kernel

private def box5498_13_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram58_run0.bind (run row5498Orientation.signs 4 0x8352534243214230))).map Grid.toRows)
private def box5498_13_gram58_run8 : Option (Grid 12) := box5498_13_gram58_run8Rows.map Grid.ofRows
private theorem box5498_13_gram58_run8_eq : (box5498_13_gram58_run0.bind (run row5498Orientation.signs 4 0x8352534243214230)) = box5498_13_gram58_run8 := by decide +kernel

private theorem box5498_13_gram58_run : box5498_13_gram57_left.bind (run row5498Orientation.signs 12 0x835253424321423021305387328542834083538280324381) = box5498_13_gram58_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x835253424321423021305387328542834083538280324381 box5498_13_gram58_run0_eq (box5498_13_gram58_run8_eq)

def box5498_13_gram58 : Tree 12 := .close 12 0x835253424321423021305387328542834083538280324381
private theorem box5498_13_gram58_checked : box5498_13_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram58_run (by decide +kernel)

private def box5498_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram57_right.bind (run row5498Orientation.signs 8 0x7285758372837543538253627231538774837183658286324381))).map Grid.toRows)
private def box5498_13_gram59_run0 : Option (Grid 12) := box5498_13_gram59_run0Rows.map Grid.ofRows
private theorem box5498_13_gram59_run0_eq : (box5498_13_gram57_right.bind (run row5498Orientation.signs 8 0x7285758372837543538253627231538774837183658286324381)) = box5498_13_gram59_run0 := by decide +kernel

private def box5498_13_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram59_run0.bind (run row5498Orientation.signs 5 0x72857583728375435382))).map Grid.toRows)
private def box5498_13_gram59_run8 : Option (Grid 12) := box5498_13_gram59_run8Rows.map Grid.ofRows
private theorem box5498_13_gram59_run8_eq : (box5498_13_gram59_run0.bind (run row5498Orientation.signs 5 0x72857583728375435382)) = box5498_13_gram59_run8 := by decide +kernel

private theorem box5498_13_gram59_run : box5498_13_gram57_right.bind (run row5498Orientation.signs 13 0x7285758372837543538253627231538774837183658286324381) = box5498_13_gram59_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x7285758372837543538253627231538774837183658286324381 box5498_13_gram59_run0_eq (box5498_13_gram59_run8_eq)

def box5498_13_gram59 : Tree 12 := .close 13 0x7285758372837543538253627231538774837183658286324381
private theorem box5498_13_gram59_checked : box5498_13_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram59_run (by decide +kernel)

def box5498_13_gram57 : Tree 12 := .split 4 0x536242b865828132 3 8 (93328210768593) box5498_13_gram58 box5498_13_gram59
private theorem box5498_13_gram57_checked : box5498_13_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram57_run box5498_13_gram57_left_eq box5498_13_gram57_right_eq box5498_13_gram58_checked box5498_13_gram59_checked

private def box5498_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram56_right.bind (run row5498Orientation.signs 8 0x74537543534232417421432174804230748342834083536280314031432142b8728580324210))).map Grid.toRows)
private def box5498_13_gram60_run0 : Option (Grid 12) := box5498_13_gram60_run0Rows.map Grid.ofRows
private theorem box5498_13_gram60_run0_eq : (box5498_13_gram56_right.bind (run row5498Orientation.signs 8 0x74537543534232417421432174804230748342834083536280314031432142b8728580324210)) = box5498_13_gram60_run0 := by decide +kernel

private def box5498_13_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram60_run0.bind (run row5498Orientation.signs 8 0x74537543534232417421432174804230748342834083))).map Grid.toRows)
private def box5498_13_gram60_run8 : Option (Grid 12) := box5498_13_gram60_run8Rows.map Grid.ofRows
private theorem box5498_13_gram60_run8_eq : (box5498_13_gram60_run0.bind (run row5498Orientation.signs 8 0x74537543534232417421432174804230748342834083)) = box5498_13_gram60_run8 := by decide +kernel

private def box5498_13_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram60_run8.bind (run row5498Orientation.signs 3 0x745375435342))).map Grid.toRows)
private def box5498_13_gram60_run16 : Option (Grid 12) := box5498_13_gram60_run16Rows.map Grid.ofRows
private theorem box5498_13_gram60_run16_eq : (box5498_13_gram60_run8.bind (run row5498Orientation.signs 3 0x745375435342)) = box5498_13_gram60_run16 := by decide +kernel

private theorem box5498_13_gram60_run : box5498_13_gram56_right.bind (run row5498Orientation.signs 19 0x74537543534232417421432174804230748342834083536280314031432142b8728580324210) = box5498_13_gram60_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x74537543534232417421432174804230748342834083536280314031432142b8728580324210 box5498_13_gram60_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x74537543534232417421432174804230748342834083 box5498_13_gram60_run8_eq (box5498_13_gram60_run16_eq))

def box5498_13_gram60 : Tree 12 := .close 19 0x74537543534232417421432174804230748342834083536280314031432142b8728580324210
private theorem box5498_13_gram60_checked : box5498_13_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram60_run (by decide +kernel)

def box5498_13_gram56 : Tree 12 := .split 17 0x40312130321043818062863281326032213032102130321021303210816286322130 2 8 (-140980850685607) box5498_13_gram57 box5498_13_gram60
private theorem box5498_13_gram56_checked : box5498_13_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram56_run box5498_13_gram56_left_eq box5498_13_gram56_right_eq box5498_13_gram57_checked box5498_13_gram60_checked

def box5498_13_gram52 : Tree 12 := .split 1 0x5387 2 3 (86627610992118) box5498_13_gram53 box5498_13_gram56
private theorem box5498_13_gram52_checked : box5498_13_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram52_run box5498_13_gram52_left_eq box5498_13_gram52_right_eq box5498_13_gram53_checked box5498_13_gram56_checked

def box5498_13_gram44 : Tree 12 := .split 0 0x0 3 8 (71446237879838) box5498_13_gram45 box5498_13_gram52
private theorem box5498_13_gram44_checked : box5498_13_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram44_run box5498_13_gram44_left_eq box5498_13_gram44_right_eq box5498_13_gram45_checked box5498_13_gram52_checked

def box5498_13_gram2 : Tree 12 := .split 0 0x0 2 8 (-163640562402262) box5498_13_gram3 box5498_13_gram44
theorem box5498_13_gram2_checked : box5498_13_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram2_run box5498_13_gram2_left_eq box5498_13_gram2_right_eq box5498_13_gram3_checked box5498_13_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
