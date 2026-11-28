module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1053_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_31_gram1103_run0 : Option (Grid 12) := box12112_31_gram1103_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1103_run0_eq : (box12112_31_gram1053_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_31_gram1103_run0 := by decide +kernel

private theorem box12112_31_gram1103_run : box12112_31_gram1053_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_31_gram1103_run0 :=
  box12112_31_gram1103_run0_eq

private def box12112_31_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1103_run0 0 0 2 3 (77678484929731) false).map Grid.toRows)
private def box12112_31_gram1103_left : Option (Grid 12) := box12112_31_gram1103_leftRows.map Grid.ofRows
private theorem box12112_31_gram1103_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1103_run0 0 0 2 3 (77678484929731) false = box12112_31_gram1103_left := by decide +kernel

private def box12112_31_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1103_run0 0 0 2 3 (77678484929731) true).map Grid.toRows)
private def box12112_31_gram1103_right : Option (Grid 12) := box12112_31_gram1103_rightRows.map Grid.ofRows
private theorem box12112_31_gram1103_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1103_run0 0 0 2 3 (77678484929731) true = box12112_31_gram1103_right := by decide +kernel

private def box12112_31_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1103_left.bind (run row12112Orientation.signs 18 0x619491846481846184658163918261828632653281325382865281526532613251322130))).map Grid.toRows)
private def box12112_31_gram1104_run0 : Option (Grid 12) := box12112_31_gram1104_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1104_run0_eq : (box12112_31_gram1103_left.bind (run row12112Orientation.signs 18 0x619491846481846184658163918261828632653281325382865281526532613251322130)) = box12112_31_gram1104_run0 := by decide +kernel

private theorem box12112_31_gram1104_run : box12112_31_gram1103_left.bind (run row12112Orientation.signs 18 0x619491846481846184658163918261828632653281325382865281526532613251322130) = box12112_31_gram1104_run0 :=
  box12112_31_gram1104_run0_eq

def box12112_31_gram1104 : Tree 12 := .close 18 0x619491846481846184658163918261828632653281325382865281526532613251322130
private theorem box12112_31_gram1104_checked : box12112_31_gram1104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1103_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1104_run (by decide +kernel)

private def box12112_31_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1103_right.bind (run row12112Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box12112_31_gram1105_run0 : Option (Grid 12) := box12112_31_gram1105_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1105_run0_eq : (box12112_31_gram1103_right.bind (run row12112Orientation.signs 2 0x51322130)) = box12112_31_gram1105_run0 := by decide +kernel

private theorem box12112_31_gram1105_run : box12112_31_gram1103_right.bind (run row12112Orientation.signs 2 0x51322130) = box12112_31_gram1105_run0 :=
  box12112_31_gram1105_run0_eq

private def box12112_31_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1105_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram1105_left : Option (Grid 12) := box12112_31_gram1105_leftRows.map Grid.ofRows
private theorem box12112_31_gram1105_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1105_run0 0 0 3 6 (33953014083306) false = box12112_31_gram1105_left := by decide +kernel

private def box12112_31_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1105_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram1105_right : Option (Grid 12) := box12112_31_gram1105_rightRows.map Grid.ofRows
private theorem box12112_31_gram1105_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1105_run0 0 0 3 6 (33953014083306) true = box12112_31_gram1105_right := by decide +kernel

private def box12112_31_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1105_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_31_gram1106_run0 : Option (Grid 12) := box12112_31_gram1106_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1106_run0_eq : (box12112_31_gram1105_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_31_gram1106_run0 := by decide +kernel

private theorem box12112_31_gram1106_run : box12112_31_gram1105_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_31_gram1106_run0 :=
  box12112_31_gram1106_run0_eq

private def box12112_31_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1106_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram1106_left : Option (Grid 12) := box12112_31_gram1106_leftRows.map Grid.ofRows
private theorem box12112_31_gram1106_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1106_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram1106_left := by decide +kernel

private def box12112_31_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1106_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram1106_right : Option (Grid 12) := box12112_31_gram1106_rightRows.map Grid.ofRows
private theorem box12112_31_gram1106_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1106_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram1106_right := by decide +kernel

private def box12112_31_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1106_left.bind (run row12112Orientation.signs 12 0xb263b3767683728372638632768386528152653251325382))).map Grid.toRows)
private def box12112_31_gram1107_run0 : Option (Grid 12) := box12112_31_gram1107_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1107_run0_eq : (box12112_31_gram1106_left.bind (run row12112Orientation.signs 12 0xb263b3767683728372638632768386528152653251325382)) = box12112_31_gram1107_run0 := by decide +kernel

private theorem box12112_31_gram1107_run : box12112_31_gram1106_left.bind (run row12112Orientation.signs 12 0xb263b3767683728372638632768386528152653251325382) = box12112_31_gram1107_run0 :=
  box12112_31_gram1107_run0_eq

private def box12112_31_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1107_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1107_left : Option (Grid 12) := box12112_31_gram1107_leftRows.map Grid.ofRows
private theorem box12112_31_gram1107_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1107_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1107_left := by decide +kernel

private def box12112_31_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1107_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1107_right : Option (Grid 12) := box12112_31_gram1107_rightRows.map Grid.ofRows
private theorem box12112_31_gram1107_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1107_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1107_right := by decide +kernel

private def box12112_31_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1107_left.bind (run row12112Orientation.signs 14 0x81424281846142515496958684656582518286326532813261322130))).map Grid.toRows)
private def box12112_31_gram1108_run0 : Option (Grid 12) := box12112_31_gram1108_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1108_run0_eq : (box12112_31_gram1107_left.bind (run row12112Orientation.signs 14 0x81424281846142515496958684656582518286326532813261322130)) = box12112_31_gram1108_run0 := by decide +kernel

private theorem box12112_31_gram1108_run : box12112_31_gram1107_left.bind (run row12112Orientation.signs 14 0x81424281846142515496958684656582518286326532813261322130) = box12112_31_gram1108_run0 :=
  box12112_31_gram1108_run0_eq

def box12112_31_gram1108 : Tree 12 := .close 14 0x81424281846142515496958684656582518286326532813261322130
private theorem box12112_31_gram1108_checked : box12112_31_gram1108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1107_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1108_run (by decide +kernel)

private def box12112_31_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1107_right.bind (run row12112Orientation.signs 19 0x916464b3b463b372b432648184314321431042107283b2639182b37281326132927140212130))).map Grid.toRows)
private def box12112_31_gram1109_run0 : Option (Grid 12) := box12112_31_gram1109_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1109_run0_eq : (box12112_31_gram1107_right.bind (run row12112Orientation.signs 19 0x916464b3b463b372b432648184314321431042107283b2639182b37281326132927140212130)) = box12112_31_gram1109_run0 := by decide +kernel

private theorem box12112_31_gram1109_run : box12112_31_gram1107_right.bind (run row12112Orientation.signs 19 0x916464b3b463b372b432648184314321431042107283b2639182b37281326132927140212130) = box12112_31_gram1109_run0 :=
  box12112_31_gram1109_run0_eq

def box12112_31_gram1109 : Tree 12 := .close 19 0x916464b3b463b372b432648184314321431042107283b2639182b37281326132927140212130
private theorem box12112_31_gram1109_checked : box12112_31_gram1109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1107_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1109_run (by decide +kernel)

def box12112_31_gram1107 : Tree 12 := .split 12 0xb263b3767683728372638632768386528152653251325382 2 3 (85553881730021) box12112_31_gram1108 box12112_31_gram1109
private theorem box12112_31_gram1107_checked : box12112_31_gram1107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1106_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1107_run box12112_31_gram1107_left_eq box12112_31_gram1107_right_eq box12112_31_gram1108_checked box12112_31_gram1109_checked

private def box12112_31_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1106_right.bind (run row12112Orientation.signs 13 0x8142428184614251549695868465658261828632518286528132))).map Grid.toRows)
private def box12112_31_gram1110_run0 : Option (Grid 12) := box12112_31_gram1110_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1110_run0_eq : (box12112_31_gram1106_right.bind (run row12112Orientation.signs 13 0x8142428184614251549695868465658261828632518286528132)) = box12112_31_gram1110_run0 := by decide +kernel

private theorem box12112_31_gram1110_run : box12112_31_gram1106_right.bind (run row12112Orientation.signs 13 0x8142428184614251549695868465658261828632518286528132) = box12112_31_gram1110_run0 :=
  box12112_31_gram1110_run0_eq

def box12112_31_gram1110 : Tree 12 := .close 13 0x8142428184614251549695868465658261828632518286528132
private theorem box12112_31_gram1110_checked : box12112_31_gram1110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1106_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1110_run (by decide +kernel)

def box12112_31_gram1106 : Tree 12 := .split 1 0x6132 2 8 (-86448839603444) box12112_31_gram1107 box12112_31_gram1110
private theorem box12112_31_gram1106_checked : box12112_31_gram1106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1105_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1106_run box12112_31_gram1106_left_eq box12112_31_gram1106_right_eq box12112_31_gram1107_checked box12112_31_gram1110_checked

private def box12112_31_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1105_right.bind (run row12112Orientation.signs 2 0xb1636132))).map Grid.toRows)
private def box12112_31_gram1111_run0 : Option (Grid 12) := box12112_31_gram1111_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1111_run0_eq : (box12112_31_gram1105_right.bind (run row12112Orientation.signs 2 0xb1636132)) = box12112_31_gram1111_run0 := by decide +kernel

private theorem box12112_31_gram1111_run : box12112_31_gram1105_right.bind (run row12112Orientation.signs 2 0xb1636132) = box12112_31_gram1111_run0 :=
  box12112_31_gram1111_run0_eq

private def box12112_31_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1111_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram1111_left : Option (Grid 12) := box12112_31_gram1111_leftRows.map Grid.ofRows
private theorem box12112_31_gram1111_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1111_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram1111_left := by decide +kernel

private def box12112_31_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1111_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram1111_right : Option (Grid 12) := box12112_31_gram1111_rightRows.map Grid.ofRows
private theorem box12112_31_gram1111_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1111_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram1111_right := by decide +kernel

private def box12112_31_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1111_left.bind (run row12112Orientation.signs 12 0xb263b3767683728372638632768386528152653251325382))).map Grid.toRows)
private def box12112_31_gram1112_run0 : Option (Grid 12) := box12112_31_gram1112_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1112_run0_eq : (box12112_31_gram1111_left.bind (run row12112Orientation.signs 12 0xb263b3767683728372638632768386528152653251325382)) = box12112_31_gram1112_run0 := by decide +kernel

private theorem box12112_31_gram1112_run : box12112_31_gram1111_left.bind (run row12112Orientation.signs 12 0xb263b3767683728372638632768386528152653251325382) = box12112_31_gram1112_run0 :=
  box12112_31_gram1112_run0_eq

private def box12112_31_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1112_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1112_left : Option (Grid 12) := box12112_31_gram1112_leftRows.map Grid.ofRows
private theorem box12112_31_gram1112_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1112_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1112_left := by decide +kernel

private def box12112_31_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1112_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1112_right : Option (Grid 12) := box12112_31_gram1112_rightRows.map Grid.ofRows
private theorem box12112_31_gram1112_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1112_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1112_right := by decide +kernel

private def box12112_31_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1112_left.bind (run row12112Orientation.signs 15 0x543243814281846154614251549695868465658251828632813261322130))).map Grid.toRows)
private def box12112_31_gram1113_run0 : Option (Grid 12) := box12112_31_gram1113_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1113_run0_eq : (box12112_31_gram1112_left.bind (run row12112Orientation.signs 15 0x543243814281846154614251549695868465658251828632813261322130)) = box12112_31_gram1113_run0 := by decide +kernel

private theorem box12112_31_gram1113_run : box12112_31_gram1112_left.bind (run row12112Orientation.signs 15 0x543243814281846154614251549695868465658251828632813261322130) = box12112_31_gram1113_run0 :=
  box12112_31_gram1113_run0_eq

def box12112_31_gram1113 : Tree 12 := .close 15 0x543243814281846154614251549695868465658251828632813261322130
private theorem box12112_31_gram1113_checked : box12112_31_gram1113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1112_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1113_run (by decide +kernel)

private def box12112_31_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1112_right.bind (run row12112Orientation.signs 21 0x10b3b142b43242814251843143214310421054969586b2635182b372b172653281327132513240212130))).map Grid.toRows)
private def box12112_31_gram1114_run0 : Option (Grid 12) := box12112_31_gram1114_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1114_run0_eq : (box12112_31_gram1112_right.bind (run row12112Orientation.signs 21 0x10b3b142b43242814251843143214310421054969586b2635182b372b172653281327132513240212130)) = box12112_31_gram1114_run0 := by decide +kernel

private theorem box12112_31_gram1114_run : box12112_31_gram1112_right.bind (run row12112Orientation.signs 21 0x10b3b142b43242814251843143214310421054969586b2635182b372b172653281327132513240212130) = box12112_31_gram1114_run0 :=
  box12112_31_gram1114_run0_eq

def box12112_31_gram1114 : Tree 12 := .close 21 0x10b3b142b43242814251843143214310421054969586b2635182b372b172653281327132513240212130
private theorem box12112_31_gram1114_checked : box12112_31_gram1114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1112_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1114_run (by decide +kernel)

def box12112_31_gram1112 : Tree 12 := .split 12 0xb263b3767683728372638632768386528152653251325382 2 3 (85553881730021) box12112_31_gram1113 box12112_31_gram1114
private theorem box12112_31_gram1112_checked : box12112_31_gram1112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1111_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1112_run box12112_31_gram1112_left_eq box12112_31_gram1112_right_eq box12112_31_gram1113_checked box12112_31_gram1114_checked

private def box12112_31_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1111_right.bind (run row12112Orientation.signs 14 0x42818421213042989286328684658163658261828632428586528132))).map Grid.toRows)
private def box12112_31_gram1115_run0 : Option (Grid 12) := box12112_31_gram1115_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1115_run0_eq : (box12112_31_gram1111_right.bind (run row12112Orientation.signs 14 0x42818421213042989286328684658163658261828632428586528132)) = box12112_31_gram1115_run0 := by decide +kernel

private theorem box12112_31_gram1115_run : box12112_31_gram1111_right.bind (run row12112Orientation.signs 14 0x42818421213042989286328684658163658261828632428586528132) = box12112_31_gram1115_run0 :=
  box12112_31_gram1115_run0_eq

def box12112_31_gram1115 : Tree 12 := .close 14 0x42818421213042989286328684658163658261828632428586528132
private theorem box12112_31_gram1115_checked : box12112_31_gram1115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1111_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1115_run (by decide +kernel)

def box12112_31_gram1111 : Tree 12 := .split 2 0xb1636132 2 8 (-86448839603444) box12112_31_gram1112 box12112_31_gram1115
private theorem box12112_31_gram1111_checked : box12112_31_gram1111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1105_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1111_run box12112_31_gram1111_left_eq box12112_31_gram1111_right_eq box12112_31_gram1112_checked box12112_31_gram1115_checked

def box12112_31_gram1105 : Tree 12 := .split 2 0x51322130 3 6 (33953014083306) box12112_31_gram1106 box12112_31_gram1111
private theorem box12112_31_gram1105_checked : box12112_31_gram1105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1103_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1105_run box12112_31_gram1105_left_eq box12112_31_gram1105_right_eq box12112_31_gram1106_checked box12112_31_gram1111_checked

def box12112_31_gram1103 : Tree 12 := .split 1 0x4285 2 3 (77678484929731) box12112_31_gram1104 box12112_31_gram1105
theorem box12112_31_gram1103_checked : box12112_31_gram1103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1053_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1103_run box12112_31_gram1103_left_eq box12112_31_gram1103_right_eq box12112_31_gram1104_checked box12112_31_gram1105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
