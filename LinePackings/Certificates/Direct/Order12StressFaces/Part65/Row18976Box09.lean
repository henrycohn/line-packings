module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box18976_9_start : Option (Grid 12) := box18976_9_startRows.map Grid.ofRows
private theorem box18976_9_start_eq : (some (angleStart row18976Pattern row18976Cuts (207112806300908, 207482242207841))) = box18976_9_start := by decide +kernel

private def box18976_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_start.bind (run row18976Orientation.signs 3 0x215321303210))).map Grid.toRows)
private def box18976_9_gram0_run0 : Option (Grid 12) := box18976_9_gram0_run0Rows.map Grid.ofRows
private theorem box18976_9_gram0_run0_eq : (box18976_9_start.bind (run row18976Orientation.signs 3 0x215321303210)) = box18976_9_gram0_run0 := by decide +kernel

private theorem box18976_9_gram0_run : box18976_9_start.bind (run row18976Orientation.signs 3 0x215321303210) = box18976_9_gram0_run0 :=
  box18976_9_gram0_run0_eq

private def box18976_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram0_run0 0 0 4 5 (117001101917044) false).map Grid.toRows)
private def box18976_9_gram0_left : Option (Grid 12) := box18976_9_gram0_leftRows.map Grid.ofRows
private theorem box18976_9_gram0_left_eq : splitChild? row18976Orientation.signs box18976_9_gram0_run0 0 0 4 5 (117001101917044) false = box18976_9_gram0_left := by decide +kernel

private def box18976_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram0_run0 0 0 4 5 (117001101917044) true).map Grid.toRows)
private def box18976_9_gram0_right : Option (Grid 12) := box18976_9_gram0_rightRows.map Grid.ofRows
private theorem box18976_9_gram0_right_eq : splitChild? row18976Orientation.signs box18976_9_gram0_run0 0 0 4 5 (117001101917044) true = box18976_9_gram0_right := by decide +kernel

private def box18976_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram0_left.bind (run row18976Orientation.signs 16 0x3210215365326032213032102153213032102153213032102153435121303210))).map Grid.toRows)
private def box18976_9_gram1_run0 : Option (Grid 12) := box18976_9_gram1_run0Rows.map Grid.ofRows
private theorem box18976_9_gram1_run0_eq : (box18976_9_gram0_left.bind (run row18976Orientation.signs 16 0x3210215365326032213032102153213032102153213032102153435121303210)) = box18976_9_gram1_run0 := by decide +kernel

private theorem box18976_9_gram1_run : box18976_9_gram0_left.bind (run row18976Orientation.signs 16 0x3210215365326032213032102153213032102153213032102153435121303210) = box18976_9_gram1_run0 :=
  box18976_9_gram1_run0_eq

private def box18976_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram1_run0 0 0 3 4 (142935186060677) false).map Grid.toRows)
private def box18976_9_gram1_left : Option (Grid 12) := box18976_9_gram1_leftRows.map Grid.ofRows
private theorem box18976_9_gram1_left_eq : splitChild? row18976Orientation.signs box18976_9_gram1_run0 0 0 3 4 (142935186060677) false = box18976_9_gram1_left := by decide +kernel

private def box18976_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram1_run0 0 0 3 4 (142935186060677) true).map Grid.toRows)
private def box18976_9_gram1_right : Option (Grid 12) := box18976_9_gram1_rightRows.map Grid.ofRows
private theorem box18976_9_gram1_right_eq : splitChild? row18976Orientation.signs box18976_9_gram1_run0 0 0 3 4 (142935186060677) true = box18976_9_gram1_right := by decide +kernel

private def box18976_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram1_left.bind (run row18976Orientation.signs 4 0x2153615265325341))).map Grid.toRows)
private def box18976_9_gram2_run0 : Option (Grid 12) := box18976_9_gram2_run0Rows.map Grid.ofRows
private theorem box18976_9_gram2_run0_eq : (box18976_9_gram1_left.bind (run row18976Orientation.signs 4 0x2153615265325341)) = box18976_9_gram2_run0 := by decide +kernel

private theorem box18976_9_gram2_run : box18976_9_gram1_left.bind (run row18976Orientation.signs 4 0x2153615265325341) = box18976_9_gram2_run0 :=
  box18976_9_gram2_run0_eq

private def box18976_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram2_run0 0 0 3 4 (110661657987095) false).map Grid.toRows)
private def box18976_9_gram2_left : Option (Grid 12) := box18976_9_gram2_leftRows.map Grid.ofRows
private theorem box18976_9_gram2_left_eq : splitChild? row18976Orientation.signs box18976_9_gram2_run0 0 0 3 4 (110661657987095) false = box18976_9_gram2_left := by decide +kernel

private def box18976_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram2_run0 0 0 3 4 (110661657987095) true).map Grid.toRows)
private def box18976_9_gram2_right : Option (Grid 12) := box18976_9_gram2_rightRows.map Grid.ofRows
private theorem box18976_9_gram2_right_eq : splitChild? row18976Orientation.signs box18976_9_gram2_run0 0 0 3 4 (110661657987095) true = box18976_9_gram2_right := by decide +kernel

private def box18976_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram2_left.bind (run row18976Orientation.signs 5 0x63545463645365325341))).map Grid.toRows)
private def box18976_9_gram3_run0 : Option (Grid 12) := box18976_9_gram3_run0Rows.map Grid.ofRows
private theorem box18976_9_gram3_run0_eq : (box18976_9_gram2_left.bind (run row18976Orientation.signs 5 0x63545463645365325341)) = box18976_9_gram3_run0 := by decide +kernel

private theorem box18976_9_gram3_run : box18976_9_gram2_left.bind (run row18976Orientation.signs 5 0x63545463645365325341) = box18976_9_gram3_run0 :=
  box18976_9_gram3_run0_eq

def box18976_9_gram3 : Tree 12 := .close 5 0x63545463645365325341
private theorem box18976_9_gram3_checked : box18976_9_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box18976_9_gram3_run (by decide +kernel)

private def box18976_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram2_right.bind (run row18976Orientation.signs 26 0x65434362653232616431423163212130612032104286618454632163645365326132632061846084645381436532403121303210))).map Grid.toRows)
private def box18976_9_gram4_run0 : Option (Grid 12) := box18976_9_gram4_run0Rows.map Grid.ofRows
private theorem box18976_9_gram4_run0_eq : (box18976_9_gram2_right.bind (run row18976Orientation.signs 26 0x65434362653232616431423163212130612032104286618454632163645365326132632061846084645381436532403121303210)) = box18976_9_gram4_run0 := by decide +kernel

private theorem box18976_9_gram4_run : box18976_9_gram2_right.bind (run row18976Orientation.signs 26 0x65434362653232616431423163212130612032104286618454632163645365326132632061846084645381436532403121303210) = box18976_9_gram4_run0 :=
  box18976_9_gram4_run0_eq

def box18976_9_gram4 : Tree 12 := .close 26 0x65434362653232616431423163212130612032104286618454632163645365326132632061846084645381436532403121303210
private theorem box18976_9_gram4_checked : box18976_9_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box18976_9_gram4_run (by decide +kernel)

def box18976_9_gram2 : Tree 12 := .split 4 0x2153615265325341 3 4 (110661657987095) box18976_9_gram3 box18976_9_gram4
private theorem box18976_9_gram2_checked : box18976_9_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box18976_9_gram2_run box18976_9_gram2_left_eq box18976_9_gram2_right_eq box18976_9_gram3_checked box18976_9_gram4_checked

private def box18976_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram1_right.bind (run row18976Orientation.signs 2 0x81404031))).map Grid.toRows)
private def box18976_9_gram5_run0 : Option (Grid 12) := box18976_9_gram5_run0Rows.map Grid.ofRows
private theorem box18976_9_gram5_run0_eq : (box18976_9_gram1_right.bind (run row18976Orientation.signs 2 0x81404031)) = box18976_9_gram5_run0 := by decide +kernel

private theorem box18976_9_gram5_run : box18976_9_gram1_right.bind (run row18976Orientation.signs 2 0x81404031) = box18976_9_gram5_run0 :=
  box18976_9_gram5_run0_eq

private def box18976_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram5_run0 0 0 4 5 (72287998934570) false).map Grid.toRows)
private def box18976_9_gram5_left : Option (Grid 12) := box18976_9_gram5_leftRows.map Grid.ofRows
private theorem box18976_9_gram5_left_eq : splitChild? row18976Orientation.signs box18976_9_gram5_run0 0 0 4 5 (72287998934570) false = box18976_9_gram5_left := by decide +kernel

private def box18976_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram5_run0 0 0 4 5 (72287998934570) true).map Grid.toRows)
private def box18976_9_gram5_right : Option (Grid 12) := box18976_9_gram5_rightRows.map Grid.ofRows
private theorem box18976_9_gram5_right_eq : splitChild? row18976Orientation.signs box18976_9_gram5_run0 0 0 4 5 (72287998934570) true = box18976_9_gram5_right := by decide +kernel

private def box18976_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram5_left.bind (run row18976Orientation.signs 3 0x612060846453))).map Grid.toRows)
private def box18976_9_gram6_run0 : Option (Grid 12) := box18976_9_gram6_run0Rows.map Grid.ofRows
private theorem box18976_9_gram6_run0_eq : (box18976_9_gram5_left.bind (run row18976Orientation.signs 3 0x612060846453)) = box18976_9_gram6_run0 := by decide +kernel

private theorem box18976_9_gram6_run : box18976_9_gram5_left.bind (run row18976Orientation.signs 3 0x612060846453) = box18976_9_gram6_run0 :=
  box18976_9_gram6_run0_eq

private def box18976_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram6_run0 0 0 3 4 (175208714134259) false).map Grid.toRows)
private def box18976_9_gram6_left : Option (Grid 12) := box18976_9_gram6_leftRows.map Grid.ofRows
private theorem box18976_9_gram6_left_eq : splitChild? row18976Orientation.signs box18976_9_gram6_run0 0 0 3 4 (175208714134259) false = box18976_9_gram6_left := by decide +kernel

private def box18976_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram6_run0 0 0 3 4 (175208714134259) true).map Grid.toRows)
private def box18976_9_gram6_right : Option (Grid 12) := box18976_9_gram6_rightRows.map Grid.ofRows
private theorem box18976_9_gram6_right_eq : splitChild? row18976Orientation.signs box18976_9_gram6_run0 0 0 3 4 (175208714134259) true = box18976_9_gram6_right := by decide +kernel

private def box18976_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram6_left.bind (run row18976Orientation.signs 22 0x6053654350626052653243515341543160315031613061846084536463546543814365325341504154314031))).map Grid.toRows)
private def box18976_9_gram7_run0 : Option (Grid 12) := box18976_9_gram7_run0Rows.map Grid.ofRows
private theorem box18976_9_gram7_run0_eq : (box18976_9_gram6_left.bind (run row18976Orientation.signs 22 0x6053654350626052653243515341543160315031613061846084536463546543814365325341504154314031)) = box18976_9_gram7_run0 := by decide +kernel

private theorem box18976_9_gram7_run : box18976_9_gram6_left.bind (run row18976Orientation.signs 22 0x6053654350626052653243515341543160315031613061846084536463546543814365325341504154314031) = box18976_9_gram7_run0 :=
  box18976_9_gram7_run0_eq

def box18976_9_gram7 : Tree 12 := .close 22 0x6053654350626052653243515341543160315031613061846084536463546543814365325341504154314031
private theorem box18976_9_gram7_checked : box18976_9_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box18976_9_gram7_run (by decide +kernel)

private def box18976_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram6_right.bind (run row18976Orientation.signs 22 0x4183816361326321213032106184816321636132213032102163613221303210618421638140618481434031))).map Grid.toRows)
private def box18976_9_gram8_run0 : Option (Grid 12) := box18976_9_gram8_run0Rows.map Grid.ofRows
private theorem box18976_9_gram8_run0_eq : (box18976_9_gram6_right.bind (run row18976Orientation.signs 22 0x4183816361326321213032106184816321636132213032102163613221303210618421638140618481434031)) = box18976_9_gram8_run0 := by decide +kernel

private theorem box18976_9_gram8_run : box18976_9_gram6_right.bind (run row18976Orientation.signs 22 0x4183816361326321213032106184816321636132213032102163613221303210618421638140618481434031) = box18976_9_gram8_run0 :=
  box18976_9_gram8_run0_eq

def box18976_9_gram8 : Tree 12 := .close 22 0x4183816361326321213032106184816321636132213032102163613221303210618421638140618481434031
private theorem box18976_9_gram8_checked : box18976_9_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box18976_9_gram8_run (by decide +kernel)

def box18976_9_gram6 : Tree 12 := .split 3 0x612060846453 3 4 (175208714134259) box18976_9_gram7 box18976_9_gram8
private theorem box18976_9_gram6_checked : box18976_9_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box18976_9_gram6_run box18976_9_gram6_left_eq box18976_9_gram6_right_eq box18976_9_gram7_checked box18976_9_gram8_checked

private def box18976_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram5_right.bind (run row18976Orientation.signs 7 0x2153612032106084645321535341))).map Grid.toRows)
private def box18976_9_gram9_run0 : Option (Grid 12) := box18976_9_gram9_run0Rows.map Grid.ofRows
private theorem box18976_9_gram9_run0_eq : (box18976_9_gram5_right.bind (run row18976Orientation.signs 7 0x2153612032106084645321535341)) = box18976_9_gram9_run0 := by decide +kernel

private theorem box18976_9_gram9_run : box18976_9_gram5_right.bind (run row18976Orientation.signs 7 0x2153612032106084645321535341) = box18976_9_gram9_run0 :=
  box18976_9_gram9_run0_eq

private def box18976_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram9_run0 0 0 3 4 (175208714134259) false).map Grid.toRows)
private def box18976_9_gram9_left : Option (Grid 12) := box18976_9_gram9_leftRows.map Grid.ofRows
private theorem box18976_9_gram9_left_eq : splitChild? row18976Orientation.signs box18976_9_gram9_run0 0 0 3 4 (175208714134259) false = box18976_9_gram9_left := by decide +kernel

private def box18976_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram9_run0 0 0 3 4 (175208714134259) true).map Grid.toRows)
private def box18976_9_gram9_right : Option (Grid 12) := box18976_9_gram9_rightRows.map Grid.ofRows
private theorem box18976_9_gram9_right_eq : splitChild? row18976Orientation.signs box18976_9_gram9_run0 0 0 3 4 (175208714134259) true = box18976_9_gram9_right := by decide +kernel

private def box18976_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram9_left.bind (run row18976Orientation.signs 14 0x63212130612032106184608421638140321061842153814353414031))).map Grid.toRows)
private def box18976_9_gram10_run0 : Option (Grid 12) := box18976_9_gram10_run0Rows.map Grid.ofRows
private theorem box18976_9_gram10_run0_eq : (box18976_9_gram9_left.bind (run row18976Orientation.signs 14 0x63212130612032106184608421638140321061842153814353414031)) = box18976_9_gram10_run0 := by decide +kernel

private theorem box18976_9_gram10_run : box18976_9_gram9_left.bind (run row18976Orientation.signs 14 0x63212130612032106184608421638140321061842153814353414031) = box18976_9_gram10_run0 :=
  box18976_9_gram10_run0_eq

def box18976_9_gram10 : Tree 12 := .close 14 0x63212130612032106184608421638140321061842153814353414031
private theorem box18976_9_gram10_checked : box18976_9_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box18976_9_gram10_run (by decide +kernel)

private def box18976_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram9_right.bind (run row18976Orientation.signs 31 0x6152653232616321215065402130532054103210618460848163613260324051643150212150213032106184215381436132534150414031502121303210))).map Grid.toRows)
private def box18976_9_gram11_run0 : Option (Grid 12) := box18976_9_gram11_run0Rows.map Grid.ofRows
private theorem box18976_9_gram11_run0_eq : (box18976_9_gram9_right.bind (run row18976Orientation.signs 31 0x6152653232616321215065402130532054103210618460848163613260324051643150212150213032106184215381436132534150414031502121303210)) = box18976_9_gram11_run0 := by decide +kernel

private theorem box18976_9_gram11_run : box18976_9_gram9_right.bind (run row18976Orientation.signs 31 0x6152653232616321215065402130532054103210618460848163613260324051643150212150213032106184215381436132534150414031502121303210) = box18976_9_gram11_run0 :=
  box18976_9_gram11_run0_eq

def box18976_9_gram11 : Tree 12 := .close 31 0x6152653232616321215065402130532054103210618460848163613260324051643150212150213032106184215381436132534150414031502121303210
private theorem box18976_9_gram11_checked : box18976_9_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box18976_9_gram11_run (by decide +kernel)

def box18976_9_gram9 : Tree 12 := .split 7 0x2153612032106084645321535341 3 4 (175208714134259) box18976_9_gram10 box18976_9_gram11
private theorem box18976_9_gram9_checked : box18976_9_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box18976_9_gram9_run box18976_9_gram9_left_eq box18976_9_gram9_right_eq box18976_9_gram10_checked box18976_9_gram11_checked

def box18976_9_gram5 : Tree 12 := .split 2 0x81404031 4 5 (72287998934570) box18976_9_gram6 box18976_9_gram9
private theorem box18976_9_gram5_checked : box18976_9_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_9_gram5_run box18976_9_gram5_left_eq box18976_9_gram5_right_eq box18976_9_gram6_checked box18976_9_gram9_checked

def box18976_9_gram1 : Tree 12 := .split 16 0x3210215365326032213032102153213032102153213032102153435121303210 3 4 (142935186060677) box18976_9_gram2 box18976_9_gram5
private theorem box18976_9_gram1_checked : box18976_9_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_9_gram1_run box18976_9_gram1_left_eq box18976_9_gram1_right_eq box18976_9_gram2_checked box18976_9_gram5_checked

private def box18976_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram0_right.bind (run row18976Orientation.signs 17 0x32102153213032104253215350212130321021532130321043852153425121303210))).map Grid.toRows)
private def box18976_9_gram12_run0 : Option (Grid 12) := box18976_9_gram12_run0Rows.map Grid.ofRows
private theorem box18976_9_gram12_run0_eq : (box18976_9_gram0_right.bind (run row18976Orientation.signs 17 0x32102153213032104253215350212130321021532130321043852153425121303210)) = box18976_9_gram12_run0 := by decide +kernel

private theorem box18976_9_gram12_run : box18976_9_gram0_right.bind (run row18976Orientation.signs 17 0x32102153213032104253215350212130321021532130321043852153425121303210) = box18976_9_gram12_run0 :=
  box18976_9_gram12_run0_eq

private def box18976_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram12_run0 0 0 3 4 (145010028753523) false).map Grid.toRows)
private def box18976_9_gram12_left : Option (Grid 12) := box18976_9_gram12_leftRows.map Grid.ofRows
private theorem box18976_9_gram12_left_eq : splitChild? row18976Orientation.signs box18976_9_gram12_run0 0 0 3 4 (145010028753523) false = box18976_9_gram12_left := by decide +kernel

private def box18976_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram12_run0 0 0 3 4 (145010028753523) true).map Grid.toRows)
private def box18976_9_gram12_right : Option (Grid 12) := box18976_9_gram12_rightRows.map Grid.ofRows
private theorem box18976_9_gram12_right_eq : splitChild? row18976Orientation.signs box18976_9_gram12_run0 0 0 3 4 (145010028753523) true = box18976_9_gram12_right := by decide +kernel

private def box18976_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram12_left.bind (run row18976Orientation.signs 1 0x8143))).map Grid.toRows)
private def box18976_9_gram13_run0 : Option (Grid 12) := box18976_9_gram13_run0Rows.map Grid.ofRows
private theorem box18976_9_gram13_run0_eq : (box18976_9_gram12_left.bind (run row18976Orientation.signs 1 0x8143)) = box18976_9_gram13_run0 := by decide +kernel

private theorem box18976_9_gram13_run : box18976_9_gram12_left.bind (run row18976Orientation.signs 1 0x8143) = box18976_9_gram13_run0 :=
  box18976_9_gram13_run0_eq

private def box18976_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram13_run0 0 0 4 5 (153875398321045) false).map Grid.toRows)
private def box18976_9_gram13_left : Option (Grid 12) := box18976_9_gram13_leftRows.map Grid.ofRows
private theorem box18976_9_gram13_left_eq : splitChild? row18976Orientation.signs box18976_9_gram13_run0 0 0 4 5 (153875398321045) false = box18976_9_gram13_left := by decide +kernel

private def box18976_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram13_run0 0 0 4 5 (153875398321045) true).map Grid.toRows)
private def box18976_9_gram13_right : Option (Grid 12) := box18976_9_gram13_rightRows.map Grid.ofRows
private theorem box18976_9_gram13_right_eq : splitChild? row18976Orientation.signs box18976_9_gram13_run0 0 0 4 5 (153875398321045) true = box18976_9_gram13_right := by decide +kernel

private def box18976_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram13_left.bind (run row18976Orientation.signs 16 0x2153613221306120321061846084b25481546453425321536532603240515341))).map Grid.toRows)
private def box18976_9_gram14_run0 : Option (Grid 12) := box18976_9_gram14_run0Rows.map Grid.ofRows
private theorem box18976_9_gram14_run0_eq : (box18976_9_gram13_left.bind (run row18976Orientation.signs 16 0x2153613221306120321061846084b25481546453425321536532603240515341)) = box18976_9_gram14_run0 := by decide +kernel

private theorem box18976_9_gram14_run : box18976_9_gram13_left.bind (run row18976Orientation.signs 16 0x2153613221306120321061846084b25481546453425321536532603240515341) = box18976_9_gram14_run0 :=
  box18976_9_gram14_run0_eq

private def box18976_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram14_run0 0 0 3 4 (113773922026364) false).map Grid.toRows)
private def box18976_9_gram14_left : Option (Grid 12) := box18976_9_gram14_leftRows.map Grid.ofRows
private theorem box18976_9_gram14_left_eq : splitChild? row18976Orientation.signs box18976_9_gram14_run0 0 0 3 4 (113773922026364) false = box18976_9_gram14_left := by decide +kernel

private def box18976_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_9_gram14_run0 0 0 3 4 (113773922026364) true).map Grid.toRows)
private def box18976_9_gram14_right : Option (Grid 12) := box18976_9_gram14_rightRows.map Grid.ofRows
private theorem box18976_9_gram14_right_eq : splitChild? row18976Orientation.signs box18976_9_gram14_run0 0 0 3 4 (113773922026364) true = box18976_9_gram14_right := by decide +kernel

private def box18976_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram14_left.bind (run row18976Orientation.signs 32 0xa496a694a632a432643242313240213063b8a3b7b6854263ba536453b64365324231b3403240213063854263b04265328541534142314031b240324021304385426364538143b043b052b3415341423140313210))).map Grid.toRows)
private def box18976_9_gram15_run0 : Option (Grid 12) := box18976_9_gram15_run0Rows.map Grid.ofRows
private theorem box18976_9_gram15_run0_eq : (box18976_9_gram14_left.bind (run row18976Orientation.signs 32 0xa496a694a632a432643242313240213063b8a3b7b6854263ba536453b64365324231b3403240213063854263b04265328541534142314031b240324021304385426364538143b043b052b3415341423140313210)) = box18976_9_gram15_run0 := by decide +kernel

private def box18976_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram15_run0.bind (run row18976Orientation.signs 10 0xa496a694a632a432643242313240213063b8a3b7))).map Grid.toRows)
private def box18976_9_gram15_run32 : Option (Grid 12) := box18976_9_gram15_run32Rows.map Grid.ofRows
private theorem box18976_9_gram15_run32_eq : (box18976_9_gram15_run0.bind (run row18976Orientation.signs 10 0xa496a694a632a432643242313240213063b8a3b7)) = box18976_9_gram15_run32 := by decide +kernel

private theorem box18976_9_gram15_run : box18976_9_gram14_left.bind (run row18976Orientation.signs 42 0xa496a694a632a432643242313240213063b8a3b7b6854263ba536453b64365324231b3403240213063854263b04265328541534142314031b240324021304385426364538143b043b052b3415341423140313210) = box18976_9_gram15_run32 :=
  run_from_eq row18976Orientation.signs 32 10 0xa496a694a632a432643242313240213063b8a3b7b6854263ba536453b64365324231b3403240213063854263b04265328541534142314031b240324021304385426364538143b043b052b3415341423140313210 box18976_9_gram15_run0_eq (box18976_9_gram15_run32_eq)

def box18976_9_gram15 : Tree 12 := .close 42 0xa496a694a632a432643242313240213063b8a3b7b6854263ba536453b64365324231b3403240213063854263b04265328541534142314031b240324021304385426364538143b043b052b3415341423140313210
private theorem box18976_9_gram15_checked : box18976_9_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box18976_9_gram15_run (by decide +kernel)

private def box18976_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram14_right.bind (run row18976Orientation.signs 17 0x64323261423163212130612032106184608442632153814332515341643121303210))).map Grid.toRows)
private def box18976_9_gram16_run0 : Option (Grid 12) := box18976_9_gram16_run0Rows.map Grid.ofRows
private theorem box18976_9_gram16_run0_eq : (box18976_9_gram14_right.bind (run row18976Orientation.signs 17 0x64323261423163212130612032106184608442632153814332515341643121303210)) = box18976_9_gram16_run0 := by decide +kernel

private theorem box18976_9_gram16_run : box18976_9_gram14_right.bind (run row18976Orientation.signs 17 0x64323261423163212130612032106184608442632153814332515341643121303210) = box18976_9_gram16_run0 :=
  box18976_9_gram16_run0_eq

def box18976_9_gram16 : Tree 12 := .close 17 0x64323261423163212130612032106184608442632153814332515341643121303210
private theorem box18976_9_gram16_checked : box18976_9_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box18976_9_gram16_run (by decide +kernel)

def box18976_9_gram14 : Tree 12 := .split 16 0x2153613221306120321061846084b25481546453425321536532603240515341 3 4 (113773922026364) box18976_9_gram15 box18976_9_gram16
private theorem box18976_9_gram14_checked : box18976_9_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box18976_9_gram14_run box18976_9_gram14_left_eq box18976_9_gram14_right_eq box18976_9_gram15_checked box18976_9_gram16_checked

private def box18976_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram13_right.bind (run row18976Orientation.signs 8 0x43212130321042b54385548321535341))).map Grid.toRows)
private def box18976_9_gram17_run0 : Option (Grid 12) := box18976_9_gram17_run0Rows.map Grid.ofRows
private theorem box18976_9_gram17_run0_eq : (box18976_9_gram13_right.bind (run row18976Orientation.signs 8 0x43212130321042b54385548321535341)) = box18976_9_gram17_run0 := by decide +kernel

private theorem box18976_9_gram17_run : box18976_9_gram13_right.bind (run row18976Orientation.signs 8 0x43212130321042b54385548321535341) = box18976_9_gram17_run0 :=
  box18976_9_gram17_run0_eq

def box18976_9_gram17 : Tree 12 := .close 8 0x43212130321042b54385548321535341
private theorem box18976_9_gram17_checked : box18976_9_gram17.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box18976_9_gram17_run (by decide +kernel)

def box18976_9_gram13 : Tree 12 := .split 1 0x8143 4 5 (153875398321045) box18976_9_gram14 box18976_9_gram17
private theorem box18976_9_gram13_checked : box18976_9_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box18976_9_gram13_run box18976_9_gram13_left_eq box18976_9_gram13_right_eq box18976_9_gram14_checked box18976_9_gram17_checked

private def box18976_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_9_gram12_right.bind (run row18976Orientation.signs 20 0x50415031502121303210215354325341423121304310321021535432405153414253543242314031))).map Grid.toRows)
private def box18976_9_gram18_run0 : Option (Grid 12) := box18976_9_gram18_run0Rows.map Grid.ofRows
private theorem box18976_9_gram18_run0_eq : (box18976_9_gram12_right.bind (run row18976Orientation.signs 20 0x50415031502121303210215354325341423121304310321021535432405153414253543242314031)) = box18976_9_gram18_run0 := by decide +kernel

private theorem box18976_9_gram18_run : box18976_9_gram12_right.bind (run row18976Orientation.signs 20 0x50415031502121303210215354325341423121304310321021535432405153414253543242314031) = box18976_9_gram18_run0 :=
  box18976_9_gram18_run0_eq

def box18976_9_gram18 : Tree 12 := .close 20 0x50415031502121303210215354325341423121304310321021535432405153414253543242314031
private theorem box18976_9_gram18_checked : box18976_9_gram18.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box18976_9_gram18_run (by decide +kernel)

def box18976_9_gram12 : Tree 12 := .split 17 0x32102153213032104253215350212130321021532130321043852153425121303210 3 4 (145010028753523) box18976_9_gram13 box18976_9_gram18
private theorem box18976_9_gram12_checked : box18976_9_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_9_gram12_run box18976_9_gram12_left_eq box18976_9_gram12_right_eq box18976_9_gram13_checked box18976_9_gram18_checked

def box18976_9_gram0 : Tree 12 := .split 3 0x215321303210 4 5 (117001101917044) box18976_9_gram1 box18976_9_gram12
private theorem box18976_9_gram0_checked : box18976_9_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_9_start = true :=
  Tree.checkToFrom_split_eq box18976_9_gram0_run box18976_9_gram0_left_eq box18976_9_gram0_right_eq box18976_9_gram1_checked box18976_9_gram12_checked

def box18976_9 : CoherenceTree 12 := .box box18976_9_gram0

theorem box18976_9_checked : box18976_9.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18976_9_gram0)
    box18976_9_start_eq box18976_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
