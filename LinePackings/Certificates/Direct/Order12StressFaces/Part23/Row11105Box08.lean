module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11105_8_start : Option (Grid 12) := box11105_8_startRows.map Grid.ofRows
private theorem box11105_8_start_eq : (some (angleStart row11105Pattern row11105Cuts (206743370393976, 207112806300908))) = box11105_8_start := by decide +kernel

private def box11105_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_start.bind (run row11105Orientation.signs 12 0xb3a72140a3b7b3a74021214095baa3b7b3a797a472a4a674))).map Grid.toRows)
private def box11105_8_gram0_run0 : Option (Grid 12) := box11105_8_gram0_run0Rows.map Grid.ofRows
private theorem box11105_8_gram0_run0_eq : (box11105_8_start.bind (run row11105Orientation.signs 12 0xb3a72140a3b7b3a74021214095baa3b7b3a797a472a4a674)) = box11105_8_gram0_run0 := by decide +kernel

private theorem box11105_8_gram0_run : box11105_8_start.bind (run row11105Orientation.signs 12 0xb3a72140a3b7b3a74021214095baa3b7b3a797a472a4a674) = box11105_8_gram0_run0 :=
  box11105_8_gram0_run0_eq

private def box11105_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram0_run0 0 0 4 5 (116833522949415) false).map Grid.toRows)
private def box11105_8_gram0_left : Option (Grid 12) := box11105_8_gram0_leftRows.map Grid.ofRows
private theorem box11105_8_gram0_left_eq : splitChild? row11105Orientation.signs box11105_8_gram0_run0 0 0 4 5 (116833522949415) false = box11105_8_gram0_left := by decide +kernel

private def box11105_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram0_run0 0 0 4 5 (116833522949415) true).map Grid.toRows)
private def box11105_8_gram0_right : Option (Grid 12) := box11105_8_gram0_rightRows.map Grid.ofRows
private theorem box11105_8_gram0_right_eq : splitChild? row11105Orientation.signs box11105_8_gram0_run0 0 0 4 5 (116833522949415) true = box11105_8_gram0_right := by decide +kernel

private def box11105_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_8_gram1_run0 : Option (Grid 12) := box11105_8_gram1_run0Rows.map Grid.ofRows
private theorem box11105_8_gram1_run0_eq : (box11105_8_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_8_gram1_run0 := by decide +kernel

private theorem box11105_8_gram1_run : box11105_8_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_8_gram1_run0 :=
  box11105_8_gram1_run0_eq

private def box11105_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram1_run0 0 0 6 10 (-114499497533975) false).map Grid.toRows)
private def box11105_8_gram1_left : Option (Grid 12) := box11105_8_gram1_leftRows.map Grid.ofRows
private theorem box11105_8_gram1_left_eq : splitChild? row11105Orientation.signs box11105_8_gram1_run0 0 0 6 10 (-114499497533975) false = box11105_8_gram1_left := by decide +kernel

private def box11105_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram1_run0 0 0 6 10 (-114499497533975) true).map Grid.toRows)
private def box11105_8_gram1_right : Option (Grid 12) := box11105_8_gram1_rightRows.map Grid.ofRows
private theorem box11105_8_gram1_right_eq : splitChild? row11105Orientation.signs box11105_8_gram1_run0 0 0 6 10 (-114499497533975) true = box11105_8_gram1_right := by decide +kernel

private def box11105_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_8_gram2_run0 : Option (Grid 12) := box11105_8_gram2_run0Rows.map Grid.ofRows
private theorem box11105_8_gram2_run0_eq : (box11105_8_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_8_gram2_run0 := by decide +kernel

private theorem box11105_8_gram2_run : box11105_8_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_8_gram2_run0 :=
  box11105_8_gram2_run0_eq

def box11105_8_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_8_gram2_checked : box11105_8_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_8_gram2_run (by decide +kernel)

private def box11105_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6))).map Grid.toRows)
private def box11105_8_gram3_run0 : Option (Grid 12) := box11105_8_gram3_run0Rows.map Grid.ofRows
private theorem box11105_8_gram3_run0_eq : (box11105_8_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6)) = box11105_8_gram3_run0 := by decide +kernel

private theorem box11105_8_gram3_run : box11105_8_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6) = box11105_8_gram3_run0 :=
  box11105_8_gram3_run0_eq

private def box11105_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram3_run0 0 0 4 5 (71693881273668) false).map Grid.toRows)
private def box11105_8_gram3_left : Option (Grid 12) := box11105_8_gram3_leftRows.map Grid.ofRows
private theorem box11105_8_gram3_left_eq : splitChild? row11105Orientation.signs box11105_8_gram3_run0 0 0 4 5 (71693881273668) false = box11105_8_gram3_left := by decide +kernel

private def box11105_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram3_run0 0 0 4 5 (71693881273668) true).map Grid.toRows)
private def box11105_8_gram3_right : Option (Grid 12) := box11105_8_gram3_rightRows.map Grid.ofRows
private theorem box11105_8_gram3_right_eq : splitChild? row11105Orientation.signs box11105_8_gram3_run0 0 0 4 5 (71693881273668) true = box11105_8_gram3_right := by decide +kernel

private def box11105_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram3_left.bind (run row11105Orientation.signs 2 0x72b6b254))).map Grid.toRows)
private def box11105_8_gram4_run0 : Option (Grid 12) := box11105_8_gram4_run0Rows.map Grid.ofRows
private theorem box11105_8_gram4_run0_eq : (box11105_8_gram3_left.bind (run row11105Orientation.signs 2 0x72b6b254)) = box11105_8_gram4_run0 := by decide +kernel

private theorem box11105_8_gram4_run : box11105_8_gram3_left.bind (run row11105Orientation.signs 2 0x72b6b254) = box11105_8_gram4_run0 :=
  box11105_8_gram4_run0_eq

private def box11105_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram4_run0 0 0 6 10 (-83204732289418) false).map Grid.toRows)
private def box11105_8_gram4_left : Option (Grid 12) := box11105_8_gram4_leftRows.map Grid.ofRows
private theorem box11105_8_gram4_left_eq : splitChild? row11105Orientation.signs box11105_8_gram4_run0 0 0 6 10 (-83204732289418) false = box11105_8_gram4_left := by decide +kernel

private def box11105_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram4_run0 0 0 6 10 (-83204732289418) true).map Grid.toRows)
private def box11105_8_gram4_right : Option (Grid 12) := box11105_8_gram4_rightRows.map Grid.ofRows
private theorem box11105_8_gram4_right_eq : splitChild? row11105Orientation.signs box11105_8_gram4_run0 0 0 6 10 (-83204732289418) true = box11105_8_gram4_right := by decide +kernel

private def box11105_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram4_left.bind (run row11105Orientation.signs 12 0x213032102176725472a675a497ba76ba74bab4a695a4a964))).map Grid.toRows)
private def box11105_8_gram5_run0 : Option (Grid 12) := box11105_8_gram5_run0Rows.map Grid.ofRows
private theorem box11105_8_gram5_run0_eq : (box11105_8_gram4_left.bind (run row11105Orientation.signs 12 0x213032102176725472a675a497ba76ba74bab4a695a4a964)) = box11105_8_gram5_run0 := by decide +kernel

private theorem box11105_8_gram5_run : box11105_8_gram4_left.bind (run row11105Orientation.signs 12 0x213032102176725472a675a497ba76ba74bab4a695a4a964) = box11105_8_gram5_run0 :=
  box11105_8_gram5_run0_eq

private def box11105_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram5_run0 0 0 4 5 (49124060435795) false).map Grid.toRows)
private def box11105_8_gram5_left : Option (Grid 12) := box11105_8_gram5_leftRows.map Grid.ofRows
private theorem box11105_8_gram5_left_eq : splitChild? row11105Orientation.signs box11105_8_gram5_run0 0 0 4 5 (49124060435795) false = box11105_8_gram5_left := by decide +kernel

private def box11105_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram5_run0 0 0 4 5 (49124060435795) true).map Grid.toRows)
private def box11105_8_gram5_right : Option (Grid 12) := box11105_8_gram5_rightRows.map Grid.ofRows
private theorem box11105_8_gram5_right_eq : splitChild? row11105Orientation.signs box11105_8_gram5_run0 0 0 4 5 (49124060435795) true = box11105_8_gram5_right := by decide +kernel

private def box11105_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram5_left.bind (run row11105Orientation.signs 21 0x5432432121303210539893a6a3764276217672546372713272612130321074ba42762176b4a595a47254))).map Grid.toRows)
private def box11105_8_gram6_run0 : Option (Grid 12) := box11105_8_gram6_run0Rows.map Grid.ofRows
private theorem box11105_8_gram6_run0_eq : (box11105_8_gram5_left.bind (run row11105Orientation.signs 21 0x5432432121303210539893a6a3764276217672546372713272612130321074ba42762176b4a595a47254)) = box11105_8_gram6_run0 := by decide +kernel

private theorem box11105_8_gram6_run : box11105_8_gram5_left.bind (run row11105Orientation.signs 21 0x5432432121303210539893a6a3764276217672546372713272612130321074ba42762176b4a595a47254) = box11105_8_gram6_run0 :=
  box11105_8_gram6_run0_eq

def box11105_8_gram6 : Tree 12 := .close 21 0x5432432121303210539893a6a3764276217672546372713272612130321074ba42762176b4a595a47254
private theorem box11105_8_gram6_checked : box11105_8_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11105_8_gram6_run (by decide +kernel)

private def box11105_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram5_right.bind (run row11105Orientation.signs 32 0x64979783875375425342726143212130321093ba5398a3b7b3a7427621767254a3722130321093bab3a9b3a74276a372754272617241213032102176a2547254))).map Grid.toRows)
private def box11105_8_gram7_run0 : Option (Grid 12) := box11105_8_gram7_run0Rows.map Grid.ofRows
private theorem box11105_8_gram7_run0_eq : (box11105_8_gram5_right.bind (run row11105Orientation.signs 32 0x64979783875375425342726143212130321093ba5398a3b7b3a7427621767254a3722130321093bab3a9b3a74276a372754272617241213032102176a2547254)) = box11105_8_gram7_run0 := by decide +kernel

private theorem box11105_8_gram7_run : box11105_8_gram5_right.bind (run row11105Orientation.signs 32 0x64979783875375425342726143212130321093ba5398a3b7b3a7427621767254a3722130321093bab3a9b3a74276a372754272617241213032102176a2547254) = box11105_8_gram7_run0 :=
  box11105_8_gram7_run0_eq

def box11105_8_gram7 : Tree 12 := .close 32 0x64979783875375425342726143212130321093ba5398a3b7b3a7427621767254a3722130321093bab3a9b3a74276a372754272617241213032102176a2547254
private theorem box11105_8_gram7_checked : box11105_8_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11105_8_gram7_run (by decide +kernel)

def box11105_8_gram5 : Tree 12 := .split 12 0x213032102176725472a675a497ba76ba74bab4a695a4a964 4 5 (49124060435795) box11105_8_gram6 box11105_8_gram7
private theorem box11105_8_gram5_checked : box11105_8_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11105_8_gram5_run box11105_8_gram5_left_eq box11105_8_gram5_right_eq box11105_8_gram6_checked box11105_8_gram7_checked

private def box11105_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram4_right.bind (run row11105Orientation.signs 19 0x2130321097ba76ba74bab4a6a674a9642130321074bab4a62176a674725474bab4a675a476a4))).map Grid.toRows)
private def box11105_8_gram8_run0 : Option (Grid 12) := box11105_8_gram8_run0Rows.map Grid.ofRows
private theorem box11105_8_gram8_run0_eq : (box11105_8_gram4_right.bind (run row11105Orientation.signs 19 0x2130321097ba76ba74bab4a6a674a9642130321074bab4a62176a674725474bab4a675a476a4)) = box11105_8_gram8_run0 := by decide +kernel

private theorem box11105_8_gram8_run : box11105_8_gram4_right.bind (run row11105Orientation.signs 19 0x2130321097ba76ba74bab4a6a674a9642130321074bab4a62176a674725474bab4a675a476a4) = box11105_8_gram8_run0 :=
  box11105_8_gram8_run0_eq

private def box11105_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram8_run0 0 0 4 5 (49124060435795) false).map Grid.toRows)
private def box11105_8_gram8_left : Option (Grid 12) := box11105_8_gram8_leftRows.map Grid.ofRows
private theorem box11105_8_gram8_left_eq : splitChild? row11105Orientation.signs box11105_8_gram8_run0 0 0 4 5 (49124060435795) false = box11105_8_gram8_left := by decide +kernel

private def box11105_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram8_run0 0 0 4 5 (49124060435795) true).map Grid.toRows)
private def box11105_8_gram8_right : Option (Grid 12) := box11105_8_gram8_rightRows.map Grid.ofRows
private theorem box11105_8_gram8_right_eq : splitChild? row11105Orientation.signs box11105_8_gram8_run0 0 0 4 5 (49124060435795) true = box11105_8_gram8_right := by decide +kernel

private def box11105_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram8_left.bind (run row11105Orientation.signs 20 0x1053514353425142504240314321539893a6a3764276637243727261724121303210217695a47254))).map Grid.toRows)
private def box11105_8_gram9_run0 : Option (Grid 12) := box11105_8_gram9_run0Rows.map Grid.ofRows
private theorem box11105_8_gram9_run0_eq : (box11105_8_gram8_left.bind (run row11105Orientation.signs 20 0x1053514353425142504240314321539893a6a3764276637243727261724121303210217695a47254)) = box11105_8_gram9_run0 := by decide +kernel

private theorem box11105_8_gram9_run : box11105_8_gram8_left.bind (run row11105Orientation.signs 20 0x1053514353425142504240314321539893a6a3764276637243727261724121303210217695a47254) = box11105_8_gram9_run0 :=
  box11105_8_gram9_run0_eq

def box11105_8_gram9 : Tree 12 := .close 20 0x1053514353425142504240314321539893a6a3764276637243727261724121303210217695a47254
private theorem box11105_8_gram9_checked : box11105_8_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box11105_8_gram9_run (by decide +kernel)

private def box11105_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram8_right.bind (run row11105Orientation.signs 32 0x42878496869472848674825484937293937243729732726143212130321093bab3a772a6427621767254a3727542726172412130321092a6217675a4a2547254))).map Grid.toRows)
private def box11105_8_gram10_run0 : Option (Grid 12) := box11105_8_gram10_run0Rows.map Grid.ofRows
private theorem box11105_8_gram10_run0_eq : (box11105_8_gram8_right.bind (run row11105Orientation.signs 32 0x42878496869472848674825484937293937243729732726143212130321093bab3a772a6427621767254a3727542726172412130321092a6217675a4a2547254)) = box11105_8_gram10_run0 := by decide +kernel

private theorem box11105_8_gram10_run : box11105_8_gram8_right.bind (run row11105Orientation.signs 32 0x42878496869472848674825484937293937243729732726143212130321093bab3a772a6427621767254a3727542726172412130321092a6217675a4a2547254) = box11105_8_gram10_run0 :=
  box11105_8_gram10_run0_eq

def box11105_8_gram10 : Tree 12 := .close 32 0x42878496869472848674825484937293937243729732726143212130321093bab3a772a6427621767254a3727542726172412130321092a6217675a4a2547254
private theorem box11105_8_gram10_checked : box11105_8_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box11105_8_gram10_run (by decide +kernel)

def box11105_8_gram8 : Tree 12 := .split 19 0x2130321097ba76ba74bab4a6a674a9642130321074bab4a62176a674725474bab4a675a476a4 4 5 (49124060435795) box11105_8_gram9 box11105_8_gram10
private theorem box11105_8_gram8_checked : box11105_8_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11105_8_gram8_run box11105_8_gram8_left_eq box11105_8_gram8_right_eq box11105_8_gram9_checked box11105_8_gram10_checked

def box11105_8_gram4 : Tree 12 := .split 2 0x72b6b254 6 10 (-83204732289418) box11105_8_gram5 box11105_8_gram8
private theorem box11105_8_gram4_checked : box11105_8_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_8_gram4_run box11105_8_gram4_left_eq box11105_8_gram4_right_eq box11105_8_gram5_checked box11105_8_gram8_checked

private def box11105_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram3_right.bind (run row11105Orientation.signs 2 0xa2548254))).map Grid.toRows)
private def box11105_8_gram11_run0 : Option (Grid 12) := box11105_8_gram11_run0Rows.map Grid.ofRows
private theorem box11105_8_gram11_run0_eq : (box11105_8_gram3_right.bind (run row11105Orientation.signs 2 0xa2548254)) = box11105_8_gram11_run0 := by decide +kernel

private theorem box11105_8_gram11_run : box11105_8_gram3_right.bind (run row11105Orientation.signs 2 0xa2548254) = box11105_8_gram11_run0 :=
  box11105_8_gram11_run0_eq

private def box11105_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram11_run0 0 0 6 10 (-83204732289418) false).map Grid.toRows)
private def box11105_8_gram11_left : Option (Grid 12) := box11105_8_gram11_leftRows.map Grid.ofRows
private theorem box11105_8_gram11_left_eq : splitChild? row11105Orientation.signs box11105_8_gram11_run0 0 0 6 10 (-83204732289418) false = box11105_8_gram11_left := by decide +kernel

private def box11105_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram11_run0 0 0 6 10 (-83204732289418) true).map Grid.toRows)
private def box11105_8_gram11_right : Option (Grid 12) := box11105_8_gram11_rightRows.map Grid.ofRows
private theorem box11105_8_gram11_right_eq : splitChild? row11105Orientation.signs box11105_8_gram11_run0 0 0 6 10 (-83204732289418) true = box11105_8_gram11_right := by decide +kernel

private def box11105_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram11_left.bind (run row11105Orientation.signs 3 0xa17676baa964))).map Grid.toRows)
private def box11105_8_gram12_run0 : Option (Grid 12) := box11105_8_gram12_run0Rows.map Grid.ofRows
private theorem box11105_8_gram12_run0_eq : (box11105_8_gram11_left.bind (run row11105Orientation.signs 3 0xa17676baa964)) = box11105_8_gram12_run0 := by decide +kernel

private theorem box11105_8_gram12_run : box11105_8_gram11_left.bind (run row11105Orientation.signs 3 0xa17676baa964) = box11105_8_gram12_run0 :=
  box11105_8_gram12_run0_eq

private def box11105_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram12_run0 0 0 4 5 (94263702111541) false).map Grid.toRows)
private def box11105_8_gram12_left : Option (Grid 12) := box11105_8_gram12_leftRows.map Grid.ofRows
private theorem box11105_8_gram12_left_eq : splitChild? row11105Orientation.signs box11105_8_gram12_run0 0 0 4 5 (94263702111541) false = box11105_8_gram12_left := by decide +kernel

private def box11105_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram12_run0 0 0 4 5 (94263702111541) true).map Grid.toRows)
private def box11105_8_gram12_right : Option (Grid 12) := box11105_8_gram12_rightRows.map Grid.ofRows
private theorem box11105_8_gram12_right_eq : splitChild? row11105Orientation.signs box11105_8_gram12_run0 0 0 4 5 (94263702111541) true = box11105_8_gram12_right := by decide +kernel

private def box11105_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram12_left.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_8_gram13_run0 : Option (Grid 12) := box11105_8_gram13_run0Rows.map Grid.ofRows
private theorem box11105_8_gram13_run0_eq : (box11105_8_gram12_left.bind (run row11105Orientation.signs 1 0xa254)) = box11105_8_gram13_run0 := by decide +kernel

private theorem box11105_8_gram13_run : box11105_8_gram12_left.bind (run row11105Orientation.signs 1 0xa254) = box11105_8_gram13_run0 :=
  box11105_8_gram13_run0_eq

private def box11105_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram13_run0 0 0 6 10 (-98852114911697) false).map Grid.toRows)
private def box11105_8_gram13_left : Option (Grid 12) := box11105_8_gram13_leftRows.map Grid.ofRows
private theorem box11105_8_gram13_left_eq : splitChild? row11105Orientation.signs box11105_8_gram13_run0 0 0 6 10 (-98852114911697) false = box11105_8_gram13_left := by decide +kernel

private def box11105_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram13_run0 0 0 6 10 (-98852114911697) true).map Grid.toRows)
private def box11105_8_gram13_right : Option (Grid 12) := box11105_8_gram13_rightRows.map Grid.ofRows
private theorem box11105_8_gram13_right_eq : splitChild? row11105Orientation.signs box11105_8_gram13_run0 0 0 6 10 (-98852114911697) true = box11105_8_gram13_right := by decide +kernel

private def box11105_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram13_left.bind (run row11105Orientation.signs 22 0x516251422130321042b6217665a451a4b254725476baa6b772b642b6a17675a46174b25476ba74bab4a6b2a6))).map Grid.toRows)
private def box11105_8_gram14_run0 : Option (Grid 12) := box11105_8_gram14_run0Rows.map Grid.ofRows
private theorem box11105_8_gram14_run0_eq : (box11105_8_gram13_left.bind (run row11105Orientation.signs 22 0x516251422130321042b6217665a451a4b254725476baa6b772b642b6a17675a46174b25476ba74bab4a6b2a6)) = box11105_8_gram14_run0 := by decide +kernel

private theorem box11105_8_gram14_run : box11105_8_gram13_left.bind (run row11105Orientation.signs 22 0x516251422130321042b6217665a451a4b254725476baa6b772b642b6a17675a46174b25476ba74bab4a6b2a6) = box11105_8_gram14_run0 :=
  box11105_8_gram14_run0_eq

def box11105_8_gram14 : Tree 12 := .close 22 0x516251422130321042b6217665a451a4b254725476baa6b772b642b6a17675a46174b25476ba74bab4a6b2a6
private theorem box11105_8_gram14_checked : box11105_8_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box11105_8_gram14_run (by decide +kernel)

private def box11105_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram13_right.bind (run row11105Orientation.signs 25 0x94767694978393a2a372874272612130321042b621b6b2a672a67296b1a4617497ba76ba74ba84a9b2a9b4a692a6a176a964))).map Grid.toRows)
private def box11105_8_gram15_run0 : Option (Grid 12) := box11105_8_gram15_run0Rows.map Grid.ofRows
private theorem box11105_8_gram15_run0_eq : (box11105_8_gram13_right.bind (run row11105Orientation.signs 25 0x94767694978393a2a372874272612130321042b621b6b2a672a67296b1a4617497ba76ba74ba84a9b2a9b4a692a6a176a964)) = box11105_8_gram15_run0 := by decide +kernel

private theorem box11105_8_gram15_run : box11105_8_gram13_right.bind (run row11105Orientation.signs 25 0x94767694978393a2a372874272612130321042b621b6b2a672a67296b1a4617497ba76ba74ba84a9b2a9b4a692a6a176a964) = box11105_8_gram15_run0 :=
  box11105_8_gram15_run0_eq

def box11105_8_gram15 : Tree 12 := .close 25 0x94767694978393a2a372874272612130321042b621b6b2a672a67296b1a4617497ba76ba74ba84a9b2a9b4a692a6a176a964
private theorem box11105_8_gram15_checked : box11105_8_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box11105_8_gram15_run (by decide +kernel)

def box11105_8_gram13 : Tree 12 := .split 1 0xa254 6 10 (-98852114911697) box11105_8_gram14 box11105_8_gram15
private theorem box11105_8_gram13_checked : box11105_8_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box11105_8_gram13_run box11105_8_gram13_left_eq box11105_8_gram13_right_eq box11105_8_gram14_checked box11105_8_gram15_checked

private def box11105_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram12_right.bind (run row11105Orientation.signs 12 0x8671876193b586548152534195a465a451a4869482548452))).map Grid.toRows)
private def box11105_8_gram16_run0 : Option (Grid 12) := box11105_8_gram16_run0Rows.map Grid.ofRows
private theorem box11105_8_gram16_run0_eq : (box11105_8_gram12_right.bind (run row11105Orientation.signs 12 0x8671876193b586548152534195a465a451a4869482548452)) = box11105_8_gram16_run0 := by decide +kernel

private theorem box11105_8_gram16_run : box11105_8_gram12_right.bind (run row11105Orientation.signs 12 0x8671876193b586548152534195a465a451a4869482548452) = box11105_8_gram16_run0 :=
  box11105_8_gram16_run0_eq

private def box11105_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram16_run0 0 0 6 10 (-98852114911697) false).map Grid.toRows)
private def box11105_8_gram16_left : Option (Grid 12) := box11105_8_gram16_leftRows.map Grid.ofRows
private theorem box11105_8_gram16_left_eq : splitChild? row11105Orientation.signs box11105_8_gram16_run0 0 0 6 10 (-98852114911697) false = box11105_8_gram16_left := by decide +kernel

private def box11105_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram16_run0 0 0 6 10 (-98852114911697) true).map Grid.toRows)
private def box11105_8_gram16_right : Option (Grid 12) := box11105_8_gram16_rightRows.map Grid.ofRows
private theorem box11105_8_gram16_right_eq : splitChild? row11105Orientation.signs box11105_8_gram16_run0 0 0 6 10 (-98852114911697) true = box11105_8_gram16_right := by decide +kernel

private def box11105_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram16_left.bind (run row11105Orientation.signs 10 0x9783876197ba76ba93baa3b7b9a6b39595a4a964))).map Grid.toRows)
private def box11105_8_gram17_run0 : Option (Grid 12) := box11105_8_gram17_run0Rows.map Grid.ofRows
private theorem box11105_8_gram17_run0_eq : (box11105_8_gram16_left.bind (run row11105Orientation.signs 10 0x9783876197ba76ba93baa3b7b9a6b39595a4a964)) = box11105_8_gram17_run0 := by decide +kernel

private theorem box11105_8_gram17_run : box11105_8_gram16_left.bind (run row11105Orientation.signs 10 0x9783876197ba76ba93baa3b7b9a6b39595a4a964) = box11105_8_gram17_run0 :=
  box11105_8_gram17_run0_eq

def box11105_8_gram17 : Tree 12 := .close 10 0x9783876197ba76ba93baa3b7b9a6b39595a4a964
private theorem box11105_8_gram17_checked : box11105_8_gram17.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box11105_8_gram17_run (by decide +kernel)

private def box11105_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram16_right.bind (run row11105Orientation.signs 15 0x64979783876197ba76ba74ba93bab3a9a3b7b9a6b4a693b5b39595a4a964))).map Grid.toRows)
private def box11105_8_gram18_run0 : Option (Grid 12) := box11105_8_gram18_run0Rows.map Grid.ofRows
private theorem box11105_8_gram18_run0_eq : (box11105_8_gram16_right.bind (run row11105Orientation.signs 15 0x64979783876197ba76ba74ba93bab3a9a3b7b9a6b4a693b5b39595a4a964)) = box11105_8_gram18_run0 := by decide +kernel

private theorem box11105_8_gram18_run : box11105_8_gram16_right.bind (run row11105Orientation.signs 15 0x64979783876197ba76ba74ba93bab3a9a3b7b9a6b4a693b5b39595a4a964) = box11105_8_gram18_run0 :=
  box11105_8_gram18_run0_eq

def box11105_8_gram18 : Tree 12 := .close 15 0x64979783876197ba76ba74ba93bab3a9a3b7b9a6b4a693b5b39595a4a964
private theorem box11105_8_gram18_checked : box11105_8_gram18.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box11105_8_gram18_run (by decide +kernel)

def box11105_8_gram16 : Tree 12 := .split 12 0x8671876193b586548152534195a465a451a4869482548452 6 10 (-98852114911697) box11105_8_gram17 box11105_8_gram18
private theorem box11105_8_gram16_checked : box11105_8_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box11105_8_gram16_run box11105_8_gram16_left_eq box11105_8_gram16_right_eq box11105_8_gram17_checked box11105_8_gram18_checked

def box11105_8_gram12 : Tree 12 := .split 3 0xa17676baa964 4 5 (94263702111541) box11105_8_gram13 box11105_8_gram16
private theorem box11105_8_gram12_checked : box11105_8_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box11105_8_gram12_run box11105_8_gram12_left_eq box11105_8_gram12_right_eq box11105_8_gram13_checked box11105_8_gram16_checked

private def box11105_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram11_right.bind (run row11105Orientation.signs 13 0x75a997ba75a4a964976476ba74bab4a672a575a4a67474bab4a6))).map Grid.toRows)
private def box11105_8_gram19_run0 : Option (Grid 12) := box11105_8_gram19_run0Rows.map Grid.ofRows
private theorem box11105_8_gram19_run0_eq : (box11105_8_gram11_right.bind (run row11105Orientation.signs 13 0x75a997ba75a4a964976476ba74bab4a672a575a4a67474bab4a6)) = box11105_8_gram19_run0 := by decide +kernel

private theorem box11105_8_gram19_run : box11105_8_gram11_right.bind (run row11105Orientation.signs 13 0x75a997ba75a4a964976476ba74bab4a672a575a4a67474bab4a6) = box11105_8_gram19_run0 :=
  box11105_8_gram19_run0_eq

private def box11105_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram19_run0 0 0 4 5 (94263702111541) false).map Grid.toRows)
private def box11105_8_gram19_left : Option (Grid 12) := box11105_8_gram19_leftRows.map Grid.ofRows
private theorem box11105_8_gram19_left_eq : splitChild? row11105Orientation.signs box11105_8_gram19_run0 0 0 4 5 (94263702111541) false = box11105_8_gram19_left := by decide +kernel

private def box11105_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_8_gram19_run0 0 0 4 5 (94263702111541) true).map Grid.toRows)
private def box11105_8_gram19_right : Option (Grid 12) := box11105_8_gram19_rightRows.map Grid.ofRows
private theorem box11105_8_gram19_right_eq : splitChild? row11105Orientation.signs box11105_8_gram19_run0 0 0 4 5 (94263702111541) true = box11105_8_gram19_right := by decide +kernel

private def box11105_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram19_left.bind (run row11105Orientation.signs 14 0x87a3a8938793a3729372726172412130321092a672a62176a2547254))).map Grid.toRows)
private def box11105_8_gram20_run0 : Option (Grid 12) := box11105_8_gram20_run0Rows.map Grid.ofRows
private theorem box11105_8_gram20_run0_eq : (box11105_8_gram19_left.bind (run row11105Orientation.signs 14 0x87a3a8938793a3729372726172412130321092a672a62176a2547254)) = box11105_8_gram20_run0 := by decide +kernel

private theorem box11105_8_gram20_run : box11105_8_gram19_left.bind (run row11105Orientation.signs 14 0x87a3a8938793a3729372726172412130321092a672a62176a2547254) = box11105_8_gram20_run0 :=
  box11105_8_gram20_run0_eq

def box11105_8_gram20 : Tree 12 := .close 14 0x87a3a8938793a3729372726172412130321092a672a62176a2547254
private theorem box11105_8_gram20_checked : box11105_8_gram20.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box11105_8_gram20_run (by decide +kernel)

private def box11105_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram19_right.bind (run row11105Orientation.signs 15 0x9573957293729542726172412130321092a672a6217672a575a4a2545342))).map Grid.toRows)
private def box11105_8_gram21_run0 : Option (Grid 12) := box11105_8_gram21_run0Rows.map Grid.ofRows
private theorem box11105_8_gram21_run0_eq : (box11105_8_gram19_right.bind (run row11105Orientation.signs 15 0x9573957293729542726172412130321092a672a6217672a575a4a2545342)) = box11105_8_gram21_run0 := by decide +kernel

private theorem box11105_8_gram21_run : box11105_8_gram19_right.bind (run row11105Orientation.signs 15 0x9573957293729542726172412130321092a672a6217672a575a4a2545342) = box11105_8_gram21_run0 :=
  box11105_8_gram21_run0_eq

def box11105_8_gram21 : Tree 12 := .close 15 0x9573957293729542726172412130321092a672a6217672a575a4a2545342
private theorem box11105_8_gram21_checked : box11105_8_gram21.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box11105_8_gram21_run (by decide +kernel)

def box11105_8_gram19 : Tree 12 := .split 13 0x75a997ba75a4a964976476ba74bab4a672a575a4a67474bab4a6 4 5 (94263702111541) box11105_8_gram20 box11105_8_gram21
private theorem box11105_8_gram19_checked : box11105_8_gram19.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box11105_8_gram19_run box11105_8_gram19_left_eq box11105_8_gram19_right_eq box11105_8_gram20_checked box11105_8_gram21_checked

def box11105_8_gram11 : Tree 12 := .split 2 0xa2548254 6 10 (-83204732289418) box11105_8_gram12 box11105_8_gram19
private theorem box11105_8_gram11_checked : box11105_8_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_8_gram11_run box11105_8_gram11_left_eq box11105_8_gram11_right_eq box11105_8_gram12_checked box11105_8_gram19_checked

def box11105_8_gram3 : Tree 12 := .split 1 0xb4a6 4 5 (71693881273668) box11105_8_gram4 box11105_8_gram11
private theorem box11105_8_gram3_checked : box11105_8_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_8_gram3_run box11105_8_gram3_left_eq box11105_8_gram3_right_eq box11105_8_gram4_checked box11105_8_gram11_checked

def box11105_8_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-114499497533975) box11105_8_gram2 box11105_8_gram3
private theorem box11105_8_gram1_checked : box11105_8_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_8_gram1_run box11105_8_gram1_left_eq box11105_8_gram1_right_eq box11105_8_gram2_checked box11105_8_gram3_checked

private def box11105_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_8_gram0_right.bind (run row11105Orientation.signs 19 0xba979783874272412130321097ba93b5b3959542213032109264726421648452534242a58254))).map Grid.toRows)
private def box11105_8_gram22_run0 : Option (Grid 12) := box11105_8_gram22_run0Rows.map Grid.ofRows
private theorem box11105_8_gram22_run0_eq : (box11105_8_gram0_right.bind (run row11105Orientation.signs 19 0xba979783874272412130321097ba93b5b3959542213032109264726421648452534242a58254)) = box11105_8_gram22_run0 := by decide +kernel

private theorem box11105_8_gram22_run : box11105_8_gram0_right.bind (run row11105Orientation.signs 19 0xba979783874272412130321097ba93b5b3959542213032109264726421648452534242a58254) = box11105_8_gram22_run0 :=
  box11105_8_gram22_run0_eq

def box11105_8_gram22 : Tree 12 := .close 19 0xba979783874272412130321097ba93b5b3959542213032109264726421648452534242a58254
private theorem box11105_8_gram22_checked : box11105_8_gram22.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_8_gram22_run (by decide +kernel)

def box11105_8_gram0 : Tree 12 := .split 12 0xb3a72140a3b7b3a74021214095baa3b7b3a797a472a4a674 4 5 (116833522949415) box11105_8_gram1 box11105_8_gram22
private theorem box11105_8_gram0_checked : box11105_8_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_8_start = true :=
  Tree.checkToFrom_split_eq box11105_8_gram0_run box11105_8_gram0_left_eq box11105_8_gram0_right_eq box11105_8_gram1_checked box11105_8_gram22_checked

def box11105_8 : CoherenceTree 12 := .box box11105_8_gram0

theorem box11105_8_checked : box11105_8.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11105_8_gram0)
    box11105_8_start_eq box11105_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
