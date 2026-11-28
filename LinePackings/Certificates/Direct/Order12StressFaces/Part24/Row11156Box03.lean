module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11156_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11156_3_start : Option (Grid 12) := box11156_3_startRows.map Grid.ofRows
private theorem box11156_3_start_eq : (some (angleStart row11156Pattern row11156Cuts (204896190859312, 205265626766245))) = box11156_3_start := by decide +kernel

private def box11156_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_start.bind (run row11156Orientation.signs 3 0x321087a9a042))).map Grid.toRows)
private def box11156_3_gram0_run0 : Option (Grid 12) := box11156_3_gram0_run0Rows.map Grid.ofRows
private theorem box11156_3_gram0_run0_eq : (box11156_3_start.bind (run row11156Orientation.signs 3 0x321087a9a042)) = box11156_3_gram0_run0 := by decide +kernel

private theorem box11156_3_gram0_run : box11156_3_start.bind (run row11156Orientation.signs 3 0x321087a9a042) = box11156_3_gram0_run0 :=
  box11156_3_gram0_run0_eq

private def box11156_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram0_run0 0 0 3 6 (111046945961443) false).map Grid.toRows)
private def box11156_3_gram0_left : Option (Grid 12) := box11156_3_gram0_leftRows.map Grid.ofRows
private theorem box11156_3_gram0_left_eq : splitChild? row11156Orientation.signs box11156_3_gram0_run0 0 0 3 6 (111046945961443) false = box11156_3_gram0_left := by decide +kernel

private def box11156_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram0_run0 0 0 3 6 (111046945961443) true).map Grid.toRows)
private def box11156_3_gram0_right : Option (Grid 12) := box11156_3_gram0_rightRows.map Grid.ofRows
private theorem box11156_3_gram0_right_eq : splitChild? row11156Orientation.signs box11156_3_gram0_run0 0 0 3 6 (111046945961443) true = box11156_3_gram0_right := by decide +kernel

private theorem box11156_3_gram1_run : box11156_3_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_3_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_3_gram0_left

private def box11156_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram0_left 0 0 3 4 (100172743658291) false).map Grid.toRows)
private def box11156_3_gram1_left : Option (Grid 12) := box11156_3_gram1_leftRows.map Grid.ofRows
private theorem box11156_3_gram1_left_eq : splitChild? row11156Orientation.signs box11156_3_gram0_left 0 0 3 4 (100172743658291) false = box11156_3_gram1_left := by decide +kernel

private def box11156_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram0_left 0 0 3 4 (100172743658291) true).map Grid.toRows)
private def box11156_3_gram1_right : Option (Grid 12) := box11156_3_gram1_rightRows.map Grid.ofRows
private theorem box11156_3_gram1_right_eq : splitChild? row11156Orientation.signs box11156_3_gram0_left 0 0 3 4 (100172743658291) true = box11156_3_gram1_right := by decide +kernel

private theorem box11156_3_gram2_run : box11156_3_gram1_left.bind (run row11156Orientation.signs 0 0x0) = box11156_3_gram1_left :=
  run_from_zero row11156Orientation.signs 0 box11156_3_gram1_left

private def box11156_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram1_left 0 0 3 6 (63937605559042) false).map Grid.toRows)
private def box11156_3_gram2_left : Option (Grid 12) := box11156_3_gram2_leftRows.map Grid.ofRows
private theorem box11156_3_gram2_left_eq : splitChild? row11156Orientation.signs box11156_3_gram1_left 0 0 3 6 (63937605559042) false = box11156_3_gram2_left := by decide +kernel

private def box11156_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram1_left 0 0 3 6 (63937605559042) true).map Grid.toRows)
private def box11156_3_gram2_right : Option (Grid 12) := box11156_3_gram2_rightRows.map Grid.ofRows
private theorem box11156_3_gram2_right_eq : splitChild? row11156Orientation.signs box11156_3_gram1_left 0 0 3 6 (63937605559042) true = box11156_3_gram2_right := by decide +kernel

private def box11156_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram2_left.bind (run row11156Orientation.signs 2 0x70636031))).map Grid.toRows)
private def box11156_3_gram3_run0 : Option (Grid 12) := box11156_3_gram3_run0Rows.map Grid.ofRows
private theorem box11156_3_gram3_run0_eq : (box11156_3_gram2_left.bind (run row11156Orientation.signs 2 0x70636031)) = box11156_3_gram3_run0 := by decide +kernel

private theorem box11156_3_gram3_run : box11156_3_gram2_left.bind (run row11156Orientation.signs 2 0x70636031) = box11156_3_gram3_run0 :=
  box11156_3_gram3_run0_eq

private def box11156_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram3_run0 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11156_3_gram3_left : Option (Grid 12) := box11156_3_gram3_leftRows.map Grid.ofRows
private theorem box11156_3_gram3_left_eq : splitChild? row11156Orientation.signs box11156_3_gram3_run0 0 0 3 4 (58500504407466) false = box11156_3_gram3_left := by decide +kernel

private def box11156_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram3_run0 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11156_3_gram3_right : Option (Grid 12) := box11156_3_gram3_rightRows.map Grid.ofRows
private theorem box11156_3_gram3_right_eq : splitChild? row11156Orientation.signs box11156_3_gram3_run0 0 0 3 4 (58500504407466) true = box11156_3_gram3_right := by decide +kernel

private def box11156_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram3_left.bind (run row11156Orientation.signs 3 0x324021404031))).map Grid.toRows)
private def box11156_3_gram4_run0 : Option (Grid 12) := box11156_3_gram4_run0Rows.map Grid.ofRows
private theorem box11156_3_gram4_run0_eq : (box11156_3_gram3_left.bind (run row11156Orientation.signs 3 0x324021404031)) = box11156_3_gram4_run0 := by decide +kernel

private theorem box11156_3_gram4_run : box11156_3_gram3_left.bind (run row11156Orientation.signs 3 0x324021404031) = box11156_3_gram4_run0 :=
  box11156_3_gram4_run0_eq

private def box11156_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram4_run0 0 0 3 6 (40382935357842) false).map Grid.toRows)
private def box11156_3_gram4_left : Option (Grid 12) := box11156_3_gram4_leftRows.map Grid.ofRows
private theorem box11156_3_gram4_left_eq : splitChild? row11156Orientation.signs box11156_3_gram4_run0 0 0 3 6 (40382935357842) false = box11156_3_gram4_left := by decide +kernel

private def box11156_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram4_run0 0 0 3 6 (40382935357842) true).map Grid.toRows)
private def box11156_3_gram4_right : Option (Grid 12) := box11156_3_gram4_rightRows.map Grid.ofRows
private theorem box11156_3_gram4_right_eq : splitChild? row11156Orientation.signs box11156_3_gram4_run0 0 0 3 6 (40382935357842) true = box11156_3_gram4_right := by decide +kernel

private def box11156_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram4_left.bind (run row11156Orientation.signs 16 0x439884b5b4a5b873b34254bab4a5b432321054ba42632163b432321093642163))).map Grid.toRows)
private def box11156_3_gram5_run0 : Option (Grid 12) := box11156_3_gram5_run0Rows.map Grid.ofRows
private theorem box11156_3_gram5_run0_eq : (box11156_3_gram4_left.bind (run row11156Orientation.signs 16 0x439884b5b4a5b873b34254bab4a5b432321054ba42632163b432321093642163)) = box11156_3_gram5_run0 := by decide +kernel

private theorem box11156_3_gram5_run : box11156_3_gram4_left.bind (run row11156Orientation.signs 16 0x439884b5b4a5b873b34254bab4a5b432321054ba42632163b432321093642163) = box11156_3_gram5_run0 :=
  box11156_3_gram5_run0_eq

def box11156_3_gram5 : Tree 12 := .close 16 0x439884b5b4a5b873b34254bab4a5b432321054ba42632163b432321093642163
private theorem box11156_3_gram5_checked : box11156_3_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11156_3_gram5_run (by decide +kernel)

private def box11156_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram4_right.bind (run row11156Orientation.signs 2 0x91439364))).map Grid.toRows)
private def box11156_3_gram6_run0 : Option (Grid 12) := box11156_3_gram6_run0Rows.map Grid.ofRows
private theorem box11156_3_gram6_run0_eq : (box11156_3_gram4_right.bind (run row11156Orientation.signs 2 0x91439364)) = box11156_3_gram6_run0 := by decide +kernel

private theorem box11156_3_gram6_run : box11156_3_gram4_right.bind (run row11156Orientation.signs 2 0x91439364) = box11156_3_gram6_run0 :=
  box11156_3_gram6_run0_eq

private def box11156_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram6_run0 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11156_3_gram6_left : Option (Grid 12) := box11156_3_gram6_leftRows.map Grid.ofRows
private theorem box11156_3_gram6_left_eq : splitChild? row11156Orientation.signs box11156_3_gram6_run0 0 0 3 4 (37664384782054) false = box11156_3_gram6_left := by decide +kernel

private def box11156_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram6_run0 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11156_3_gram6_right : Option (Grid 12) := box11156_3_gram6_rightRows.map Grid.ofRows
private theorem box11156_3_gram6_right_eq : splitChild? row11156Orientation.signs box11156_3_gram6_run0 0 0 3 4 (37664384782054) true = box11156_3_gram6_right := by decide +kernel

private def box11156_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram6_left.bind (run row11156Orientation.signs 19 0xa361a631a630a130a398a198a098819390436031a380a098a394936481436143904390414031))).map Grid.toRows)
private def box11156_3_gram7_run0 : Option (Grid 12) := box11156_3_gram7_run0Rows.map Grid.ofRows
private theorem box11156_3_gram7_run0_eq : (box11156_3_gram6_left.bind (run row11156Orientation.signs 19 0xa361a631a630a130a398a198a098819390436031a380a098a394936481436143904390414031)) = box11156_3_gram7_run0 := by decide +kernel

private theorem box11156_3_gram7_run : box11156_3_gram6_left.bind (run row11156Orientation.signs 19 0xa361a631a630a130a398a198a098819390436031a380a098a394936481436143904390414031) = box11156_3_gram7_run0 :=
  box11156_3_gram7_run0_eq

def box11156_3_gram7 : Tree 12 := .close 19 0xa361a631a630a130a398a198a098819390436031a380a098a394936481436143904390414031
private theorem box11156_3_gram7_checked : box11156_3_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box11156_3_gram7_run (by decide +kernel)

private def box11156_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram6_right.bind (run row11156Orientation.signs 8 0xa398a341a340a140a098904390414031))).map Grid.toRows)
private def box11156_3_gram8_run0 : Option (Grid 12) := box11156_3_gram8_run0Rows.map Grid.ofRows
private theorem box11156_3_gram8_run0_eq : (box11156_3_gram6_right.bind (run row11156Orientation.signs 8 0xa398a341a340a140a098904390414031)) = box11156_3_gram8_run0 := by decide +kernel

private theorem box11156_3_gram8_run : box11156_3_gram6_right.bind (run row11156Orientation.signs 8 0xa398a341a340a140a098904390414031) = box11156_3_gram8_run0 :=
  box11156_3_gram8_run0_eq

def box11156_3_gram8 : Tree 12 := .close 8 0xa398a341a340a140a098904390414031
private theorem box11156_3_gram8_checked : box11156_3_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram8_run (by decide +kernel)

def box11156_3_gram6 : Tree 12 := .split 2 0x91439364 3 4 (37664384782054) box11156_3_gram7 box11156_3_gram8
private theorem box11156_3_gram6_checked : box11156_3_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_3_gram6_run box11156_3_gram6_left_eq box11156_3_gram6_right_eq box11156_3_gram7_checked box11156_3_gram8_checked

def box11156_3_gram4 : Tree 12 := .split 3 0x324021404031 3 6 (40382935357842) box11156_3_gram5 box11156_3_gram6
private theorem box11156_3_gram4_checked : box11156_3_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram4_run box11156_3_gram4_left_eq box11156_3_gram4_right_eq box11156_3_gram5_checked box11156_3_gram6_checked

private def box11156_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram3_right.bind (run row11156Orientation.signs 32 0xa3b5b4a5a254a1b2b142534054bab4a550b45042b42054baa254b073b342b130b420b4a5b073b342b04254bab420b4a5b073b34254bab4a554bab4a5b132b14054bab4a5b073b342b04254bab4a5213054ba2143b432b032324093644031))).map Grid.toRows)
private def box11156_3_gram9_run0 : Option (Grid 12) := box11156_3_gram9_run0Rows.map Grid.ofRows
private theorem box11156_3_gram9_run0_eq : (box11156_3_gram3_right.bind (run row11156Orientation.signs 32 0xa3b5b4a5a254a1b2b142534054bab4a550b45042b42054baa254b073b342b130b420b4a5b073b342b04254bab420b4a5b073b34254bab4a554bab4a5b132b14054bab4a5b073b342b04254bab4a5213054ba2143b432b032324093644031)) = box11156_3_gram9_run0 := by decide +kernel

private def box11156_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram9_run0.bind (run row11156Orientation.signs 15 0xa3b5b4a5a254a1b2b142534054bab4a550b45042b42054baa254b073b342))).map Grid.toRows)
private def box11156_3_gram9_run32 : Option (Grid 12) := box11156_3_gram9_run32Rows.map Grid.ofRows
private theorem box11156_3_gram9_run32_eq : (box11156_3_gram9_run0.bind (run row11156Orientation.signs 15 0xa3b5b4a5a254a1b2b142534054bab4a550b45042b42054baa254b073b342)) = box11156_3_gram9_run32 := by decide +kernel

private theorem box11156_3_gram9_run : box11156_3_gram3_right.bind (run row11156Orientation.signs 47 0xa3b5b4a5a254a1b2b142534054bab4a550b45042b42054baa254b073b342b130b420b4a5b073b342b04254bab420b4a5b073b34254bab4a554bab4a5b132b14054bab4a5b073b342b04254bab4a5213054ba2143b432b032324093644031) = box11156_3_gram9_run32 :=
  run_from_eq row11156Orientation.signs 32 15 0xa3b5b4a5a254a1b2b142534054bab4a550b45042b42054baa254b073b342b130b420b4a5b073b342b04254bab420b4a5b073b34254bab4a554bab4a5b132b14054bab4a5b073b342b04254bab4a5213054ba2143b432b032324093644031 box11156_3_gram9_run0_eq (box11156_3_gram9_run32_eq)

private def box11156_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram9_run32 0 0 3 6 (40382935357842) false).map Grid.toRows)
private def box11156_3_gram9_left : Option (Grid 12) := box11156_3_gram9_leftRows.map Grid.ofRows
private theorem box11156_3_gram9_left_eq : splitChild? row11156Orientation.signs box11156_3_gram9_run32 0 0 3 6 (40382935357842) false = box11156_3_gram9_left := by decide +kernel

private def box11156_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram9_run32 0 0 3 6 (40382935357842) true).map Grid.toRows)
private def box11156_3_gram9_right : Option (Grid 12) := box11156_3_gram9_rightRows.map Grid.ofRows
private theorem box11156_3_gram9_right_eq : splitChild? row11156Orientation.signs box11156_3_gram9_run32 0 0 3 6 (40382935357842) true = box11156_3_gram9_right := by decide +kernel

private def box11156_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram9_left.bind (run row11156Orientation.signs 6 0x93a8a3989364a3b2b342a341))).map Grid.toRows)
private def box11156_3_gram10_run0 : Option (Grid 12) := box11156_3_gram10_run0Rows.map Grid.ofRows
private theorem box11156_3_gram10_run0_eq : (box11156_3_gram9_left.bind (run row11156Orientation.signs 6 0x93a8a3989364a3b2b342a341)) = box11156_3_gram10_run0 := by decide +kernel

private theorem box11156_3_gram10_run : box11156_3_gram9_left.bind (run row11156Orientation.signs 6 0x93a8a3989364a3b2b342a341) = box11156_3_gram10_run0 :=
  box11156_3_gram10_run0_eq

def box11156_3_gram10 : Tree 12 := .close 6 0x93a8a3989364a3b2b342a341
private theorem box11156_3_gram10_checked : box11156_3_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box11156_3_gram10_run (by decide +kernel)

private def box11156_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram9_right.bind (run row11156Orientation.signs 6 0x946393a8a398a3b2b342a341))).map Grid.toRows)
private def box11156_3_gram11_run0 : Option (Grid 12) := box11156_3_gram11_run0Rows.map Grid.ofRows
private theorem box11156_3_gram11_run0_eq : (box11156_3_gram9_right.bind (run row11156Orientation.signs 6 0x946393a8a398a3b2b342a341)) = box11156_3_gram11_run0 := by decide +kernel

private theorem box11156_3_gram11_run : box11156_3_gram9_right.bind (run row11156Orientation.signs 6 0x946393a8a398a3b2b342a341) = box11156_3_gram11_run0 :=
  box11156_3_gram11_run0_eq

def box11156_3_gram11 : Tree 12 := .close 6 0x946393a8a398a3b2b342a341
private theorem box11156_3_gram11_checked : box11156_3_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram11_run (by decide +kernel)

def box11156_3_gram9 : Tree 12 := .split 47 0xa3b5b4a5a254a1b2b142534054bab4a550b45042b42054baa254b073b342b130b420b4a5b073b342b04254bab420b4a5b073b34254bab4a554bab4a5b132b14054bab4a5b073b342b04254bab4a5213054ba2143b432b032324093644031 3 6 (40382935357842) box11156_3_gram10 box11156_3_gram11
private theorem box11156_3_gram9_checked : box11156_3_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_3_gram9_run box11156_3_gram9_left_eq box11156_3_gram9_right_eq box11156_3_gram10_checked box11156_3_gram11_checked

def box11156_3_gram3 : Tree 12 := .split 2 0x70636031 3 4 (58500504407466) box11156_3_gram4 box11156_3_gram9
private theorem box11156_3_gram3_checked : box11156_3_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram3_run box11156_3_gram3_left_eq box11156_3_gram3_right_eq box11156_3_gram4_checked box11156_3_gram9_checked

private theorem box11156_3_gram12_run : box11156_3_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_3_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_3_gram2_right

private def box11156_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram2_right 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11156_3_gram12_left : Option (Grid 12) := box11156_3_gram12_leftRows.map Grid.ofRows
private theorem box11156_3_gram12_left_eq : splitChild? row11156Orientation.signs box11156_3_gram2_right 0 0 3 4 (58500504407466) false = box11156_3_gram12_left := by decide +kernel

private def box11156_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram2_right 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11156_3_gram12_right : Option (Grid 12) := box11156_3_gram12_rightRows.map Grid.ofRows
private theorem box11156_3_gram12_right_eq : splitChild? row11156Orientation.signs box11156_3_gram2_right 0 0 3 4 (58500504407466) true = box11156_3_gram12_right := by decide +kernel

private def box11156_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram12_left.bind (run row11156Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11156_3_gram13_run0 : Option (Grid 12) := box11156_3_gram13_run0Rows.map Grid.ofRows
private theorem box11156_3_gram13_run0_eq : (box11156_3_gram12_left.bind (run row11156Orientation.signs 2 0x32404031)) = box11156_3_gram13_run0 := by decide +kernel

private theorem box11156_3_gram13_run : box11156_3_gram12_left.bind (run row11156Orientation.signs 2 0x32404031) = box11156_3_gram13_run0 :=
  box11156_3_gram13_run0_eq

private def box11156_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram13_run0 0 0 3 6 (87492275760242) false).map Grid.toRows)
private def box11156_3_gram13_left : Option (Grid 12) := box11156_3_gram13_leftRows.map Grid.ofRows
private theorem box11156_3_gram13_left_eq : splitChild? row11156Orientation.signs box11156_3_gram13_run0 0 0 3 6 (87492275760242) false = box11156_3_gram13_left := by decide +kernel

private def box11156_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram13_run0 0 0 3 6 (87492275760242) true).map Grid.toRows)
private def box11156_3_gram13_right : Option (Grid 12) := box11156_3_gram13_rightRows.map Grid.ofRows
private theorem box11156_3_gram13_right_eq : splitChild? row11156Orientation.signs box11156_3_gram13_run0 0 0 3 6 (87492275760242) true = box11156_3_gram13_right := by decide +kernel

private def box11156_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram13_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_3_gram14_run0 : Option (Grid 12) := box11156_3_gram14_run0Rows.map Grid.ofRows
private theorem box11156_3_gram14_run0_eq : (box11156_3_gram13_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_3_gram14_run0 := by decide +kernel

private theorem box11156_3_gram14_run : box11156_3_gram13_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_3_gram14_run0 :=
  box11156_3_gram14_run0_eq

private def box11156_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram14_run0 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11156_3_gram14_left : Option (Grid 12) := box11156_3_gram14_leftRows.map Grid.ofRows
private theorem box11156_3_gram14_left_eq : splitChild? row11156Orientation.signs box11156_3_gram14_run0 0 0 3 4 (37664384782054) false = box11156_3_gram14_left := by decide +kernel

private def box11156_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram14_run0 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11156_3_gram14_right : Option (Grid 12) := box11156_3_gram14_rightRows.map Grid.ofRows
private theorem box11156_3_gram14_right_eq : splitChild? row11156Orientation.signs box11156_3_gram14_run0 0 0 3 4 (37664384782054) true = box11156_3_gram14_right := by decide +kernel

private def box11156_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram14_left.bind (run row11156Orientation.signs 32 0x321021a551a43284a184a25482548463a2638163a643a36154ba86a9b4a5a163a643b43254bab4a5b3a4a6938493a94354ba93a8a398b4a5a38054baa098619491439043b432324021409364a34190414031))).map Grid.toRows)
private def box11156_3_gram15_run0 : Option (Grid 12) := box11156_3_gram15_run0Rows.map Grid.ofRows
private theorem box11156_3_gram15_run0_eq : (box11156_3_gram14_left.bind (run row11156Orientation.signs 32 0x321021a551a43284a184a25482548463a2638163a643a36154ba86a9b4a5a163a643b43254bab4a5b3a4a6938493a94354ba93a8a398b4a5a38054baa098619491439043b432324021409364a34190414031)) = box11156_3_gram15_run0 := by decide +kernel

private def box11156_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram15_run0.bind (run row11156Orientation.signs 9 0x321021a551a43284a184a25482548463a263))).map Grid.toRows)
private def box11156_3_gram15_run32 : Option (Grid 12) := box11156_3_gram15_run32Rows.map Grid.ofRows
private theorem box11156_3_gram15_run32_eq : (box11156_3_gram15_run0.bind (run row11156Orientation.signs 9 0x321021a551a43284a184a25482548463a263)) = box11156_3_gram15_run32 := by decide +kernel

private theorem box11156_3_gram15_run : box11156_3_gram14_left.bind (run row11156Orientation.signs 41 0x321021a551a43284a184a25482548463a2638163a643a36154ba86a9b4a5a163a643b43254bab4a5b3a4a6938493a94354ba93a8a398b4a5a38054baa098619491439043b432324021409364a34190414031) = box11156_3_gram15_run32 :=
  run_from_eq row11156Orientation.signs 32 9 0x321021a551a43284a184a25482548463a2638163a643a36154ba86a9b4a5a163a643b43254bab4a5b3a4a6938493a94354ba93a8a398b4a5a38054baa098619491439043b432324021409364a34190414031 box11156_3_gram15_run0_eq (box11156_3_gram15_run32_eq)

def box11156_3_gram15 : Tree 12 := .close 41 0x321021a551a43284a184a25482548463a2638163a643a36154ba86a9b4a5a163a643b43254bab4a5b3a4a6938493a94354ba93a8a398b4a5a38054baa098619491439043b432324021409364a34190414031
private theorem box11156_3_gram15_checked : box11156_3_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box11156_3_gram15_run (by decide +kernel)

private def box11156_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram14_right.bind (run row11156Orientation.signs 20 0xa14343b2b372a132a341a1402130a39832b77263b342a3403240a098b4a593645463904390414031))).map Grid.toRows)
private def box11156_3_gram16_run0 : Option (Grid 12) := box11156_3_gram16_run0Rows.map Grid.ofRows
private theorem box11156_3_gram16_run0_eq : (box11156_3_gram14_right.bind (run row11156Orientation.signs 20 0xa14343b2b372a132a341a1402130a39832b77263b342a3403240a098b4a593645463904390414031)) = box11156_3_gram16_run0 := by decide +kernel

private theorem box11156_3_gram16_run : box11156_3_gram14_right.bind (run row11156Orientation.signs 20 0xa14343b2b372a132a341a1402130a39832b77263b342a3403240a098b4a593645463904390414031) = box11156_3_gram16_run0 :=
  box11156_3_gram16_run0_eq

def box11156_3_gram16 : Tree 12 := .close 20 0xa14343b2b372a132a341a1402130a39832b77263b342a3403240a098b4a593645463904390414031
private theorem box11156_3_gram16_checked : box11156_3_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram16_run (by decide +kernel)

def box11156_3_gram14 : Tree 12 := .split 1 0x9364 3 4 (37664384782054) box11156_3_gram15 box11156_3_gram16
private theorem box11156_3_gram14_checked : box11156_3_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram14_run box11156_3_gram14_left_eq box11156_3_gram14_right_eq box11156_3_gram15_checked box11156_3_gram16_checked

private def box11156_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram13_right.bind (run row11156Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11156_3_gram17_run0 : Option (Grid 12) := box11156_3_gram17_run0Rows.map Grid.ofRows
private theorem box11156_3_gram17_run0_eq : (box11156_3_gram13_right.bind (run row11156Orientation.signs 1 0x7263)) = box11156_3_gram17_run0 := by decide +kernel

private theorem box11156_3_gram17_run : box11156_3_gram13_right.bind (run row11156Orientation.signs 1 0x7263) = box11156_3_gram17_run0 :=
  box11156_3_gram17_run0_eq

private def box11156_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram17_run0 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11156_3_gram17_left : Option (Grid 12) := box11156_3_gram17_leftRows.map Grid.ofRows
private theorem box11156_3_gram17_left_eq : splitChild? row11156Orientation.signs box11156_3_gram17_run0 0 0 3 4 (37664384782054) false = box11156_3_gram17_left := by decide +kernel

private def box11156_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram17_run0 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11156_3_gram17_right : Option (Grid 12) := box11156_3_gram17_rightRows.map Grid.ofRows
private theorem box11156_3_gram17_right_eq : splitChild? row11156Orientation.signs box11156_3_gram17_run0 0 0 3 4 (37664384782054) true = box11156_3_gram17_right := by decide +kernel

private def box11156_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram17_left.bind (run row11156Orientation.signs 15 0x54bab4a554bab4a554baa0989043b43274329031324021409364a3414031))).map Grid.toRows)
private def box11156_3_gram18_run0 : Option (Grid 12) := box11156_3_gram18_run0Rows.map Grid.ofRows
private theorem box11156_3_gram18_run0_eq : (box11156_3_gram17_left.bind (run row11156Orientation.signs 15 0x54bab4a554bab4a554baa0989043b43274329031324021409364a3414031)) = box11156_3_gram18_run0 := by decide +kernel

private theorem box11156_3_gram18_run : box11156_3_gram17_left.bind (run row11156Orientation.signs 15 0x54bab4a554bab4a554baa0989043b43274329031324021409364a3414031) = box11156_3_gram18_run0 :=
  box11156_3_gram18_run0_eq

private def box11156_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram18_run0 0 0 3 6 (99269610860842) false).map Grid.toRows)
private def box11156_3_gram18_left : Option (Grid 12) := box11156_3_gram18_leftRows.map Grid.ofRows
private theorem box11156_3_gram18_left_eq : splitChild? row11156Orientation.signs box11156_3_gram18_run0 0 0 3 6 (99269610860842) false = box11156_3_gram18_left := by decide +kernel

private def box11156_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram18_run0 0 0 3 6 (99269610860842) true).map Grid.toRows)
private def box11156_3_gram18_right : Option (Grid 12) := box11156_3_gram18_rightRows.map Grid.ofRows
private theorem box11156_3_gram18_right_eq : splitChild? row11156Orientation.signs box11156_3_gram18_run0 0 0 3 6 (99269610860842) true = box11156_3_gram18_right := by decide +kernel

private def box11156_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram18_left.bind (run row11156Orientation.signs 32 0x321032b721b732b6b1a6b2a5b3a4a254b673a243b362b632b671a36154bab4a6b1a6b3a4a163a643a398a164b6737163b143b3427261a380b4a56194a08484939143a674a764936474637263))).map Grid.toRows)
private def box11156_3_gram19_run0 : Option (Grid 12) := box11156_3_gram19_run0Rows.map Grid.ofRows
private theorem box11156_3_gram19_run0_eq : (box11156_3_gram18_left.bind (run row11156Orientation.signs 32 0x321032b721b732b6b1a6b2a5b3a4a254b673a243b362b632b671a36154bab4a6b1a6b3a4a163a643a398a164b6737163b143b3427261a380b4a56194a08484939143a674a764936474637263)) = box11156_3_gram19_run0 := by decide +kernel

private def box11156_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram19_run0.bind (run row11156Orientation.signs 6 0x321032b721b732b6b1a6b2a5))).map Grid.toRows)
private def box11156_3_gram19_run32 : Option (Grid 12) := box11156_3_gram19_run32Rows.map Grid.ofRows
private theorem box11156_3_gram19_run32_eq : (box11156_3_gram19_run0.bind (run row11156Orientation.signs 6 0x321032b721b732b6b1a6b2a5)) = box11156_3_gram19_run32 := by decide +kernel

private theorem box11156_3_gram19_run : box11156_3_gram18_left.bind (run row11156Orientation.signs 38 0x321032b721b732b6b1a6b2a5b3a4a254b673a243b362b632b671a36154bab4a6b1a6b3a4a163a643a398a164b6737163b143b3427261a380b4a56194a08484939143a674a764936474637263) = box11156_3_gram19_run32 :=
  run_from_eq row11156Orientation.signs 32 6 0x321032b721b732b6b1a6b2a5b3a4a254b673a243b362b632b671a36154bab4a6b1a6b3a4a163a643a398a164b6737163b143b3427261a380b4a56194a08484939143a674a764936474637263 box11156_3_gram19_run0_eq (box11156_3_gram19_run32_eq)

def box11156_3_gram19 : Tree 12 := .close 38 0x321032b721b732b6b1a6b2a5b3a4a254b673a243b362b632b671a36154bab4a6b1a6b3a4a163a643a398a164b6737163b143b3427261a380b4a56194a08484939143a674a764936474637263
private theorem box11156_3_gram19_checked : box11156_3_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box11156_3_gram19_run (by decide +kernel)

private def box11156_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram18_right.bind (run row11156Orientation.signs 32 0xb762b65272b1b271726165212130321065ba32b721b732b6b1a6b2a5a254b183b873b67354635163b3625362b67165bab1a6b1837183b873b6738763b143b342876181a6b4a55463816365ba86a951a4a164b673a643a243b342a398b4a5a38054bab4a5a0848493217054bab4a5a674a7649364746372637163706365436043))).map Grid.toRows)
private def box11156_3_gram20_run0 : Option (Grid 12) := box11156_3_gram20_run0Rows.map Grid.ofRows
private theorem box11156_3_gram20_run0_eq : (box11156_3_gram18_right.bind (run row11156Orientation.signs 32 0xb762b65272b1b271726165212130321065ba32b721b732b6b1a6b2a5a254b183b873b67354635163b3625362b67165bab1a6b1837183b873b6738763b143b342876181a6b4a55463816365ba86a951a4a164b673a643a243b342a398b4a5a38054bab4a5a0848493217054bab4a5a674a7649364746372637163706365436043)) = box11156_3_gram20_run0 := by decide +kernel

private def box11156_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram20_run0.bind (run row11156Orientation.signs 32 0xb762b65272b1b271726165212130321065ba32b721b732b6b1a6b2a5a254b183b873b67354635163b3625362b67165bab1a6b1837183b873b6738763b143b342))).map Grid.toRows)
private def box11156_3_gram20_run32 : Option (Grid 12) := box11156_3_gram20_run32Rows.map Grid.ofRows
private theorem box11156_3_gram20_run32_eq : (box11156_3_gram20_run0.bind (run row11156Orientation.signs 32 0xb762b65272b1b271726165212130321065ba32b721b732b6b1a6b2a5a254b183b873b67354635163b3625362b67165bab1a6b1837183b873b6738763b143b342)) = box11156_3_gram20_run32 := by decide +kernel

private theorem box11156_3_gram20_run : box11156_3_gram18_right.bind (run row11156Orientation.signs 64 0xb762b65272b1b271726165212130321065ba32b721b732b6b1a6b2a5a254b183b873b67354635163b3625362b67165bab1a6b1837183b873b6738763b143b342876181a6b4a55463816365ba86a951a4a164b673a643a243b342a398b4a5a38054bab4a5a0848493217054bab4a5a674a7649364746372637163706365436043) = box11156_3_gram20_run32 :=
  run_from_eq row11156Orientation.signs 32 32 0xb762b65272b1b271726165212130321065ba32b721b732b6b1a6b2a5a254b183b873b67354635163b3625362b67165bab1a6b1837183b873b6738763b143b342876181a6b4a55463816365ba86a951a4a164b673a643a243b342a398b4a5a38054bab4a5a0848493217054bab4a5a674a7649364746372637163706365436043 box11156_3_gram20_run0_eq (box11156_3_gram20_run32_eq)

def box11156_3_gram20 : Tree 12 := .close 64 0xb762b65272b1b271726165212130321065ba32b721b732b6b1a6b2a5a254b183b873b67354635163b3625362b67165bab1a6b1837183b873b6738763b143b342876181a6b4a55463816365ba86a951a4a164b673a643a243b342a398b4a5a38054bab4a5a0848493217054bab4a5a674a7649364746372637163706365436043
private theorem box11156_3_gram20_checked : box11156_3_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram20_run (by decide +kernel)

def box11156_3_gram18 : Tree 12 := .split 15 0x54bab4a554bab4a554baa0989043b43274329031324021409364a3414031 3 6 (99269610860842) box11156_3_gram19 box11156_3_gram20
private theorem box11156_3_gram18_checked : box11156_3_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram18_run box11156_3_gram18_left_eq box11156_3_gram18_right_eq box11156_3_gram19_checked box11156_3_gram20_checked

private def box11156_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram17_right.bind (run row11156Orientation.signs 9 0x32b6b376b673b342b6323240b4a554634031))).map Grid.toRows)
private def box11156_3_gram21_run0 : Option (Grid 12) := box11156_3_gram21_run0Rows.map Grid.ofRows
private theorem box11156_3_gram21_run0_eq : (box11156_3_gram17_right.bind (run row11156Orientation.signs 9 0x32b6b376b673b342b6323240b4a554634031)) = box11156_3_gram21_run0 := by decide +kernel

private theorem box11156_3_gram21_run : box11156_3_gram17_right.bind (run row11156Orientation.signs 9 0x32b6b376b673b342b6323240b4a554634031) = box11156_3_gram21_run0 :=
  box11156_3_gram21_run0_eq

def box11156_3_gram21 : Tree 12 := .close 9 0x32b6b376b673b342b6323240b4a554634031
private theorem box11156_3_gram21_checked : box11156_3_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram21_run (by decide +kernel)

def box11156_3_gram17 : Tree 12 := .split 1 0x7263 3 4 (37664384782054) box11156_3_gram18 box11156_3_gram21
private theorem box11156_3_gram17_checked : box11156_3_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box11156_3_gram17_run box11156_3_gram17_left_eq box11156_3_gram17_right_eq box11156_3_gram18_checked box11156_3_gram21_checked

def box11156_3_gram13 : Tree 12 := .split 2 0x32404031 3 6 (87492275760242) box11156_3_gram14 box11156_3_gram17
private theorem box11156_3_gram13_checked : box11156_3_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram13_run box11156_3_gram13_left_eq box11156_3_gram13_right_eq box11156_3_gram14_checked box11156_3_gram17_checked

private def box11156_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram12_right.bind (run row11156Orientation.signs 25 0x42baa2b5a254b2737263b342b43254ba63b7b376b4a5b673b342b632324054bab4a554ba4263b342b4323240b4a554634031))).map Grid.toRows)
private def box11156_3_gram22_run0 : Option (Grid 12) := box11156_3_gram22_run0Rows.map Grid.ofRows
private theorem box11156_3_gram22_run0_eq : (box11156_3_gram12_right.bind (run row11156Orientation.signs 25 0x42baa2b5a254b2737263b342b43254ba63b7b376b4a5b673b342b632324054bab4a554ba4263b342b4323240b4a554634031)) = box11156_3_gram22_run0 := by decide +kernel

private theorem box11156_3_gram22_run : box11156_3_gram12_right.bind (run row11156Orientation.signs 25 0x42baa2b5a254b2737263b342b43254ba63b7b376b4a5b673b342b632324054bab4a554ba4263b342b4323240b4a554634031) = box11156_3_gram22_run0 :=
  box11156_3_gram22_run0_eq

def box11156_3_gram22 : Tree 12 := .close 25 0x42baa2b5a254b2737263b342b43254ba63b7b376b4a5b673b342b632324054bab4a554ba4263b342b4323240b4a554634031
private theorem box11156_3_gram22_checked : box11156_3_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram22_run (by decide +kernel)

def box11156_3_gram12 : Tree 12 := .split 0 0x0 3 4 (58500504407466) box11156_3_gram13 box11156_3_gram22
private theorem box11156_3_gram12_checked : box11156_3_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_3_gram12_run box11156_3_gram12_left_eq box11156_3_gram12_right_eq box11156_3_gram13_checked box11156_3_gram22_checked

def box11156_3_gram2 : Tree 12 := .split 0 0x0 3 6 (63937605559042) box11156_3_gram3 box11156_3_gram12
private theorem box11156_3_gram2_checked : box11156_3_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram2_run box11156_3_gram2_left_eq box11156_3_gram2_right_eq box11156_3_gram3_checked box11156_3_gram12_checked

private def box11156_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_3_gram23_run0 : Option (Grid 12) := box11156_3_gram23_run0Rows.map Grid.ofRows
private theorem box11156_3_gram23_run0_eq : (box11156_3_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_3_gram23_run0 := by decide +kernel

private theorem box11156_3_gram23_run : box11156_3_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_3_gram23_run0 :=
  box11156_3_gram23_run0_eq

def box11156_3_gram23 : Tree 12 := .close 1 0x3041
private theorem box11156_3_gram23_checked : box11156_3_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram23_run (by decide +kernel)

def box11156_3_gram1 : Tree 12 := .split 0 0x0 3 4 (100172743658291) box11156_3_gram2 box11156_3_gram23
private theorem box11156_3_gram1_checked : box11156_3_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram1_run box11156_3_gram1_left_eq box11156_3_gram1_right_eq box11156_3_gram2_checked box11156_3_gram23_checked

private def box11156_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram0_right.bind (run row11156Orientation.signs 1 0x4361))).map Grid.toRows)
private def box11156_3_gram24_run0 : Option (Grid 12) := box11156_3_gram24_run0Rows.map Grid.ofRows
private theorem box11156_3_gram24_run0_eq : (box11156_3_gram0_right.bind (run row11156Orientation.signs 1 0x4361)) = box11156_3_gram24_run0 := by decide +kernel

private theorem box11156_3_gram24_run : box11156_3_gram0_right.bind (run row11156Orientation.signs 1 0x4361) = box11156_3_gram24_run0 :=
  box11156_3_gram24_run0_eq

private def box11156_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram24_run0 0 0 3 4 (73511987176307) false).map Grid.toRows)
private def box11156_3_gram24_left : Option (Grid 12) := box11156_3_gram24_leftRows.map Grid.ofRows
private theorem box11156_3_gram24_left_eq : splitChild? row11156Orientation.signs box11156_3_gram24_run0 0 0 3 4 (73511987176307) false = box11156_3_gram24_left := by decide +kernel

private def box11156_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram24_run0 0 0 3 4 (73511987176307) true).map Grid.toRows)
private def box11156_3_gram24_right : Option (Grid 12) := box11156_3_gram24_rightRows.map Grid.ofRows
private theorem box11156_3_gram24_right_eq : splitChild? row11156Orientation.signs box11156_3_gram24_run0 0 0 3 4 (73511987176307) true = box11156_3_gram24_right := by decide +kernel

private theorem box11156_3_gram25_run : box11156_3_gram24_left.bind (run row11156Orientation.signs 0 0x0) = box11156_3_gram24_left :=
  run_from_zero row11156Orientation.signs 0 box11156_3_gram24_left

private def box11156_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram24_left 0 0 3 6 (145126204522155) false).map Grid.toRows)
private def box11156_3_gram25_left : Option (Grid 12) := box11156_3_gram25_leftRows.map Grid.ofRows
private theorem box11156_3_gram25_left_eq : splitChild? row11156Orientation.signs box11156_3_gram24_left 0 0 3 6 (145126204522155) false = box11156_3_gram25_left := by decide +kernel

private def box11156_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram24_left 0 0 3 6 (145126204522155) true).map Grid.toRows)
private def box11156_3_gram25_right : Option (Grid 12) := box11156_3_gram25_rightRows.map Grid.ofRows
private theorem box11156_3_gram25_right_eq : splitChild? row11156Orientation.signs box11156_3_gram24_left 0 0 3 6 (145126204522155) true = box11156_3_gram25_right := by decide +kernel

private theorem box11156_3_gram26_run : box11156_3_gram25_left.bind (run row11156Orientation.signs 0 0x0) = box11156_3_gram25_left :=
  run_from_zero row11156Orientation.signs 0 box11156_3_gram25_left

private def box11156_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram25_left 0 0 3 4 (45170126166474) false).map Grid.toRows)
private def box11156_3_gram26_left : Option (Grid 12) := box11156_3_gram26_leftRows.map Grid.ofRows
private theorem box11156_3_gram26_left_eq : splitChild? row11156Orientation.signs box11156_3_gram25_left 0 0 3 4 (45170126166474) false = box11156_3_gram26_left := by decide +kernel

private def box11156_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram25_left 0 0 3 4 (45170126166474) true).map Grid.toRows)
private def box11156_3_gram26_right : Option (Grid 12) := box11156_3_gram26_rightRows.map Grid.ofRows
private theorem box11156_3_gram26_right_eq : splitChild? row11156Orientation.signs box11156_3_gram25_left 0 0 3 4 (45170126166474) true = box11156_3_gram26_right := by decide +kernel

private def box11156_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram26_left.bind (run row11156Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11156_3_gram27_run0 : Option (Grid 12) := box11156_3_gram27_run0Rows.map Grid.ofRows
private theorem box11156_3_gram27_run0_eq : (box11156_3_gram26_left.bind (run row11156Orientation.signs 2 0x32404031)) = box11156_3_gram27_run0 := by decide +kernel

private theorem box11156_3_gram27_run : box11156_3_gram26_left.bind (run row11156Orientation.signs 2 0x32404031) = box11156_3_gram27_run0 :=
  box11156_3_gram27_run0_eq

private def box11156_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram27_run0 0 0 3 6 (128086575241799) false).map Grid.toRows)
private def box11156_3_gram27_left : Option (Grid 12) := box11156_3_gram27_leftRows.map Grid.ofRows
private theorem box11156_3_gram27_left_eq : splitChild? row11156Orientation.signs box11156_3_gram27_run0 0 0 3 6 (128086575241799) false = box11156_3_gram27_left := by decide +kernel

private def box11156_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram27_run0 0 0 3 6 (128086575241799) true).map Grid.toRows)
private def box11156_3_gram27_right : Option (Grid 12) := box11156_3_gram27_rightRows.map Grid.ofRows
private theorem box11156_3_gram27_right_eq : splitChild? row11156Orientation.signs box11156_3_gram27_run0 0 0 3 6 (128086575241799) true = box11156_3_gram27_right := by decide +kernel

private theorem box11156_3_gram28_run : box11156_3_gram27_left.bind (run row11156Orientation.signs 0 0x0) = box11156_3_gram27_left :=
  run_from_zero row11156Orientation.signs 0 box11156_3_gram27_left

private def box11156_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram27_left 0 0 3 4 (30999195661558) false).map Grid.toRows)
private def box11156_3_gram28_left : Option (Grid 12) := box11156_3_gram28_leftRows.map Grid.ofRows
private theorem box11156_3_gram28_left_eq : splitChild? row11156Orientation.signs box11156_3_gram27_left 0 0 3 4 (30999195661558) false = box11156_3_gram28_left := by decide +kernel

private def box11156_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_3_gram27_left 0 0 3 4 (30999195661558) true).map Grid.toRows)
private def box11156_3_gram28_right : Option (Grid 12) := box11156_3_gram28_rightRows.map Grid.ofRows
private theorem box11156_3_gram28_right_eq : splitChild? row11156Orientation.signs box11156_3_gram27_left 0 0 3 4 (30999195661558) true = box11156_3_gram28_right := by decide +kernel

private def box11156_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram28_left.bind (run row11156Orientation.signs 19 0xb183b873b372b172b1627261213032b7b183b673b342b4a554ba7263b4323240326481434031))).map Grid.toRows)
private def box11156_3_gram29_run0 : Option (Grid 12) := box11156_3_gram29_run0Rows.map Grid.ofRows
private theorem box11156_3_gram29_run0_eq : (box11156_3_gram28_left.bind (run row11156Orientation.signs 19 0xb183b873b372b172b1627261213032b7b183b673b342b4a554ba7263b4323240326481434031)) = box11156_3_gram29_run0 := by decide +kernel

private theorem box11156_3_gram29_run : box11156_3_gram28_left.bind (run row11156Orientation.signs 19 0xb183b873b372b172b1627261213032b7b183b673b342b4a554ba7263b4323240326481434031) = box11156_3_gram29_run0 :=
  box11156_3_gram29_run0_eq

def box11156_3_gram29 : Tree 12 := .close 19 0xb183b873b372b172b1627261213032b7b183b673b342b4a554ba7263b4323240326481434031
private theorem box11156_3_gram29_checked : box11156_3_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box11156_3_gram29_run (by decide +kernel)

private def box11156_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram28_right.bind (run row11156Orientation.signs 7 0x4032403132404230432032644031))).map Grid.toRows)
private def box11156_3_gram30_run0 : Option (Grid 12) := box11156_3_gram30_run0Rows.map Grid.ofRows
private theorem box11156_3_gram30_run0_eq : (box11156_3_gram28_right.bind (run row11156Orientation.signs 7 0x4032403132404230432032644031)) = box11156_3_gram30_run0 := by decide +kernel

private theorem box11156_3_gram30_run : box11156_3_gram28_right.bind (run row11156Orientation.signs 7 0x4032403132404230432032644031) = box11156_3_gram30_run0 :=
  box11156_3_gram30_run0_eq

def box11156_3_gram30 : Tree 12 := .close 7 0x4032403132404230432032644031
private theorem box11156_3_gram30_checked : box11156_3_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram30_run (by decide +kernel)

def box11156_3_gram28 : Tree 12 := .split 0 0x0 3 4 (30999195661558) box11156_3_gram29 box11156_3_gram30
private theorem box11156_3_gram28_checked : box11156_3_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram28_run box11156_3_gram28_left_eq box11156_3_gram28_right_eq box11156_3_gram29_checked box11156_3_gram30_checked

private def box11156_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram27_right.bind (run row11156Orientation.signs 14 0x32b7b376b6737263b342b632321032b77263b3422130b4a532645463))).map Grid.toRows)
private def box11156_3_gram31_run0 : Option (Grid 12) := box11156_3_gram31_run0Rows.map Grid.ofRows
private theorem box11156_3_gram31_run0_eq : (box11156_3_gram27_right.bind (run row11156Orientation.signs 14 0x32b7b376b6737263b342b632321032b77263b3422130b4a532645463)) = box11156_3_gram31_run0 := by decide +kernel

private theorem box11156_3_gram31_run : box11156_3_gram27_right.bind (run row11156Orientation.signs 14 0x32b7b376b6737263b342b632321032b77263b3422130b4a532645463) = box11156_3_gram31_run0 :=
  box11156_3_gram31_run0_eq

def box11156_3_gram31 : Tree 12 := .close 14 0x32b7b376b6737263b342b632321032b77263b3422130b4a532645463
private theorem box11156_3_gram31_checked : box11156_3_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram31_run (by decide +kernel)

def box11156_3_gram27 : Tree 12 := .split 2 0x32404031 3 6 (128086575241799) box11156_3_gram28 box11156_3_gram31
private theorem box11156_3_gram27_checked : box11156_3_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram27_run box11156_3_gram27_left_eq box11156_3_gram27_right_eq box11156_3_gram28_checked box11156_3_gram31_checked

private def box11156_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram26_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_3_gram32_run0 : Option (Grid 12) := box11156_3_gram32_run0Rows.map Grid.ofRows
private theorem box11156_3_gram32_run0_eq : (box11156_3_gram26_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_3_gram32_run0 := by decide +kernel

private theorem box11156_3_gram32_run : box11156_3_gram26_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_3_gram32_run0 :=
  box11156_3_gram32_run0_eq

def box11156_3_gram32 : Tree 12 := .close 3 0x432032644031
private theorem box11156_3_gram32_checked : box11156_3_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram32_run (by decide +kernel)

def box11156_3_gram26 : Tree 12 := .split 0 0x0 3 4 (45170126166474) box11156_3_gram27 box11156_3_gram32
private theorem box11156_3_gram26_checked : box11156_3_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram26_run box11156_3_gram26_left_eq box11156_3_gram26_right_eq box11156_3_gram27_checked box11156_3_gram32_checked

private def box11156_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram25_right.bind (run row11156Orientation.signs 18 0xb2737263b372b342634272613241432121303210b4a53264546321304365639432646543))).map Grid.toRows)
private def box11156_3_gram33_run0 : Option (Grid 12) := box11156_3_gram33_run0Rows.map Grid.ofRows
private theorem box11156_3_gram33_run0_eq : (box11156_3_gram25_right.bind (run row11156Orientation.signs 18 0xb2737263b372b342634272613241432121303210b4a53264546321304365639432646543)) = box11156_3_gram33_run0 := by decide +kernel

private theorem box11156_3_gram33_run : box11156_3_gram25_right.bind (run row11156Orientation.signs 18 0xb2737263b372b342634272613241432121303210b4a53264546321304365639432646543) = box11156_3_gram33_run0 :=
  box11156_3_gram33_run0_eq

def box11156_3_gram33 : Tree 12 := .close 18 0xb2737263b372b342634272613241432121303210b4a53264546321304365639432646543
private theorem box11156_3_gram33_checked : box11156_3_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram33_run (by decide +kernel)

def box11156_3_gram25 : Tree 12 := .split 0 0x0 3 6 (145126204522155) box11156_3_gram26 box11156_3_gram33
private theorem box11156_3_gram25_checked : box11156_3_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box11156_3_gram25_run box11156_3_gram25_left_eq box11156_3_gram25_right_eq box11156_3_gram26_checked box11156_3_gram33_checked

private def box11156_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_3_gram24_right.bind (run row11156Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11156_3_gram34_run0 : Option (Grid 12) := box11156_3_gram34_run0Rows.map Grid.ofRows
private theorem box11156_3_gram34_run0_eq : (box11156_3_gram24_right.bind (run row11156Orientation.signs 2 0x31203264)) = box11156_3_gram34_run0 := by decide +kernel

private theorem box11156_3_gram34_run : box11156_3_gram24_right.bind (run row11156Orientation.signs 2 0x31203264) = box11156_3_gram34_run0 :=
  box11156_3_gram34_run0_eq

def box11156_3_gram34 : Tree 12 := .close 2 0x31203264
private theorem box11156_3_gram34_checked : box11156_3_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box11156_3_gram34_run (by decide +kernel)

def box11156_3_gram24 : Tree 12 := .split 1 0x4361 3 4 (73511987176307) box11156_3_gram25 box11156_3_gram34
private theorem box11156_3_gram24_checked : box11156_3_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_3_gram24_run box11156_3_gram24_left_eq box11156_3_gram24_right_eq box11156_3_gram25_checked box11156_3_gram34_checked

def box11156_3_gram0 : Tree 12 := .split 3 0x321087a9a042 3 6 (111046945961443) box11156_3_gram1 box11156_3_gram24
private theorem box11156_3_gram0_checked : box11156_3_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_3_start = true :=
  Tree.checkToFrom_split_eq box11156_3_gram0_run box11156_3_gram0_left_eq box11156_3_gram0_right_eq box11156_3_gram1_checked box11156_3_gram24_checked

def box11156_3 : CoherenceTree 12 := .box box11156_3_gram0

theorem box11156_3_checked : box11156_3.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11156_3_gram0)
    box11156_3_start_eq box11156_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
