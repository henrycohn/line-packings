module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11145_9_start : Option (Grid 12) := box11145_9_startRows.map Grid.ofRows
private theorem box11145_9_start_eq : (some (angleStart row11145Pattern row11145Cuts (207112806300908, 207482242207841))) = box11145_9_start := by decide +kernel

private def box11145_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_start.bind (run row11145Orientation.signs 23 0x95b7ba97b897a8979387321097ba95ba75a9b3a895b7ba97b897a8979241214097baba97402197bab387b176ba75))).map Grid.toRows)
private def box11145_9_gram0_run0 : Option (Grid 12) := box11145_9_gram0_run0Rows.map Grid.ofRows
private theorem box11145_9_gram0_run0_eq : (box11145_9_start.bind (run row11145Orientation.signs 23 0x95b7ba97b897a8979387321097ba95ba75a9b3a895b7ba97b897a8979241214097baba97402197bab387b176ba75)) = box11145_9_gram0_run0 := by decide +kernel

private theorem box11145_9_gram0_run : box11145_9_start.bind (run row11145Orientation.signs 23 0x95b7ba97b897a8979387321097ba95ba75a9b3a895b7ba97b897a8979241214097baba97402197bab387b176ba75) = box11145_9_gram0_run0 :=
  box11145_9_gram0_run0_eq

private def box11145_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_9_gram0_run0 0 0 4 7 (-122220122147812) false).map Grid.toRows)
private def box11145_9_gram0_left : Option (Grid 12) := box11145_9_gram0_leftRows.map Grid.ofRows
private theorem box11145_9_gram0_left_eq : splitChild? row11145Orientation.signs box11145_9_gram0_run0 0 0 4 7 (-122220122147812) false = box11145_9_gram0_left := by decide +kernel

private def box11145_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_9_gram0_run0 0 0 4 7 (-122220122147812) true).map Grid.toRows)
private def box11145_9_gram0_right : Option (Grid 12) := box11145_9_gram0_rightRows.map Grid.ofRows
private theorem box11145_9_gram0_right_eq : splitChild? row11145Orientation.signs box11145_9_gram0_run0 0 0 4 7 (-122220122147812) true = box11145_9_gram0_right := by decide +kernel

private def box11145_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_gram0_left.bind (run row11145Orientation.signs 3 0xb3a9b4979374))).map Grid.toRows)
private def box11145_9_gram1_run0 : Option (Grid 12) := box11145_9_gram1_run0Rows.map Grid.ofRows
private theorem box11145_9_gram1_run0_eq : (box11145_9_gram0_left.bind (run row11145Orientation.signs 3 0xb3a9b4979374)) = box11145_9_gram1_run0 := by decide +kernel

private theorem box11145_9_gram1_run : box11145_9_gram0_left.bind (run row11145Orientation.signs 3 0xb3a9b4979374) = box11145_9_gram1_run0 :=
  box11145_9_gram1_run0_eq

private def box11145_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_9_gram1_run0 0 0 3 4 (74835673014209) false).map Grid.toRows)
private def box11145_9_gram1_left : Option (Grid 12) := box11145_9_gram1_leftRows.map Grid.ofRows
private theorem box11145_9_gram1_left_eq : splitChild? row11145Orientation.signs box11145_9_gram1_run0 0 0 3 4 (74835673014209) false = box11145_9_gram1_left := by decide +kernel

private def box11145_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_9_gram1_run0 0 0 3 4 (74835673014209) true).map Grid.toRows)
private def box11145_9_gram1_right : Option (Grid 12) := box11145_9_gram1_rightRows.map Grid.ofRows
private theorem box11145_9_gram1_right_eq : splitChild? row11145Orientation.signs box11145_9_gram1_run0 0 0 3 4 (74835673014209) true = box11145_9_gram1_right := by decide +kernel

private def box11145_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_gram1_left.bind (run row11145Orientation.signs 1 0x8473))).map Grid.toRows)
private def box11145_9_gram2_run0 : Option (Grid 12) := box11145_9_gram2_run0Rows.map Grid.ofRows
private theorem box11145_9_gram2_run0_eq : (box11145_9_gram1_left.bind (run row11145Orientation.signs 1 0x8473)) = box11145_9_gram2_run0 := by decide +kernel

private theorem box11145_9_gram2_run : box11145_9_gram1_left.bind (run row11145Orientation.signs 1 0x8473) = box11145_9_gram2_run0 :=
  box11145_9_gram2_run0_eq

private def box11145_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_9_gram2_run0 0 0 3 4 (49076539938061) false).map Grid.toRows)
private def box11145_9_gram2_left : Option (Grid 12) := box11145_9_gram2_leftRows.map Grid.ofRows
private theorem box11145_9_gram2_left_eq : splitChild? row11145Orientation.signs box11145_9_gram2_run0 0 0 3 4 (49076539938061) false = box11145_9_gram2_left := by decide +kernel

private def box11145_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_9_gram2_run0 0 0 3 4 (49076539938061) true).map Grid.toRows)
private def box11145_9_gram2_right : Option (Grid 12) := box11145_9_gram2_rightRows.map Grid.ofRows
private theorem box11145_9_gram2_right_eq : splitChild? row11145Orientation.signs box11145_9_gram2_run0 0 0 3 4 (49076539938061) true = box11145_9_gram2_right := by decide +kernel

private def box11145_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_gram2_left.bind (run row11145Orientation.signs 32 0x71b2b17272b1b27172612130321032bab3a9b3a8a287b2942194924382439342726192412130b8a992b53284b2a38273a843b27132402140b19772a4b1949174826474838473a2434031))).map Grid.toRows)
private def box11145_9_gram3_run0 : Option (Grid 12) := box11145_9_gram3_run0Rows.map Grid.ofRows
private theorem box11145_9_gram3_run0_eq : (box11145_9_gram2_left.bind (run row11145Orientation.signs 32 0x71b2b17272b1b27172612130321032bab3a9b3a8a287b2942194924382439342726192412130b8a992b53284b2a38273a843b27132402140b19772a4b1949174826474838473a2434031)) = box11145_9_gram3_run0 := by decide +kernel

private def box11145_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_gram3_run0.bind (run row11145Orientation.signs 5 0x71b2b17272b1b2717261))).map Grid.toRows)
private def box11145_9_gram3_run32 : Option (Grid 12) := box11145_9_gram3_run32Rows.map Grid.ofRows
private theorem box11145_9_gram3_run32_eq : (box11145_9_gram3_run0.bind (run row11145Orientation.signs 5 0x71b2b17272b1b2717261)) = box11145_9_gram3_run32 := by decide +kernel

private theorem box11145_9_gram3_run : box11145_9_gram2_left.bind (run row11145Orientation.signs 37 0x71b2b17272b1b27172612130321032bab3a9b3a8a287b2942194924382439342726192412130b8a992b53284b2a38273a843b27132402140b19772a4b1949174826474838473a2434031) = box11145_9_gram3_run32 :=
  run_from_eq row11145Orientation.signs 32 5 0x71b2b17272b1b27172612130321032bab3a9b3a8a287b2942194924382439342726192412130b8a992b53284b2a38273a843b27132402140b19772a4b1949174826474838473a2434031 box11145_9_gram3_run0_eq (box11145_9_gram3_run32_eq)

def box11145_9_gram3 : Tree 12 := .close 37 0x71b2b17272b1b27172612130321032bab3a9b3a8a287b2942194924382439342726192412130b8a992b53284b2a38273a843b27132402140b19772a4b1949174826474838473a2434031
private theorem box11145_9_gram3_checked : box11145_9_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box11145_9_gram3_run (by decide +kernel)

private def box11145_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_gram2_right.bind (run row11145Orientation.signs 7 0x4280824082308264847380434031))).map Grid.toRows)
private def box11145_9_gram4_run0 : Option (Grid 12) := box11145_9_gram4_run0Rows.map Grid.ofRows
private theorem box11145_9_gram4_run0_eq : (box11145_9_gram2_right.bind (run row11145Orientation.signs 7 0x4280824082308264847380434031)) = box11145_9_gram4_run0 := by decide +kernel

private theorem box11145_9_gram4_run : box11145_9_gram2_right.bind (run row11145Orientation.signs 7 0x4280824082308264847380434031) = box11145_9_gram4_run0 :=
  box11145_9_gram4_run0_eq

def box11145_9_gram4 : Tree 12 := .close 7 0x4280824082308264847380434031
private theorem box11145_9_gram4_checked : box11145_9_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box11145_9_gram4_run (by decide +kernel)

def box11145_9_gram2 : Tree 12 := .split 1 0x8473 3 4 (49076539938061) box11145_9_gram3 box11145_9_gram4
private theorem box11145_9_gram2_checked : box11145_9_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11145_9_gram2_run box11145_9_gram2_left_eq box11145_9_gram2_right_eq box11145_9_gram3_checked box11145_9_gram4_checked

private def box11145_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_gram1_right.bind (run row11145Orientation.signs 1 0x9374))).map Grid.toRows)
private def box11145_9_gram5_run0 : Option (Grid 12) := box11145_9_gram5_run0Rows.map Grid.ofRows
private theorem box11145_9_gram5_run0_eq : (box11145_9_gram1_right.bind (run row11145Orientation.signs 1 0x9374)) = box11145_9_gram5_run0 := by decide +kernel

private theorem box11145_9_gram5_run : box11145_9_gram1_right.bind (run row11145Orientation.signs 1 0x9374) = box11145_9_gram5_run0 :=
  box11145_9_gram5_run0_eq

def box11145_9_gram5 : Tree 12 := .close 1 0x9374
private theorem box11145_9_gram5_checked : box11145_9_gram5.checkToFrom row11145Orientation.signs (fun _ => false) box11145_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_9_gram5_run (by decide +kernel)

def box11145_9_gram1 : Tree 12 := .split 3 0xb3a9b4979374 3 4 (74835673014209) box11145_9_gram2 box11145_9_gram5
private theorem box11145_9_gram1_checked : box11145_9_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_9_gram1_run box11145_9_gram1_left_eq box11145_9_gram1_right_eq box11145_9_gram2_checked box11145_9_gram5_checked

private def box11145_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_gram0_right.bind (run row11145Orientation.signs 10 0x92a392b6a26496bab2a6a674726474bab4a7b476))).map Grid.toRows)
private def box11145_9_gram6_run0 : Option (Grid 12) := box11145_9_gram6_run0Rows.map Grid.ofRows
private theorem box11145_9_gram6_run0_eq : (box11145_9_gram0_right.bind (run row11145Orientation.signs 10 0x92a392b6a26496bab2a6a674726474bab4a7b476)) = box11145_9_gram6_run0 := by decide +kernel

private theorem box11145_9_gram6_run : box11145_9_gram0_right.bind (run row11145Orientation.signs 10 0x92a392b6a26496bab2a6a674726474bab4a7b476) = box11145_9_gram6_run0 :=
  box11145_9_gram6_run0_eq

private def box11145_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_9_gram6_run0 0 0 3 4 (103172542534525) false).map Grid.toRows)
private def box11145_9_gram6_left : Option (Grid 12) := box11145_9_gram6_leftRows.map Grid.ofRows
private theorem box11145_9_gram6_left_eq : splitChild? row11145Orientation.signs box11145_9_gram6_run0 0 0 3 4 (103172542534525) false = box11145_9_gram6_left := by decide +kernel

private def box11145_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_9_gram6_run0 0 0 3 4 (103172542534525) true).map Grid.toRows)
private def box11145_9_gram6_right : Option (Grid 12) := box11145_9_gram6_rightRows.map Grid.ofRows
private theorem box11145_9_gram6_right_eq : splitChild? row11145Orientation.signs box11145_9_gram6_run0 0 0 3 4 (103172542534525) true = box11145_9_gram6_right := by decide +kernel

private def box11145_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_gram6_left.bind (run row11145Orientation.signs 17 0x21b6b194b472b1729172b2717261213032103294b194917292717261213032949342))).map Grid.toRows)
private def box11145_9_gram7_run0 : Option (Grid 12) := box11145_9_gram7_run0Rows.map Grid.ofRows
private theorem box11145_9_gram7_run0_eq : (box11145_9_gram6_left.bind (run row11145Orientation.signs 17 0x21b6b194b472b1729172b2717261213032103294b194917292717261213032949342)) = box11145_9_gram7_run0 := by decide +kernel

private theorem box11145_9_gram7_run : box11145_9_gram6_left.bind (run row11145Orientation.signs 17 0x21b6b194b472b1729172b2717261213032103294b194917292717261213032949342) = box11145_9_gram7_run0 :=
  box11145_9_gram7_run0_eq

def box11145_9_gram7 : Tree 12 := .close 17 0x21b6b194b472b1729172b2717261213032103294b194917292717261213032949342
private theorem box11145_9_gram7_checked : box11145_9_gram7.checkToFrom row11145Orientation.signs (fun _ => false) box11145_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box11145_9_gram7_run (by decide +kernel)

private def box11145_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_9_gram6_right.bind (run row11145Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11145_9_gram8_run0 : Option (Grid 12) := box11145_9_gram8_run0Rows.map Grid.ofRows
private theorem box11145_9_gram8_run0_eq : (box11145_9_gram6_right.bind (run row11145Orientation.signs 1 0x3041)) = box11145_9_gram8_run0 := by decide +kernel

private theorem box11145_9_gram8_run : box11145_9_gram6_right.bind (run row11145Orientation.signs 1 0x3041) = box11145_9_gram8_run0 :=
  box11145_9_gram8_run0_eq

def box11145_9_gram8 : Tree 12 := .close 1 0x3041
private theorem box11145_9_gram8_checked : box11145_9_gram8.checkToFrom row11145Orientation.signs (fun _ => false) box11145_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box11145_9_gram8_run (by decide +kernel)

def box11145_9_gram6 : Tree 12 := .split 10 0x92a392b6a26496bab2a6a674726474bab4a7b476 3 4 (103172542534525) box11145_9_gram7 box11145_9_gram8
private theorem box11145_9_gram6_checked : box11145_9_gram6.checkToFrom row11145Orientation.signs (fun _ => false) box11145_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11145_9_gram6_run box11145_9_gram6_left_eq box11145_9_gram6_right_eq box11145_9_gram7_checked box11145_9_gram8_checked

def box11145_9_gram0 : Tree 12 := .split 23 0x95b7ba97b897a8979387321097ba95ba75a9b3a895b7ba97b897a8979241214097baba97402197bab387b176ba75 4 7 (-122220122147812) box11145_9_gram1 box11145_9_gram6
private theorem box11145_9_gram0_checked : box11145_9_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_9_start = true :=
  Tree.checkToFrom_split_eq box11145_9_gram0_run box11145_9_gram0_left_eq box11145_9_gram0_right_eq box11145_9_gram1_checked box11145_9_gram6_checked

def box11145_9 : CoherenceTree 12 := .box box11145_9_gram0

theorem box11145_9_checked : box11145_9.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11145_9_gram0)
    box11145_9_start_eq box11145_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
