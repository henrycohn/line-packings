module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11137_4_start : Option (Grid 12) := box11137_4_startRows.map Grid.ofRows
private theorem box11137_4_start_eq : (some (angleStart row11137Pattern row11137Cuts (205265626766245, 205635062673177))) = box11137_4_start := by decide +kernel

private def box11137_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_start.bind (run row11137Orientation.signs 16 0x5197a18751a3814343814021b3a895b7b3a753a7ba9782a49384b1849864a083))).map Grid.toRows)
private def box11137_4_gram0_run0 : Option (Grid 12) := box11137_4_gram0_run0Rows.map Grid.ofRows
private theorem box11137_4_gram0_run0_eq : (box11137_4_start.bind (run row11137Orientation.signs 16 0x5197a18751a3814343814021b3a895b7b3a753a7ba9782a49384b1849864a083)) = box11137_4_gram0_run0 := by decide +kernel

private theorem box11137_4_gram0_run : box11137_4_start.bind (run row11137Orientation.signs 16 0x5197a18751a3814343814021b3a895b7b3a753a7ba9782a49384b1849864a083) = box11137_4_gram0_run0 :=
  box11137_4_gram0_run0_eq

private def box11137_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_4_gram0_run0 0 0 1 10 (101128741726382) false).map Grid.toRows)
private def box11137_4_gram0_left : Option (Grid 12) := box11137_4_gram0_leftRows.map Grid.ofRows
private theorem box11137_4_gram0_left_eq : splitChild? row11137Orientation.signs box11137_4_gram0_run0 0 0 1 10 (101128741726382) false = box11137_4_gram0_left := by decide +kernel

private def box11137_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_4_gram0_run0 0 0 1 10 (101128741726382) true).map Grid.toRows)
private def box11137_4_gram0_right : Option (Grid 12) := box11137_4_gram0_rightRows.map Grid.ofRows
private theorem box11137_4_gram0_right_eq : splitChild? row11137Orientation.signs box11137_4_gram0_run0 0 0 1 10 (101128741726382) true = box11137_4_gram0_right := by decide +kernel

private def box11137_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram0_left.bind (run row11137Orientation.signs 32 0xa2102176a2b572b5a1837183a083b2438143b48143818431a0318031321075a9b3a8ba97b197a964a16491a381a371a38143a671a641214093a791a781a74386b17561a4a16471a363a140a1a671a641a031))).map Grid.toRows)
private def box11137_4_gram1_run0 : Option (Grid 12) := box11137_4_gram1_run0Rows.map Grid.ofRows
private theorem box11137_4_gram1_run0_eq : (box11137_4_gram0_left.bind (run row11137Orientation.signs 32 0xa2102176a2b572b5a1837183a083b2438143b48143818431a0318031321075a9b3a8ba97b197a964a16491a381a371a38143a671a641214093a791a781a74386b17561a4a16471a363a140a1a671a641a031)) = box11137_4_gram1_run0 := by decide +kernel

private def box11137_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram1_run0.bind (run row11137Orientation.signs 9 0xa2102176a2b572b5a1837183a083b2438143))).map Grid.toRows)
private def box11137_4_gram1_run32 : Option (Grid 12) := box11137_4_gram1_run32Rows.map Grid.ofRows
private theorem box11137_4_gram1_run32_eq : (box11137_4_gram1_run0.bind (run row11137Orientation.signs 9 0xa2102176a2b572b5a1837183a083b2438143)) = box11137_4_gram1_run32 := by decide +kernel

private theorem box11137_4_gram1_run : box11137_4_gram0_left.bind (run row11137Orientation.signs 41 0xa2102176a2b572b5a1837183a083b2438143b48143818431a0318031321075a9b3a8ba97b197a964a16491a381a371a38143a671a641214093a791a781a74386b17561a4a16471a363a140a1a671a641a031) = box11137_4_gram1_run32 :=
  run_from_eq row11137Orientation.signs 32 9 0xa2102176a2b572b5a1837183a083b2438143b48143818431a0318031321075a9b3a8ba97b197a964a16491a381a371a38143a671a641214093a791a781a74386b17561a4a16471a363a140a1a671a641a031 box11137_4_gram1_run0_eq (box11137_4_gram1_run32_eq)

def box11137_4_gram1 : Tree 12 := .close 41 0xa2102176a2b572b5a1837183a083b2438143b48143818431a0318031321075a9b3a8ba97b197a964a16491a381a371a38143a671a641214093a791a781a74386b17561a4a16471a363a140a1a671a641a031
private theorem box11137_4_gram1_checked : box11137_4_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_4_gram1_run (by decide +kernel)

private def box11137_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram0_right.bind (run row11137Orientation.signs 1 0x81a3))).map Grid.toRows)
private def box11137_4_gram2_run0 : Option (Grid 12) := box11137_4_gram2_run0Rows.map Grid.ofRows
private theorem box11137_4_gram2_run0_eq : (box11137_4_gram0_right.bind (run row11137Orientation.signs 1 0x81a3)) = box11137_4_gram2_run0 := by decide +kernel

private theorem box11137_4_gram2_run : box11137_4_gram0_right.bind (run row11137Orientation.signs 1 0x81a3) = box11137_4_gram2_run0 :=
  box11137_4_gram2_run0_eq

private def box11137_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_4_gram2_run0 0 0 1 10 (137058382551665) false).map Grid.toRows)
private def box11137_4_gram2_left : Option (Grid 12) := box11137_4_gram2_leftRows.map Grid.ofRows
private theorem box11137_4_gram2_left_eq : splitChild? row11137Orientation.signs box11137_4_gram2_run0 0 0 1 10 (137058382551665) false = box11137_4_gram2_left := by decide +kernel

private def box11137_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_4_gram2_run0 0 0 1 10 (137058382551665) true).map Grid.toRows)
private def box11137_4_gram2_right : Option (Grid 12) := box11137_4_gram2_rightRows.map Grid.ofRows
private theorem box11137_4_gram2_right_eq : splitChild? row11137Orientation.signs box11137_4_gram2_run0 0 0 1 10 (137058382551665) true = box11137_4_gram2_right := by decide +kernel

private def box11137_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram2_left.bind (run row11137Orientation.signs 1 0xb175))).map Grid.toRows)
private def box11137_4_gram3_run0 : Option (Grid 12) := box11137_4_gram3_run0Rows.map Grid.ofRows
private theorem box11137_4_gram3_run0_eq : (box11137_4_gram2_left.bind (run row11137Orientation.signs 1 0xb175)) = box11137_4_gram3_run0 := by decide +kernel

private theorem box11137_4_gram3_run : box11137_4_gram2_left.bind (run row11137Orientation.signs 1 0xb175) = box11137_4_gram3_run0 :=
  box11137_4_gram3_run0_eq

private def box11137_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_4_gram3_run0 0 0 1 10 (119093562139023) false).map Grid.toRows)
private def box11137_4_gram3_left : Option (Grid 12) := box11137_4_gram3_leftRows.map Grid.ofRows
private theorem box11137_4_gram3_left_eq : splitChild? row11137Orientation.signs box11137_4_gram3_run0 0 0 1 10 (119093562139023) false = box11137_4_gram3_left := by decide +kernel

private def box11137_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_4_gram3_run0 0 0 1 10 (119093562139023) true).map Grid.toRows)
private def box11137_4_gram3_right : Option (Grid 12) := box11137_4_gram3_rightRows.map Grid.ofRows
private theorem box11137_4_gram3_right_eq : splitChild? row11137Orientation.signs box11137_4_gram3_run0 0 0 1 10 (119093562139023) true = box11137_4_gram3_right := by decide +kernel

private def box11137_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram3_left.bind (run row11137Orientation.signs 10 0x605250a160818671657151a081a771a350a1a031))).map Grid.toRows)
private def box11137_4_gram4_run0 : Option (Grid 12) := box11137_4_gram4_run0Rows.map Grid.ofRows
private theorem box11137_4_gram4_run0_eq : (box11137_4_gram3_left.bind (run row11137Orientation.signs 10 0x605250a160818671657151a081a771a350a1a031)) = box11137_4_gram4_run0 := by decide +kernel

private theorem box11137_4_gram4_run : box11137_4_gram3_left.bind (run row11137Orientation.signs 10 0x605250a160818671657151a081a771a350a1a031) = box11137_4_gram4_run0 :=
  box11137_4_gram4_run0_eq

def box11137_4_gram4 : Tree 12 := .close 10 0x605250a160818671657151a081a771a350a1a031
private theorem box11137_4_gram4_checked : box11137_4_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_4_gram4_run (by decide +kernel)

private def box11137_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram3_right.bind (run row11137Orientation.signs 8 0x72b5b2959286824032104081214081a3))).map Grid.toRows)
private def box11137_4_gram5_run0 : Option (Grid 12) := box11137_4_gram5_run0Rows.map Grid.ofRows
private theorem box11137_4_gram5_run0_eq : (box11137_4_gram3_right.bind (run row11137Orientation.signs 8 0x72b5b2959286824032104081214081a3)) = box11137_4_gram5_run0 := by decide +kernel

private theorem box11137_4_gram5_run : box11137_4_gram3_right.bind (run row11137Orientation.signs 8 0x72b5b2959286824032104081214081a3) = box11137_4_gram5_run0 :=
  box11137_4_gram5_run0_eq

private def box11137_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_4_gram5_run0 0 0 1 10 (128075972345344) false).map Grid.toRows)
private def box11137_4_gram5_left : Option (Grid 12) := box11137_4_gram5_leftRows.map Grid.ofRows
private theorem box11137_4_gram5_left_eq : splitChild? row11137Orientation.signs box11137_4_gram5_run0 0 0 1 10 (128075972345344) false = box11137_4_gram5_left := by decide +kernel

private def box11137_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_4_gram5_run0 0 0 1 10 (128075972345344) true).map Grid.toRows)
private def box11137_4_gram5_right : Option (Grid 12) := box11137_4_gram5_rightRows.map Grid.ofRows
private theorem box11137_4_gram5_right_eq : splitChild? row11137Orientation.signs box11137_4_gram5_run0 0 0 1 10 (128075972345344) true = box11137_4_gram5_right := by decide +kernel

private def box11137_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram5_left.bind (run row11137Orientation.signs 12 0x21a551a4a243543243a1438121305320321081a7217671a3))).map Grid.toRows)
private def box11137_4_gram6_run0 : Option (Grid 12) := box11137_4_gram6_run0Rows.map Grid.ofRows
private theorem box11137_4_gram6_run0_eq : (box11137_4_gram5_left.bind (run row11137Orientation.signs 12 0x21a551a4a243543243a1438121305320321081a7217671a3)) = box11137_4_gram6_run0 := by decide +kernel

private theorem box11137_4_gram6_run : box11137_4_gram5_left.bind (run row11137Orientation.signs 12 0x21a551a4a243543243a1438121305320321081a7217671a3) = box11137_4_gram6_run0 :=
  box11137_4_gram6_run0_eq

def box11137_4_gram6 : Tree 12 := .close 12 0x21a551a4a243543243a1438121305320321081a7217671a3
private theorem box11137_4_gram6_checked : box11137_4_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11137_4_gram6_run (by decide +kernel)

private def box11137_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram5_right.bind (run row11137Orientation.signs 32 0xba83b3a2ba323210a2b521a4b2a3ba83a273b34221303210b2a8b4962176a2b582b572b5b694b243b671824032402130b197b4969164b681408186718571324091a561a4b1a381a343a140a1a671a041a031))).map Grid.toRows)
private def box11137_4_gram7_run0 : Option (Grid 12) := box11137_4_gram7_run0Rows.map Grid.ofRows
private theorem box11137_4_gram7_run0_eq : (box11137_4_gram5_right.bind (run row11137Orientation.signs 32 0xba83b3a2ba323210a2b521a4b2a3ba83a273b34221303210b2a8b4962176a2b582b572b5b694b243b671824032402130b197b4969164b681408186718571324091a561a4b1a381a343a140a1a671a041a031)) = box11137_4_gram7_run0 := by decide +kernel

private def box11137_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram7_run0.bind (run row11137Orientation.signs 9 0xba83b3a2ba323210a2b521a4b2a3ba83a273))).map Grid.toRows)
private def box11137_4_gram7_run32 : Option (Grid 12) := box11137_4_gram7_run32Rows.map Grid.ofRows
private theorem box11137_4_gram7_run32_eq : (box11137_4_gram7_run0.bind (run row11137Orientation.signs 9 0xba83b3a2ba323210a2b521a4b2a3ba83a273)) = box11137_4_gram7_run32 := by decide +kernel

private theorem box11137_4_gram7_run : box11137_4_gram5_right.bind (run row11137Orientation.signs 41 0xba83b3a2ba323210a2b521a4b2a3ba83a273b34221303210b2a8b4962176a2b582b572b5b694b243b671824032402130b197b4969164b681408186718571324091a561a4b1a381a343a140a1a671a041a031) = box11137_4_gram7_run32 :=
  run_from_eq row11137Orientation.signs 32 9 0xba83b3a2ba323210a2b521a4b2a3ba83a273b34221303210b2a8b4962176a2b582b572b5b694b243b671824032402130b197b4969164b681408186718571324091a561a4b1a381a343a140a1a671a041a031 box11137_4_gram7_run0_eq (box11137_4_gram7_run32_eq)

def box11137_4_gram7 : Tree 12 := .close 41 0xba83b3a2ba323210a2b521a4b2a3ba83a273b34221303210b2a8b4962176a2b582b572b5b694b243b671824032402130b197b4969164b681408186718571324091a561a4b1a381a343a140a1a671a041a031
private theorem box11137_4_gram7_checked : box11137_4_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box11137_4_gram7_run (by decide +kernel)

def box11137_4_gram5 : Tree 12 := .split 8 0x72b5b2959286824032104081214081a3 1 10 (128075972345344) box11137_4_gram6 box11137_4_gram7
private theorem box11137_4_gram5_checked : box11137_4_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11137_4_gram5_run box11137_4_gram5_left_eq box11137_4_gram5_right_eq box11137_4_gram6_checked box11137_4_gram7_checked

def box11137_4_gram3 : Tree 12 := .split 1 0xb175 1 10 (119093562139023) box11137_4_gram4 box11137_4_gram5
private theorem box11137_4_gram3_checked : box11137_4_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_4_gram3_run box11137_4_gram3_left_eq box11137_4_gram3_right_eq box11137_4_gram4_checked box11137_4_gram5_checked

private def box11137_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_4_gram2_right.bind (run row11137Orientation.signs 9 0x64b9b6818671b17561a4b1a381a371a3a671))).map Grid.toRows)
private def box11137_4_gram8_run0 : Option (Grid 12) := box11137_4_gram8_run0Rows.map Grid.ofRows
private theorem box11137_4_gram8_run0_eq : (box11137_4_gram2_right.bind (run row11137Orientation.signs 9 0x64b9b6818671b17561a4b1a381a371a3a671)) = box11137_4_gram8_run0 := by decide +kernel

private theorem box11137_4_gram8_run : box11137_4_gram2_right.bind (run row11137Orientation.signs 9 0x64b9b6818671b17561a4b1a381a371a3a671) = box11137_4_gram8_run0 :=
  box11137_4_gram8_run0_eq

def box11137_4_gram8 : Tree 12 := .close 9 0x64b9b6818671b17561a4b1a381a371a3a671
private theorem box11137_4_gram8_checked : box11137_4_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_4_gram8_run (by decide +kernel)

def box11137_4_gram2 : Tree 12 := .split 1 0x81a3 1 10 (137058382551665) box11137_4_gram3 box11137_4_gram8
private theorem box11137_4_gram2_checked : box11137_4_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_4_gram2_run box11137_4_gram2_left_eq box11137_4_gram2_right_eq box11137_4_gram3_checked box11137_4_gram8_checked

def box11137_4_gram0 : Tree 12 := .split 16 0x5197a18751a3814343814021b3a895b7b3a753a7ba9782a49384b1849864a083 1 10 (101128741726382) box11137_4_gram1 box11137_4_gram2
private theorem box11137_4_gram0_checked : box11137_4_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_4_start = true :=
  Tree.checkToFrom_split_eq box11137_4_gram0_run box11137_4_gram0_left_eq box11137_4_gram0_right_eq box11137_4_gram1_checked box11137_4_gram2_checked

def box11137_4 : CoherenceTree 12 := .box box11137_4_gram0

theorem box11137_4_checked : box11137_4.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11137_4_gram0)
    box11137_4_start_eq box11137_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
