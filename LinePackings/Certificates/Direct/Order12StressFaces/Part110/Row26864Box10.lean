module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box26864_10_start : Option (Grid 12) := box26864_10_startRows.map Grid.ofRows
private theorem box26864_10_start_eq : (some (angleStart row26864Pattern row26864Cuts (207482242207841, 207851678114774))) = box26864_10_start := by decide +kernel

private def box26864_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_start.bind (run row26864Orientation.signs 7 0xa081823090438043804121303210))).map Grid.toRows)
private def box26864_10_gram0_run0 : Option (Grid 12) := box26864_10_gram0_run0Rows.map Grid.ofRows
private theorem box26864_10_gram0_run0_eq : (box26864_10_start.bind (run row26864Orientation.signs 7 0xa081823090438043804121303210)) = box26864_10_gram0_run0 := by decide +kernel

private theorem box26864_10_gram0_run : box26864_10_start.bind (run row26864Orientation.signs 7 0xa081823090438043804121303210) = box26864_10_gram0_run0 :=
  box26864_10_gram0_run0_eq

private def box26864_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram0_run0 0 0 1 7 (-43920546394581) false).map Grid.toRows)
private def box26864_10_gram0_left : Option (Grid 12) := box26864_10_gram0_leftRows.map Grid.ofRows
private theorem box26864_10_gram0_left_eq : splitChild? row26864Orientation.signs box26864_10_gram0_run0 0 0 1 7 (-43920546394581) false = box26864_10_gram0_left := by decide +kernel

private def box26864_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram0_run0 0 0 1 7 (-43920546394581) true).map Grid.toRows)
private def box26864_10_gram0_right : Option (Grid 12) := box26864_10_gram0_rightRows.map Grid.ofRows
private theorem box26864_10_gram0_right_eq : splitChild? row26864Orientation.signs box26864_10_gram0_run0 0 0 1 7 (-43920546394581) true = box26864_10_gram0_right := by decide +kernel

private def box26864_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_10_gram1_run0 : Option (Grid 12) := box26864_10_gram1_run0Rows.map Grid.ofRows
private theorem box26864_10_gram1_run0_eq : (box26864_10_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_10_gram1_run0 := by decide +kernel

private theorem box26864_10_gram1_run : box26864_10_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_10_gram1_run0 :=
  box26864_10_gram1_run0_eq

private def box26864_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram1_run0 0 0 1 10 (103361440677754) false).map Grid.toRows)
private def box26864_10_gram1_left : Option (Grid 12) := box26864_10_gram1_leftRows.map Grid.ofRows
private theorem box26864_10_gram1_left_eq : splitChild? row26864Orientation.signs box26864_10_gram1_run0 0 0 1 10 (103361440677754) false = box26864_10_gram1_left := by decide +kernel

private def box26864_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram1_run0 0 0 1 10 (103361440677754) true).map Grid.toRows)
private def box26864_10_gram1_right : Option (Grid 12) := box26864_10_gram1_rightRows.map Grid.ofRows
private theorem box26864_10_gram1_right_eq : splitChild? row26864Orientation.signs box26864_10_gram1_run0 0 0 1 10 (103361440677754) true = box26864_10_gram1_right := by decide +kernel

private theorem box26864_10_gram2_run : box26864_10_gram1_left.bind (run row26864Orientation.signs 0 0x0) = box26864_10_gram1_left :=
  run_from_zero row26864Orientation.signs 0 box26864_10_gram1_left

private def box26864_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram1_left 0 0 1 7 (-104222482251482) false).map Grid.toRows)
private def box26864_10_gram2_left : Option (Grid 12) := box26864_10_gram2_leftRows.map Grid.ofRows
private theorem box26864_10_gram2_left_eq : splitChild? row26864Orientation.signs box26864_10_gram1_left 0 0 1 7 (-104222482251482) false = box26864_10_gram2_left := by decide +kernel

private def box26864_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram1_left 0 0 1 7 (-104222482251482) true).map Grid.toRows)
private def box26864_10_gram2_right : Option (Grid 12) := box26864_10_gram2_rightRows.map Grid.ofRows
private theorem box26864_10_gram2_right_eq : splitChild? row26864Orientation.signs box26864_10_gram1_left 0 0 1 7 (-104222482251482) true = box26864_10_gram2_right := by decide +kernel

private def box26864_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram2_left.bind (run row26864Orientation.signs 32 0x74a99084a970987090849870a2879084987042317480a974748187a074a0a480a081a04174a991a7a974a0828230321074a9218082303210a287218082304210321071802180827090727081))).map Grid.toRows)
private def box26864_10_gram3_run0 : Option (Grid 12) := box26864_10_gram3_run0Rows.map Grid.ofRows
private theorem box26864_10_gram3_run0_eq : (box26864_10_gram2_left.bind (run row26864Orientation.signs 32 0x74a99084a970987090849870a2879084987042317480a974748187a074a0a480a081a04174a991a7a974a0828230321074a9218082303210a287218082304210321071802180827090727081)) = box26864_10_gram3_run0 := by decide +kernel

private def box26864_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram3_run0.bind (run row26864Orientation.signs 6 0x74a99084a970987090849870))).map Grid.toRows)
private def box26864_10_gram3_run32 : Option (Grid 12) := box26864_10_gram3_run32Rows.map Grid.ofRows
private theorem box26864_10_gram3_run32_eq : (box26864_10_gram3_run0.bind (run row26864Orientation.signs 6 0x74a99084a970987090849870)) = box26864_10_gram3_run32 := by decide +kernel

private theorem box26864_10_gram3_run : box26864_10_gram2_left.bind (run row26864Orientation.signs 38 0x74a99084a970987090849870a2879084987042317480a974748187a074a0a480a081a04174a991a7a974a0828230321074a9218082303210a287218082304210321071802180827090727081) = box26864_10_gram3_run32 :=
  run_from_eq row26864Orientation.signs 32 6 0x74a99084a970987090849870a2879084987042317480a974748187a074a0a480a081a04174a991a7a974a0828230321074a9218082303210a287218082304210321071802180827090727081 box26864_10_gram3_run0_eq (box26864_10_gram3_run32_eq)

private def box26864_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram3_run32 0 0 1 10 (63883579771002) false).map Grid.toRows)
private def box26864_10_gram3_left : Option (Grid 12) := box26864_10_gram3_leftRows.map Grid.ofRows
private theorem box26864_10_gram3_left_eq : splitChild? row26864Orientation.signs box26864_10_gram3_run32 0 0 1 10 (63883579771002) false = box26864_10_gram3_left := by decide +kernel

private def box26864_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram3_run32 0 0 1 10 (63883579771002) true).map Grid.toRows)
private def box26864_10_gram3_right : Option (Grid 12) := box26864_10_gram3_rightRows.map Grid.ofRows
private theorem box26864_10_gram3_right_eq : splitChild? row26864Orientation.signs box26864_10_gram3_run32 0 0 1 10 (63883579771002) true = box26864_10_gram3_right := by decide +kernel

private def box26864_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram3_left.bind (run row26864Orientation.signs 17 0x9872984292818231423187a0218098709840824090a7429791a487a192a1a0819140))).map Grid.toRows)
private def box26864_10_gram4_run0 : Option (Grid 12) := box26864_10_gram4_run0Rows.map Grid.ofRows
private theorem box26864_10_gram4_run0_eq : (box26864_10_gram3_left.bind (run row26864Orientation.signs 17 0x9872984292818231423187a0218098709840824090a7429791a487a192a1a0819140)) = box26864_10_gram4_run0 := by decide +kernel

private theorem box26864_10_gram4_run : box26864_10_gram3_left.bind (run row26864Orientation.signs 17 0x9872984292818231423187a0218098709840824090a7429791a487a192a1a0819140) = box26864_10_gram4_run0 :=
  box26864_10_gram4_run0_eq

def box26864_10_gram4 : Tree 12 := .close 17 0x9872984292818231423187a0218098709840824090a7429791a487a192a1a0819140
private theorem box26864_10_gram4_checked : box26864_10_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_10_gram4_run (by decide +kernel)

private def box26864_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram3_right.bind (run row26864Orientation.signs 12 0x4297423174a0a480928021808240429792a3a381a081a341))).map Grid.toRows)
private def box26864_10_gram5_run0 : Option (Grid 12) := box26864_10_gram5_run0Rows.map Grid.ofRows
private theorem box26864_10_gram5_run0_eq : (box26864_10_gram3_right.bind (run row26864Orientation.signs 12 0x4297423174a0a480928021808240429792a3a381a081a341)) = box26864_10_gram5_run0 := by decide +kernel

private theorem box26864_10_gram5_run : box26864_10_gram3_right.bind (run row26864Orientation.signs 12 0x4297423174a0a480928021808240429792a3a381a081a341) = box26864_10_gram5_run0 :=
  box26864_10_gram5_run0_eq

def box26864_10_gram5 : Tree 12 := .close 12 0x4297423174a0a480928021808240429792a3a381a081a341
private theorem box26864_10_gram5_checked : box26864_10_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_10_gram5_run (by decide +kernel)

def box26864_10_gram3 : Tree 12 := .split 38 0x74a99084a970987090849870a2879084987042317480a974748187a074a0a480a081a04174a991a7a974a0828230321074a9218082303210a287218082304210321071802180827090727081 1 10 (63883579771002) box26864_10_gram4 box26864_10_gram5
private theorem box26864_10_gram3_checked : box26864_10_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_10_gram3_run box26864_10_gram3_left_eq box26864_10_gram3_right_eq box26864_10_gram4_checked box26864_10_gram5_checked

private theorem box26864_10_gram6_run : box26864_10_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_10_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_10_gram2_right

private def box26864_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram2_right 0 0 1 10 (63883579771002) false).map Grid.toRows)
private def box26864_10_gram6_left : Option (Grid 12) := box26864_10_gram6_leftRows.map Grid.ofRows
private theorem box26864_10_gram6_left_eq : splitChild? row26864Orientation.signs box26864_10_gram2_right 0 0 1 10 (63883579771002) false = box26864_10_gram6_left := by decide +kernel

private def box26864_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram2_right 0 0 1 10 (63883579771002) true).map Grid.toRows)
private def box26864_10_gram6_right : Option (Grid 12) := box26864_10_gram6_rightRows.map Grid.ofRows
private theorem box26864_10_gram6_right_eq : splitChild? row26864Orientation.signs box26864_10_gram2_right 0 0 1 10 (63883579771002) true = box26864_10_gram6_right := by decide +kernel

private def box26864_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram6_left.bind (run row26864Orientation.signs 32 0x908790a4a9719180a94098409072928191809870984090a49174907292a1a97174a9a287a97491747480218082708230321074a998a491a4a9747481708182a0a480218074a9a98387a182a1a381a081a051a341))).map Grid.toRows)
private def box26864_10_gram7_run0 : Option (Grid 12) := box26864_10_gram7_run0Rows.map Grid.ofRows
private theorem box26864_10_gram7_run0_eq : (box26864_10_gram6_left.bind (run row26864Orientation.signs 32 0x908790a4a9719180a94098409072928191809870984090a49174907292a1a97174a9a287a97491747480218082708230321074a998a491a4a9747481708182a0a480218074a9a98387a182a1a381a081a051a341)) = box26864_10_gram7_run0 := by decide +kernel

private def box26864_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram7_run0.bind (run row26864Orientation.signs 10 0x908790a4a9719180a94098409072928191809870))).map Grid.toRows)
private def box26864_10_gram7_run32 : Option (Grid 12) := box26864_10_gram7_run32Rows.map Grid.ofRows
private theorem box26864_10_gram7_run32_eq : (box26864_10_gram7_run0.bind (run row26864Orientation.signs 10 0x908790a4a9719180a94098409072928191809870)) = box26864_10_gram7_run32 := by decide +kernel

private theorem box26864_10_gram7_run : box26864_10_gram6_left.bind (run row26864Orientation.signs 42 0x908790a4a9719180a94098409072928191809870984090a49174907292a1a97174a9a287a97491747480218082708230321074a998a491a4a9747481708182a0a480218074a9a98387a182a1a381a081a051a341) = box26864_10_gram7_run32 :=
  run_from_eq row26864Orientation.signs 32 10 0x908790a4a9719180a94098409072928191809870984090a49174907292a1a97174a9a287a97491747480218082708230321074a998a491a4a9747481708182a0a480218074a9a98387a182a1a381a081a051a341 box26864_10_gram7_run0_eq (box26864_10_gram7_run32_eq)

def box26864_10_gram7 : Tree 12 := .close 42 0x908790a4a9719180a94098409072928191809870984090a49174907292a1a97174a9a287a97491747480218082708230321074a998a491a4a9747481708182a0a480218074a9a98387a182a1a381a081a051a341
private theorem box26864_10_gram7_checked : box26864_10_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box26864_10_gram7_run (by decide +kernel)

private def box26864_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram6_right.bind (run row26864Orientation.signs 16 0x21808230321021808230321098a491a487a187a082a0a480218082a1a081a051))).map Grid.toRows)
private def box26864_10_gram8_run0 : Option (Grid 12) := box26864_10_gram8_run0Rows.map Grid.ofRows
private theorem box26864_10_gram8_run0_eq : (box26864_10_gram6_right.bind (run row26864Orientation.signs 16 0x21808230321021808230321098a491a487a187a082a0a480218082a1a081a051)) = box26864_10_gram8_run0 := by decide +kernel

private theorem box26864_10_gram8_run : box26864_10_gram6_right.bind (run row26864Orientation.signs 16 0x21808230321021808230321098a491a487a187a082a0a480218082a1a081a051) = box26864_10_gram8_run0 :=
  box26864_10_gram8_run0_eq

private def box26864_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram8_run0 0 0 1 7 (-74071514323032) false).map Grid.toRows)
private def box26864_10_gram8_left : Option (Grid 12) := box26864_10_gram8_leftRows.map Grid.ofRows
private theorem box26864_10_gram8_left_eq : splitChild? row26864Orientation.signs box26864_10_gram8_run0 0 0 1 7 (-74071514323032) false = box26864_10_gram8_left := by decide +kernel

private def box26864_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram8_run0 0 0 1 7 (-74071514323032) true).map Grid.toRows)
private def box26864_10_gram8_right : Option (Grid 12) := box26864_10_gram8_rightRows.map Grid.ofRows
private theorem box26864_10_gram8_right_eq : splitChild? row26864Orientation.signs box26864_10_gram8_run0 0 0 1 7 (-74071514323032) true = box26864_10_gram8_right := by decide +kernel

private def box26864_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram8_left.bind (run row26864Orientation.signs 20 0x907490729281708187907490984090a4709490729281a97174a9a97491747481708174a987a1a971))).map Grid.toRows)
private def box26864_10_gram9_run0 : Option (Grid 12) := box26864_10_gram9_run0Rows.map Grid.ofRows
private theorem box26864_10_gram9_run0_eq : (box26864_10_gram8_left.bind (run row26864Orientation.signs 20 0x907490729281708187907490984090a4709490729281a97174a9a97491747481708174a987a1a971)) = box26864_10_gram9_run0 := by decide +kernel

private theorem box26864_10_gram9_run : box26864_10_gram8_left.bind (run row26864Orientation.signs 20 0x907490729281708187907490984090a4709490729281a97174a9a97491747481708174a987a1a971) = box26864_10_gram9_run0 :=
  box26864_10_gram9_run0_eq

def box26864_10_gram9 : Tree 12 := .close 20 0x907490729281708187907490984090a4709490729281a97174a9a97491747481708174a987a1a971
private theorem box26864_10_gram9_checked : box26864_10_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box26864_10_gram9_run (by decide +kernel)

private def box26864_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram8_right.bind (run row26864Orientation.signs 16 0x8197719491809840907292819041918098409072748192817081917487a17481))).map Grid.toRows)
private def box26864_10_gram10_run0 : Option (Grid 12) := box26864_10_gram10_run0Rows.map Grid.ofRows
private theorem box26864_10_gram10_run0_eq : (box26864_10_gram8_right.bind (run row26864Orientation.signs 16 0x8197719491809840907292819041918098409072748192817081917487a17481)) = box26864_10_gram10_run0 := by decide +kernel

private theorem box26864_10_gram10_run : box26864_10_gram8_right.bind (run row26864Orientation.signs 16 0x8197719491809840907292819041918098409072748192817081917487a17481) = box26864_10_gram10_run0 :=
  box26864_10_gram10_run0_eq

def box26864_10_gram10 : Tree 12 := .close 16 0x8197719491809840907292819041918098409072748192817081917487a17481
private theorem box26864_10_gram10_checked : box26864_10_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box26864_10_gram10_run (by decide +kernel)

def box26864_10_gram8 : Tree 12 := .split 16 0x21808230321021808230321098a491a487a187a082a0a480218082a1a081a051 1 7 (-74071514323032) box26864_10_gram9 box26864_10_gram10
private theorem box26864_10_gram8_checked : box26864_10_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_10_gram8_run box26864_10_gram8_left_eq box26864_10_gram8_right_eq box26864_10_gram9_checked box26864_10_gram10_checked

def box26864_10_gram6 : Tree 12 := .split 0 0x0 1 10 (63883579771002) box26864_10_gram7 box26864_10_gram8
private theorem box26864_10_gram6_checked : box26864_10_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_10_gram6_run box26864_10_gram6_left_eq box26864_10_gram6_right_eq box26864_10_gram7_checked box26864_10_gram8_checked

def box26864_10_gram2 : Tree 12 := .split 0 0x0 1 7 (-104222482251482) box26864_10_gram3 box26864_10_gram6
private theorem box26864_10_gram2_checked : box26864_10_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_10_gram2_run box26864_10_gram2_left_eq box26864_10_gram2_right_eq box26864_10_gram3_checked box26864_10_gram6_checked

private def box26864_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram1_right.bind (run row26864Orientation.signs 13 0x10a550a4a154a05454a354a1a381a184a084a35454a1a451a041))).map Grid.toRows)
private def box26864_10_gram11_run0 : Option (Grid 12) := box26864_10_gram11_run0Rows.map Grid.ofRows
private theorem box26864_10_gram11_run0_eq : (box26864_10_gram1_right.bind (run row26864Orientation.signs 13 0x10a550a4a154a05454a354a1a381a184a084a35454a1a451a041)) = box26864_10_gram11_run0 := by decide +kernel

private theorem box26864_10_gram11_run : box26864_10_gram1_right.bind (run row26864Orientation.signs 13 0x10a550a4a154a05454a354a1a381a184a084a35454a1a451a041) = box26864_10_gram11_run0 :=
  box26864_10_gram11_run0_eq

def box26864_10_gram11 : Tree 12 := .close 13 0x10a550a4a154a05454a354a1a381a184a084a35454a1a451a041
private theorem box26864_10_gram11_checked : box26864_10_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_10_gram11_run (by decide +kernel)

def box26864_10_gram1 : Tree 12 := .split 2 0x87407081 1 10 (103361440677754) box26864_10_gram2 box26864_10_gram11
private theorem box26864_10_gram1_checked : box26864_10_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_10_gram1_run box26864_10_gram1_left_eq box26864_10_gram1_right_eq box26864_10_gram2_checked box26864_10_gram11_checked

private def box26864_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram0_right.bind (run row26864Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box26864_10_gram12_run0 : Option (Grid 12) := box26864_10_gram12_run0Rows.map Grid.ofRows
private theorem box26864_10_gram12_run0_eq : (box26864_10_gram0_right.bind (run row26864Orientation.signs 1 0x71a4)) = box26864_10_gram12_run0 := by decide +kernel

private theorem box26864_10_gram12_run : box26864_10_gram0_right.bind (run row26864Orientation.signs 1 0x71a4) = box26864_10_gram12_run0 :=
  box26864_10_gram12_run0_eq

private def box26864_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram12_run0 0 0 1 7 (16826225555693) false).map Grid.toRows)
private def box26864_10_gram12_left : Option (Grid 12) := box26864_10_gram12_leftRows.map Grid.ofRows
private theorem box26864_10_gram12_left_eq : splitChild? row26864Orientation.signs box26864_10_gram12_run0 0 0 1 7 (16826225555693) false = box26864_10_gram12_left := by decide +kernel

private def box26864_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram12_run0 0 0 1 7 (16826225555693) true).map Grid.toRows)
private def box26864_10_gram12_right : Option (Grid 12) := box26864_10_gram12_rightRows.map Grid.ofRows
private theorem box26864_10_gram12_right_eq : splitChild? row26864Orientation.signs box26864_10_gram12_run0 0 0 1 7 (16826225555693) true = box26864_10_gram12_right := by decide +kernel

private def box26864_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram12_left.bind (run row26864Orientation.signs 13 0xa287a18082303210218082a0823032109174a072748170818741))).map Grid.toRows)
private def box26864_10_gram13_run0 : Option (Grid 12) := box26864_10_gram13_run0Rows.map Grid.ofRows
private theorem box26864_10_gram13_run0_eq : (box26864_10_gram12_left.bind (run row26864Orientation.signs 13 0xa287a18082303210218082a0823032109174a072748170818741)) = box26864_10_gram13_run0 := by decide +kernel

private theorem box26864_10_gram13_run : box26864_10_gram12_left.bind (run row26864Orientation.signs 13 0xa287a18082303210218082a0823032109174a072748170818741) = box26864_10_gram13_run0 :=
  box26864_10_gram13_run0_eq

private def box26864_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram13_run0 0 0 1 10 (83678155857954) false).map Grid.toRows)
private def box26864_10_gram13_left : Option (Grid 12) := box26864_10_gram13_leftRows.map Grid.ofRows
private theorem box26864_10_gram13_left_eq : splitChild? row26864Orientation.signs box26864_10_gram13_run0 0 0 1 10 (83678155857954) false = box26864_10_gram13_left := by decide +kernel

private def box26864_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram13_run0 0 0 1 10 (83678155857954) true).map Grid.toRows)
private def box26864_10_gram13_right : Option (Grid 12) := box26864_10_gram13_rightRows.map Grid.ofRows
private theorem box26864_10_gram13_right_eq : splitChild? row26864Orientation.signs box26864_10_gram13_run0 0 0 1 10 (83678155857954) true = box26864_10_gram13_right := by decide +kernel

private def box26864_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram13_left.bind (run row26864Orientation.signs 14 0x82a0a271218082a0a271218098a491a4ba5382a0a480a38087a1a081))).map Grid.toRows)
private def box26864_10_gram14_run0 : Option (Grid 12) := box26864_10_gram14_run0Rows.map Grid.ofRows
private theorem box26864_10_gram14_run0_eq : (box26864_10_gram13_left.bind (run row26864Orientation.signs 14 0x82a0a271218082a0a271218098a491a4ba5382a0a480a38087a1a081)) = box26864_10_gram14_run0 := by decide +kernel

private theorem box26864_10_gram14_run : box26864_10_gram13_left.bind (run row26864Orientation.signs 14 0x82a0a271218082a0a271218098a491a4ba5382a0a480a38087a1a081) = box26864_10_gram14_run0 :=
  box26864_10_gram14_run0_eq

private def box26864_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram14_run0 0 0 1 7 (-13547160419444) false).map Grid.toRows)
private def box26864_10_gram14_left : Option (Grid 12) := box26864_10_gram14_leftRows.map Grid.ofRows
private theorem box26864_10_gram14_left_eq : splitChild? row26864Orientation.signs box26864_10_gram14_run0 0 0 1 7 (-13547160419444) false = box26864_10_gram14_left := by decide +kernel

private def box26864_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_10_gram14_run0 0 0 1 7 (-13547160419444) true).map Grid.toRows)
private def box26864_10_gram14_right : Option (Grid 12) := box26864_10_gram14_rightRows.map Grid.ofRows
private theorem box26864_10_gram14_right_eq : splitChild? row26864Orientation.signs box26864_10_gram14_run0 0 0 1 7 (-13547160419444) true = box26864_10_gram14_right := by decide +kernel

private def box26864_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram14_left.bind (run row26864Orientation.signs 29 0xa072a04242a0a240a4974297a27192a0a980218098409072748190817081a97192a082a0918098409174907287a192a174817081a971a2712180))).map Grid.toRows)
private def box26864_10_gram15_run0 : Option (Grid 12) := box26864_10_gram15_run0Rows.map Grid.ofRows
private theorem box26864_10_gram15_run0_eq : (box26864_10_gram14_left.bind (run row26864Orientation.signs 29 0xa072a04242a0a240a4974297a27192a0a980218098409072748190817081a97192a082a0918098409174907287a192a174817081a971a2712180)) = box26864_10_gram15_run0 := by decide +kernel

private theorem box26864_10_gram15_run : box26864_10_gram14_left.bind (run row26864Orientation.signs 29 0xa072a04242a0a240a4974297a27192a0a980218098409072748190817081a97192a082a0918098409174907287a192a174817081a971a2712180) = box26864_10_gram15_run0 :=
  box26864_10_gram15_run0_eq

def box26864_10_gram15 : Tree 12 := .close 29 0xa072a04242a0a240a4974297a27192a0a980218098409072748190817081a97192a082a0918098409174907287a192a174817081a971a2712180
private theorem box26864_10_gram15_checked : box26864_10_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box26864_10_gram15_run (by decide +kernel)

private def box26864_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram14_right.bind (run row26864Orientation.signs 32 0x821021a8a29782b6b296b986a974b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986907290819271984192a082a08690a98098409140907292819081a271984191802180984091749072607292a174817081a971a271903182a021809174a07287a174817081a2718271))).map Grid.toRows)
private def box26864_10_gram16_run0 : Option (Grid 12) := box26864_10_gram16_run0Rows.map Grid.ofRows
private theorem box26864_10_gram16_run0_eq : (box26864_10_gram14_right.bind (run row26864Orientation.signs 32 0x821021a8a29782b6b296b986a974b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986907290819271984192a082a08690a98098409140907292819081a271984191802180984091749072607292a174817081a971a271903182a021809174a07287a174817081a2718271)) = box26864_10_gram16_run0 := by decide +kernel

private def box26864_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram16_run0.bind (run row26864Orientation.signs 27 0x821021a8a29782b6b296b986a974b2938692b962927182719341a9803280218098409140b2a8a297b2968296b9869072908192719841))).map Grid.toRows)
private def box26864_10_gram16_run32 : Option (Grid 12) := box26864_10_gram16_run32Rows.map Grid.ofRows
private theorem box26864_10_gram16_run32_eq : (box26864_10_gram16_run0.bind (run row26864Orientation.signs 27 0x821021a8a29782b6b296b986a974b2938692b962927182719341a9803280218098409140b2a8a297b2968296b9869072908192719841)) = box26864_10_gram16_run32 := by decide +kernel

private theorem box26864_10_gram16_run : box26864_10_gram14_right.bind (run row26864Orientation.signs 59 0x821021a8a29782b6b296b986a974b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986907290819271984192a082a08690a98098409140907292819081a271984191802180984091749072607292a174817081a971a271903182a021809174a07287a174817081a2718271) = box26864_10_gram16_run32 :=
  run_from_eq row26864Orientation.signs 32 27 0x821021a8a29782b6b296b986a974b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986907290819271984192a082a08690a98098409140907292819081a271984191802180984091749072607292a174817081a971a271903182a021809174a07287a174817081a2718271 box26864_10_gram16_run0_eq (box26864_10_gram16_run32_eq)

def box26864_10_gram16 : Tree 12 := .close 59 0x821021a8a29782b6b296b986a974b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986907290819271984192a082a08690a98098409140907292819081a271984191802180984091749072607292a174817081a971a271903182a021809174a07287a174817081a2718271
private theorem box26864_10_gram16_checked : box26864_10_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_10_gram16_run (by decide +kernel)

def box26864_10_gram14 : Tree 12 := .split 14 0x82a0a271218082a0a271218098a491a4ba5382a0a480a38087a1a081 1 7 (-13547160419444) box26864_10_gram15 box26864_10_gram16
private theorem box26864_10_gram14_checked : box26864_10_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box26864_10_gram14_run box26864_10_gram14_left_eq box26864_10_gram14_right_eq box26864_10_gram15_checked box26864_10_gram16_checked

private def box26864_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram13_right.bind (run row26864Orientation.signs 29 0xb296b962b98192819180218098408230b2103210b0849174907282b174a1b481b281b081b431923182a02180b1a591a470a282a1ba81a081a451))).map Grid.toRows)
private def box26864_10_gram17_run0 : Option (Grid 12) := box26864_10_gram17_run0Rows.map Grid.ofRows
private theorem box26864_10_gram17_run0_eq : (box26864_10_gram13_right.bind (run row26864Orientation.signs 29 0xb296b962b98192819180218098408230b2103210b0849174907282b174a1b481b281b081b431923182a02180b1a591a470a282a1ba81a081a451)) = box26864_10_gram17_run0 := by decide +kernel

private theorem box26864_10_gram17_run : box26864_10_gram13_right.bind (run row26864Orientation.signs 29 0xb296b962b98192819180218098408230b2103210b0849174907282b174a1b481b281b081b431923182a02180b1a591a470a282a1ba81a081a451) = box26864_10_gram17_run0 :=
  box26864_10_gram17_run0_eq

def box26864_10_gram17 : Tree 12 := .close 29 0xb296b962b98192819180218098408230b2103210b0849174907282b174a1b481b281b081b431923182a02180b1a591a470a282a1ba81a081a451
private theorem box26864_10_gram17_checked : box26864_10_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box26864_10_gram17_run (by decide +kernel)

def box26864_10_gram13 : Tree 12 := .split 13 0xa287a18082303210218082a0823032109174a072748170818741 1 10 (83678155857954) box26864_10_gram14 box26864_10_gram17
private theorem box26864_10_gram13_checked : box26864_10_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box26864_10_gram13_run box26864_10_gram13_left_eq box26864_10_gram13_right_eq box26864_10_gram14_checked box26864_10_gram17_checked

private def box26864_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram12_right.bind (run row26864Orientation.signs 32 0x60846493869263926092907260729281328190819841934121809840914063208210321021a78296917470a2769290726072748192819081a2719841a1809180218098407140821021a7917470a2a072907292a174817081a971a2718271984187419031a1807180218082a7a28791a4a9749174a07287a174817081a9718271874182303210))).map Grid.toRows)
private def box26864_10_gram18_run0 : Option (Grid 12) := box26864_10_gram18_run0Rows.map Grid.ofRows
private theorem box26864_10_gram18_run0_eq : (box26864_10_gram12_right.bind (run row26864Orientation.signs 32 0x60846493869263926092907260729281328190819841934121809840914063208210321021a78296917470a2769290726072748192819081a2719841a1809180218098407140821021a7917470a2a072907292a174817081a971a2718271984187419031a1807180218082a7a28791a4a9749174a07287a174817081a9718271874182303210)) = box26864_10_gram18_run0 := by decide +kernel

private def box26864_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram18_run0.bind (run row26864Orientation.signs 32 0x60846493869263926092907260729281328190819841934121809840914063208210321021a78296917470a2769290726072748192819081a2719841a1809180218098407140))).map Grid.toRows)
private def box26864_10_gram18_run32 : Option (Grid 12) := box26864_10_gram18_run32Rows.map Grid.ofRows
private theorem box26864_10_gram18_run32_eq : (box26864_10_gram18_run0.bind (run row26864Orientation.signs 32 0x60846493869263926092907260729281328190819841934121809840914063208210321021a78296917470a2769290726072748192819081a2719841a1809180218098407140)) = box26864_10_gram18_run32 := by decide +kernel

private def box26864_10_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_10_gram18_run32.bind (run row26864Orientation.signs 3 0x608464938692))).map Grid.toRows)
private def box26864_10_gram18_run64 : Option (Grid 12) := box26864_10_gram18_run64Rows.map Grid.ofRows
private theorem box26864_10_gram18_run64_eq : (box26864_10_gram18_run32.bind (run row26864Orientation.signs 3 0x608464938692)) = box26864_10_gram18_run64 := by decide +kernel

private theorem box26864_10_gram18_run : box26864_10_gram12_right.bind (run row26864Orientation.signs 67 0x60846493869263926092907260729281328190819841934121809840914063208210321021a78296917470a2769290726072748192819081a2719841a1809180218098407140821021a7917470a2a072907292a174817081a971a2718271984187419031a1807180218082a7a28791a4a9749174a07287a174817081a9718271874182303210) = box26864_10_gram18_run64 :=
  run_from_eq row26864Orientation.signs 32 35 0x60846493869263926092907260729281328190819841934121809840914063208210321021a78296917470a2769290726072748192819081a2719841a1809180218098407140821021a7917470a2a072907292a174817081a971a2718271984187419031a1807180218082a7a28791a4a9749174a07287a174817081a9718271874182303210 box26864_10_gram18_run0_eq (run_from_eq row26864Orientation.signs 32 3 0x60846493869263926092907260729281328190819841934121809840914063208210321021a78296917470a2769290726072748192819081a2719841a1809180218098407140 box26864_10_gram18_run32_eq (box26864_10_gram18_run64_eq))

def box26864_10_gram18 : Tree 12 := .close 67 0x60846493869263926092907260729281328190819841934121809840914063208210321021a78296917470a2769290726072748192819081a2719841a1809180218098407140821021a7917470a2a072907292a174817081a971a2718271984187419031a1807180218082a7a28791a4a9749174a07287a174817081a9718271874182303210
private theorem box26864_10_gram18_checked : box26864_10_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_10_gram18_run (by decide +kernel)

def box26864_10_gram12 : Tree 12 := .split 1 0x71a4 1 7 (16826225555693) box26864_10_gram13 box26864_10_gram18
private theorem box26864_10_gram12_checked : box26864_10_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_10_gram12_run box26864_10_gram12_left_eq box26864_10_gram12_right_eq box26864_10_gram13_checked box26864_10_gram18_checked

def box26864_10_gram0 : Tree 12 := .split 7 0xa081823090438043804121303210 1 7 (-43920546394581) box26864_10_gram1 box26864_10_gram12
private theorem box26864_10_gram0_checked : box26864_10_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_10_start = true :=
  Tree.checkToFrom_split_eq box26864_10_gram0_run box26864_10_gram0_left_eq box26864_10_gram0_right_eq box26864_10_gram1_checked box26864_10_gram12_checked

def box26864_10 : CoherenceTree 12 := .box box26864_10_gram0

theorem box26864_10_checked : box26864_10.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26864_10_gram0)
    box26864_10_start_eq box26864_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
