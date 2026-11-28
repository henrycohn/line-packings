module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram236_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351))).map Grid.toRows)
private def box27686_7_gram312_run0 : Option (Grid 12) := box27686_7_gram312_run0Rows.map Grid.ofRows
private theorem box27686_7_gram312_run0_eq : (box27686_7_gram236_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351)) = box27686_7_gram312_run0 := by decide +kernel

private theorem box27686_7_gram312_run : box27686_7_gram236_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351) = box27686_7_gram312_run0 :=
  box27686_7_gram312_run0_eq

private def box27686_7_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram312_run0 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram312_left : Option (Grid 12) := box27686_7_gram312_leftRows.map Grid.ofRows
private theorem box27686_7_gram312_left_eq : splitChild? row27686Orientation.signs box27686_7_gram312_run0 0 0 3 7 (-11866337580396) false = box27686_7_gram312_left := by decide +kernel

private def box27686_7_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram312_run0 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram312_right : Option (Grid 12) := box27686_7_gram312_rightRows.map Grid.ofRows
private theorem box27686_7_gram312_right_eq : splitChild? row27686Orientation.signs box27686_7_gram312_run0 0 0 3 7 (-11866337580396) true = box27686_7_gram312_right := by decide +kernel

private def box27686_7_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram312_left.bind (run row27686Orientation.signs 11 0x91434371a03132709230437575a371a37032a3717031))).map Grid.toRows)
private def box27686_7_gram313_run0 : Option (Grid 12) := box27686_7_gram313_run0Rows.map Grid.ofRows
private theorem box27686_7_gram313_run0_eq : (box27686_7_gram312_left.bind (run row27686Orientation.signs 11 0x91434371a03132709230437575a371a37032a3717031)) = box27686_7_gram313_run0 := by decide +kernel

private theorem box27686_7_gram313_run : box27686_7_gram312_left.bind (run row27686Orientation.signs 11 0x91434371a03132709230437575a371a37032a3717031) = box27686_7_gram313_run0 :=
  box27686_7_gram313_run0_eq

private def box27686_7_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram313_run0 0 0 1 7 (-92646275477435) false).map Grid.toRows)
private def box27686_7_gram313_left : Option (Grid 12) := box27686_7_gram313_leftRows.map Grid.ofRows
private theorem box27686_7_gram313_left_eq : splitChild? row27686Orientation.signs box27686_7_gram313_run0 0 0 1 7 (-92646275477435) false = box27686_7_gram313_left := by decide +kernel

private def box27686_7_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram313_run0 0 0 1 7 (-92646275477435) true).map Grid.toRows)
private def box27686_7_gram313_right : Option (Grid 12) := box27686_7_gram313_rightRows.map Grid.ofRows
private theorem box27686_7_gram313_right_eq : splitChild? row27686Orientation.signs box27686_7_gram313_run0 0 0 1 7 (-92646275477435) true = box27686_7_gram313_right := by decide +kernel

private def box27686_7_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram313_left.bind (run row27686Orientation.signs 14 0x9840974084939871847170314031843087a380a3a371437197417341))).map Grid.toRows)
private def box27686_7_gram314_run0 : Option (Grid 12) := box27686_7_gram314_run0Rows.map Grid.ofRows
private theorem box27686_7_gram314_run0_eq : (box27686_7_gram313_left.bind (run row27686Orientation.signs 14 0x9840974084939871847170314031843087a380a3a371437197417341)) = box27686_7_gram314_run0 := by decide +kernel

private theorem box27686_7_gram314_run : box27686_7_gram313_left.bind (run row27686Orientation.signs 14 0x9840974084939871847170314031843087a380a3a371437197417341) = box27686_7_gram314_run0 :=
  box27686_7_gram314_run0_eq

private def box27686_7_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram314_run0 0 0 1 10 (173607441286388) false).map Grid.toRows)
private def box27686_7_gram314_left : Option (Grid 12) := box27686_7_gram314_leftRows.map Grid.ofRows
private theorem box27686_7_gram314_left_eq : splitChild? row27686Orientation.signs box27686_7_gram314_run0 0 0 1 10 (173607441286388) false = box27686_7_gram314_left := by decide +kernel

private def box27686_7_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram314_run0 0 0 1 10 (173607441286388) true).map Grid.toRows)
private def box27686_7_gram314_right : Option (Grid 12) := box27686_7_gram314_rightRows.map Grid.ofRows
private theorem box27686_7_gram314_right_eq : splitChild? row27686Orientation.signs box27686_7_gram314_run0 0 0 1 10 (173607441286388) true = box27686_7_gram314_right := by decide +kernel

private def box27686_7_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram314_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_7_gram315_run0 : Option (Grid 12) := box27686_7_gram315_run0Rows.map Grid.ofRows
private theorem box27686_7_gram315_run0_eq : (box27686_7_gram314_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram315_run0 := by decide +kernel

private theorem box27686_7_gram315_run : box27686_7_gram314_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram315_run0 :=
  box27686_7_gram315_run0_eq

private def box27686_7_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram315_run0 0 0 3 7 (-21958471089618) false).map Grid.toRows)
private def box27686_7_gram315_left : Option (Grid 12) := box27686_7_gram315_leftRows.map Grid.ofRows
private theorem box27686_7_gram315_left_eq : splitChild? row27686Orientation.signs box27686_7_gram315_run0 0 0 3 7 (-21958471089618) false = box27686_7_gram315_left := by decide +kernel

private def box27686_7_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram315_run0 0 0 3 7 (-21958471089618) true).map Grid.toRows)
private def box27686_7_gram315_right : Option (Grid 12) := box27686_7_gram315_rightRows.map Grid.ofRows
private theorem box27686_7_gram315_right_eq : splitChild? row27686Orientation.signs box27686_7_gram315_run0 0 0 3 7 (-21958471089618) true = box27686_7_gram315_right := by decide +kernel

private def box27686_7_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram315_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_7_gram316_run0 : Option (Grid 12) := box27686_7_gram316_run0Rows.map Grid.ofRows
private theorem box27686_7_gram316_run0_eq : (box27686_7_gram315_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_7_gram316_run0 := by decide +kernel

private theorem box27686_7_gram316_run : box27686_7_gram315_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_7_gram316_run0 :=
  box27686_7_gram316_run0_eq

def box27686_7_gram316 : Tree 12 := .close 3 0x417371434371
private theorem box27686_7_gram316_checked : box27686_7_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram316_run (by decide +kernel)

private def box27686_7_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram315_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b781b7a8b398b1988793b193ba839873917332709740b39887a39873a3717031))).map Grid.toRows)
private def box27686_7_gram317_run0 : Option (Grid 12) := box27686_7_gram317_run0Rows.map Grid.ofRows
private theorem box27686_7_gram317_run0_eq : (box27686_7_gram315_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b781b7a8b398b1988793b193ba839873917332709740b39887a39873a3717031)) = box27686_7_gram317_run0 := by decide +kernel

private theorem box27686_7_gram317_run : box27686_7_gram315_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b781b7a8b398b1988793b193ba839873917332709740b39887a39873a3717031) = box27686_7_gram317_run0 :=
  box27686_7_gram317_run0_eq

def box27686_7_gram317 : Tree 12 := .close 21 0x52b6b2a3b573a2735273b781b7a8b398b1988793b193ba839873917332709740b39887a39873a3717031
private theorem box27686_7_gram317_checked : box27686_7_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram315_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram317_run (by decide +kernel)

def box27686_7_gram315 : Tree 12 := .split 1 0x75a1 3 7 (-21958471089618) box27686_7_gram316 box27686_7_gram317
private theorem box27686_7_gram315_checked : box27686_7_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram314_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram315_run box27686_7_gram315_left_eq box27686_7_gram315_right_eq box27686_7_gram316_checked box27686_7_gram317_checked

private def box27686_7_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram314_right.bind (run row27686Orientation.signs 1 0x71a3))).map Grid.toRows)
private def box27686_7_gram318_run0 : Option (Grid 12) := box27686_7_gram318_run0Rows.map Grid.ofRows
private theorem box27686_7_gram318_run0_eq : (box27686_7_gram314_right.bind (run row27686Orientation.signs 1 0x71a3)) = box27686_7_gram318_run0 := by decide +kernel

private theorem box27686_7_gram318_run : box27686_7_gram314_right.bind (run row27686Orientation.signs 1 0x71a3) = box27686_7_gram318_run0 :=
  box27686_7_gram318_run0_eq

def box27686_7_gram318 : Tree 12 := .close 1 0x71a3
private theorem box27686_7_gram318_checked : box27686_7_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram314_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram318_run (by decide +kernel)

def box27686_7_gram314 : Tree 12 := .split 14 0x9840974084939871847170314031843087a380a3a371437197417341 1 10 (173607441286388) box27686_7_gram315 box27686_7_gram318
private theorem box27686_7_gram314_checked : box27686_7_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram313_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram314_run box27686_7_gram314_left_eq box27686_7_gram314_right_eq box27686_7_gram315_checked box27686_7_gram318_checked

private def box27686_7_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram313_right.bind (run row27686Orientation.signs 32 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940974021309610321061a592a390a3a973a27352732173a65363526052703232a0a9409840974021306320321090a38493a27352732173605270329741973132a0a94091402130981090a380a350a3a2735273a073807387a1a471a931a03170315031403132a0a67587a375a3a983a273a173a0739143a3715371437173417031))).map Grid.toRows)
private def box27686_7_gram319_run0 : Option (Grid 12) := box27686_7_gram319_run0Rows.map Grid.ofRows
private theorem box27686_7_gram319_run0_eq : (box27686_7_gram313_right.bind (run row27686Orientation.signs 32 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940974021309610321061a592a390a3a973a27352732173a65363526052703232a0a9409840974021306320321090a38493a27352732173605270329741973132a0a94091402130981090a380a350a3a2735273a073807387a1a471a931a03170315031403132a0a67587a375a3a983a273a173a0739143a3715371437173417031)) = box27686_7_gram319_run0 := by decide +kernel

private def box27686_7_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram319_run0.bind (run row27686Orientation.signs 32 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940974021309610321061a592a390a3a973a27352732173a65363526052703232a0a9409840974021306320321090a38493a27352732173605270329741973132a0))).map Grid.toRows)
private def box27686_7_gram319_run32 : Option (Grid 12) := box27686_7_gram319_run32Rows.map Grid.ofRows
private theorem box27686_7_gram319_run32_eq : (box27686_7_gram319_run0.bind (run row27686Orientation.signs 32 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940974021309610321061a592a390a3a973a27352732173a65363526052703232a0a9409840974021306320321090a38493a27352732173605270329741973132a0)) = box27686_7_gram319_run32 := by decide +kernel

private def box27686_7_gram319_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram319_run32.bind (run row27686Orientation.signs 32 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940))).map Grid.toRows)
private def box27686_7_gram319_run64 : Option (Grid 12) := box27686_7_gram319_run64Rows.map Grid.ofRows
private theorem box27686_7_gram319_run64_eq : (box27686_7_gram319_run32.bind (run row27686Orientation.signs 32 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940)) = box27686_7_gram319_run64 := by decide +kernel

private def box27686_7_gram319_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram319_run64.bind (run row27686Orientation.signs 4 0x7693769296726372))).map Grid.toRows)
private def box27686_7_gram319_run96 : Option (Grid 12) := box27686_7_gram319_run96Rows.map Grid.ofRows
private theorem box27686_7_gram319_run96_eq : (box27686_7_gram319_run64.bind (run row27686Orientation.signs 4 0x7693769296726372)) = box27686_7_gram319_run96 := by decide +kernel

private theorem box27686_7_gram319_run : box27686_7_gram313_right.bind (run row27686Orientation.signs 100 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940974021309610321061a592a390a3a973a27352732173a65363526052703232a0a9409840974021306320321090a38493a27352732173605270329741973132a0a94091402130981090a380a350a3a2735273a073807387a1a471a931a03170315031403132a0a67587a375a3a983a273a173a0739143a3715371437173417031) = box27686_7_gram319_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940974021309610321061a592a390a3a973a27352732173a65363526052703232a0a9409840974021306320321090a38493a27352732173605270329741973132a0a94091402130981090a380a350a3a2735273a073807387a1a471a931a03170315031403132a0a67587a375a3a983a273a173a0739143a3715371437173417031 box27686_7_gram319_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940974021309610321061a592a390a3a973a27352732173a65363526052703232a0a9409840974021306320321090a38493a27352732173605270329741973132a0 box27686_7_gram319_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940 box27686_7_gram319_run64_eq (box27686_7_gram319_run96_eq)))

def box27686_7_gram319 : Tree 12 := .close 100 0x7693769296726372976276919671321096b861a597318621a690974091402130321086b961a5a67592a390a3a9739873a27382732173a6537692635260527632703292a032a0a940974021309610321061a592a390a3a973a27352732173a65363526052703232a0a9409840974021306320321090a38493a27352732173605270329741973132a0a94091402130981090a380a350a3a2735273a073807387a1a471a931a03170315031403132a0a67587a375a3a983a273a173a0739143a3715371437173417031
private theorem box27686_7_gram319_checked : box27686_7_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram313_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram319_run (by decide +kernel)

def box27686_7_gram313 : Tree 12 := .split 11 0x91434371a03132709230437575a371a37032a3717031 1 7 (-92646275477435) box27686_7_gram314 box27686_7_gram319
private theorem box27686_7_gram313_checked : box27686_7_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram312_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram313_run box27686_7_gram313_left_eq box27686_7_gram313_right_eq box27686_7_gram314_checked box27686_7_gram319_checked

private def box27686_7_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram312_right.bind (run row27686Orientation.signs 3 0x9541a93175a3))).map Grid.toRows)
private def box27686_7_gram320_run0 : Option (Grid 12) := box27686_7_gram320_run0Rows.map Grid.ofRows
private theorem box27686_7_gram320_run0_eq : (box27686_7_gram312_right.bind (run row27686Orientation.signs 3 0x9541a93175a3)) = box27686_7_gram320_run0 := by decide +kernel

private theorem box27686_7_gram320_run : box27686_7_gram312_right.bind (run row27686Orientation.signs 3 0x9541a93175a3) = box27686_7_gram320_run0 :=
  box27686_7_gram320_run0_eq

private def box27686_7_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram320_run0 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram320_left : Option (Grid 12) := box27686_7_gram320_leftRows.map Grid.ofRows
private theorem box27686_7_gram320_left_eq : splitChild? row27686Orientation.signs box27686_7_gram320_run0 0 0 1 7 (-87828585099818) false = box27686_7_gram320_left := by decide +kernel

private def box27686_7_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram320_run0 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram320_right : Option (Grid 12) := box27686_7_gram320_rightRows.map Grid.ofRows
private theorem box27686_7_gram320_right_eq : splitChild? row27686Orientation.signs box27686_7_gram320_run0 0 0 1 7 (-87828585099818) true = box27686_7_gram320_right := by decide +kernel

private def box27686_7_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram320_left.bind (run row27686Orientation.signs 6 0x50419230a931403191434371))).map Grid.toRows)
private def box27686_7_gram321_run0 : Option (Grid 12) := box27686_7_gram321_run0Rows.map Grid.ofRows
private theorem box27686_7_gram321_run0_eq : (box27686_7_gram320_left.bind (run row27686Orientation.signs 6 0x50419230a931403191434371)) = box27686_7_gram321_run0 := by decide +kernel

private theorem box27686_7_gram321_run : box27686_7_gram320_left.bind (run row27686Orientation.signs 6 0x50419230a931403191434371) = box27686_7_gram321_run0 :=
  box27686_7_gram321_run0_eq

private def box27686_7_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram321_run0 0 0 1 10 (177621302361841) false).map Grid.toRows)
private def box27686_7_gram321_left : Option (Grid 12) := box27686_7_gram321_leftRows.map Grid.ofRows
private theorem box27686_7_gram321_left_eq : splitChild? row27686Orientation.signs box27686_7_gram321_run0 0 0 1 10 (177621302361841) false = box27686_7_gram321_left := by decide +kernel

private def box27686_7_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram321_run0 0 0 1 10 (177621302361841) true).map Grid.toRows)
private def box27686_7_gram321_right : Option (Grid 12) := box27686_7_gram321_rightRows.map Grid.ofRows
private theorem box27686_7_gram321_right_eq : splitChild? row27686Orientation.signs box27686_7_gram321_run0 0 0 1 10 (177621302361841) true = box27686_7_gram321_right := by decide +kernel

private def box27686_7_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram321_left.bind (run row27686Orientation.signs 11 0x98a3a341a94084a787a380a387a1a471a051a341a031))).map Grid.toRows)
private def box27686_7_gram322_run0 : Option (Grid 12) := box27686_7_gram322_run0Rows.map Grid.ofRows
private theorem box27686_7_gram322_run0_eq : (box27686_7_gram321_left.bind (run row27686Orientation.signs 11 0x98a3a341a94084a787a380a387a1a471a051a341a031)) = box27686_7_gram322_run0 := by decide +kernel

private theorem box27686_7_gram322_run : box27686_7_gram321_left.bind (run row27686Orientation.signs 11 0x98a3a341a94084a787a380a387a1a471a051a341a031) = box27686_7_gram322_run0 :=
  box27686_7_gram322_run0_eq

private def box27686_7_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram322_run0 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram322_left : Option (Grid 12) := box27686_7_gram322_leftRows.map Grid.ofRows
private theorem box27686_7_gram322_left_eq : splitChild? row27686Orientation.signs box27686_7_gram322_run0 0 0 3 7 (196549327751) false = box27686_7_gram322_left := by decide +kernel

private def box27686_7_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram322_run0 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram322_right : Option (Grid 12) := box27686_7_gram322_rightRows.map Grid.ofRows
private theorem box27686_7_gram322_right_eq : splitChild? row27686Orientation.signs box27686_7_gram322_run0 0 0 3 7 (196549327751) true = box27686_7_gram322_right := by decide +kernel

private def box27686_7_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram322_left.bind (run row27686Orientation.signs 12 0x984080a38471a03187a38493403198408493807343717031))).map Grid.toRows)
private def box27686_7_gram323_run0 : Option (Grid 12) := box27686_7_gram323_run0Rows.map Grid.ofRows
private theorem box27686_7_gram323_run0_eq : (box27686_7_gram322_left.bind (run row27686Orientation.signs 12 0x984080a38471a03187a38493403198408493807343717031)) = box27686_7_gram323_run0 := by decide +kernel

private theorem box27686_7_gram323_run : box27686_7_gram322_left.bind (run row27686Orientation.signs 12 0x984080a38471a03187a38493403198408493807343717031) = box27686_7_gram323_run0 :=
  box27686_7_gram323_run0_eq

private def box27686_7_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram323_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram323_left : Option (Grid 12) := box27686_7_gram323_leftRows.map Grid.ofRows
private theorem box27686_7_gram323_left_eq : splitChild? row27686Orientation.signs box27686_7_gram323_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram323_left := by decide +kernel

private def box27686_7_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram323_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram323_right : Option (Grid 12) := box27686_7_gram323_rightRows.map Grid.ofRows
private theorem box27686_7_gram323_right_eq : splitChild? row27686Orientation.signs box27686_7_gram323_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram323_right := by decide +kernel

private def box27686_7_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram323_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b398b794b78397839873a273527387413270974087a375a38493a37197417031))).map Grid.toRows)
private def box27686_7_gram324_run0 : Option (Grid 12) := box27686_7_gram324_run0Rows.map Grid.ofRows
private theorem box27686_7_gram324_run0_eq : (box27686_7_gram323_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b398b794b78397839873a273527387413270974087a375a38493a37197417031)) = box27686_7_gram324_run0 := by decide +kernel

private theorem box27686_7_gram324_run : box27686_7_gram323_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b398b794b78397839873a273527387413270974087a375a38493a37197417031) = box27686_7_gram324_run0 :=
  box27686_7_gram324_run0_eq

def box27686_7_gram324 : Tree 12 := .close 19 0x52b6b2a3b573b398b794b78397839873a273527387413270974087a375a38493a37197417031
private theorem box27686_7_gram324_checked : box27686_7_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram323_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram324_run (by decide +kernel)

private def box27686_7_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram323_right.bind (run row27686Orientation.signs 32 0x43b9b375b7a3b793b783b3a2b792ba3292a032a0b398b2659873b573a27352735371a051503132a09740b398b79475a392a3b78397839873a27353718741a03140313270974087a375a390a38493a983a0735073a371437197417031))).map Grid.toRows)
private def box27686_7_gram325_run0 : Option (Grid 12) := box27686_7_gram325_run0Rows.map Grid.ofRows
private theorem box27686_7_gram325_run0_eq : (box27686_7_gram323_right.bind (run row27686Orientation.signs 32 0x43b9b375b7a3b793b783b3a2b792ba3292a032a0b398b2659873b573a27352735371a051503132a09740b398b79475a392a3b78397839873a27353718741a03140313270974087a375a390a38493a983a0735073a371437197417031)) = box27686_7_gram325_run0 := by decide +kernel

private def box27686_7_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram325_run0.bind (run row27686Orientation.signs 14 0x43b9b375b7a3b793b783b3a2b792ba3292a032a0b398b2659873b573))).map Grid.toRows)
private def box27686_7_gram325_run32 : Option (Grid 12) := box27686_7_gram325_run32Rows.map Grid.ofRows
private theorem box27686_7_gram325_run32_eq : (box27686_7_gram325_run0.bind (run row27686Orientation.signs 14 0x43b9b375b7a3b793b783b3a2b792ba3292a032a0b398b2659873b573)) = box27686_7_gram325_run32 := by decide +kernel

private theorem box27686_7_gram325_run : box27686_7_gram323_right.bind (run row27686Orientation.signs 46 0x43b9b375b7a3b793b783b3a2b792ba3292a032a0b398b2659873b573a27352735371a051503132a09740b398b79475a392a3b78397839873a27353718741a03140313270974087a375a390a38493a983a0735073a371437197417031) = box27686_7_gram325_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x43b9b375b7a3b793b783b3a2b792ba3292a032a0b398b2659873b573a27352735371a051503132a09740b398b79475a392a3b78397839873a27353718741a03140313270974087a375a390a38493a983a0735073a371437197417031 box27686_7_gram325_run0_eq (box27686_7_gram325_run32_eq)

def box27686_7_gram325 : Tree 12 := .close 46 0x43b9b375b7a3b793b783b3a2b792ba3292a032a0b398b2659873b573a27352735371a051503132a09740b398b79475a392a3b78397839873a27353718741a03140313270974087a375a390a38493a983a0735073a371437197417031
private theorem box27686_7_gram325_checked : box27686_7_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram323_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram325_run (by decide +kernel)

def box27686_7_gram323 : Tree 12 := .split 12 0x984080a38471a03187a38493403198408493807343717031 1 7 (-99572289266461) box27686_7_gram324 box27686_7_gram325
private theorem box27686_7_gram323_checked : box27686_7_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram322_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram323_run box27686_7_gram323_left_eq box27686_7_gram323_right_eq box27686_7_gram324_checked box27686_7_gram325_checked

private def box27686_7_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram322_right.bind (run row27686Orientation.signs 8 0xa051984080735073847187a384937031))).map Grid.toRows)
private def box27686_7_gram326_run0 : Option (Grid 12) := box27686_7_gram326_run0Rows.map Grid.ofRows
private theorem box27686_7_gram326_run0_eq : (box27686_7_gram322_right.bind (run row27686Orientation.signs 8 0xa051984080735073847187a384937031)) = box27686_7_gram326_run0 := by decide +kernel

private theorem box27686_7_gram326_run : box27686_7_gram322_right.bind (run row27686Orientation.signs 8 0xa051984080735073847187a384937031) = box27686_7_gram326_run0 :=
  box27686_7_gram326_run0_eq

private def box27686_7_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram326_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram326_left : Option (Grid 12) := box27686_7_gram326_leftRows.map Grid.ofRows
private theorem box27686_7_gram326_left_eq : splitChild? row27686Orientation.signs box27686_7_gram326_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram326_left := by decide +kernel

private def box27686_7_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram326_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram326_right : Option (Grid 12) := box27686_7_gram326_rightRows.map Grid.ofRows
private theorem box27686_7_gram326_right_eq : splitChild? row27686Orientation.signs box27686_7_gram326_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram326_right := by decide +kernel

private def box27686_7_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram326_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792ba3292a0b7a8b398b265b2a39873b573ba32a05150319740b398b265b7839873b5735273907353719740b398b79487a375a392a38793a983b78397839873a2738741a34140313270a9409840974087a38493a073a471a371437197317031))).map Grid.toRows)
private def box27686_7_gram327_run0 : Option (Grid 12) := box27686_7_gram327_run0Rows.map Grid.ofRows
private theorem box27686_7_gram327_run0_eq : (box27686_7_gram326_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792ba3292a0b7a8b398b265b2a39873b573ba32a05150319740b398b265b7839873b5735273907353719740b398b79487a375a392a38793a983b78397839873a2738741a34140313270a9409840974087a38493a073a471a371437197317031)) = box27686_7_gram327_run0 := by decide +kernel

private def box27686_7_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram327_run0.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792ba3292a0b7a8b398b265b2a39873b573ba32a05150319740b398b265b783))).map Grid.toRows)
private def box27686_7_gram327_run32 : Option (Grid 12) := box27686_7_gram327_run32Rows.map Grid.ofRows
private theorem box27686_7_gram327_run32_eq : (box27686_7_gram327_run0.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792ba3292a0b7a8b398b265b2a39873b573ba32a05150319740b398b265b783)) = box27686_7_gram327_run32 := by decide +kernel

private theorem box27686_7_gram327_run : box27686_7_gram326_left.bind (run row27686Orientation.signs 51 0x52b6b2a3b573b792ba3292a0b7a8b398b265b2a39873b573ba32a05150319740b398b265b7839873b5735273907353719740b398b79487a375a392a38793a983b78397839873a2738741a34140313270a9409840974087a38493a073a471a371437197317031) = box27686_7_gram327_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x52b6b2a3b573b792ba3292a0b7a8b398b265b2a39873b573ba32a05150319740b398b265b7839873b5735273907353719740b398b79487a375a392a38793a983b78397839873a2738741a34140313270a9409840974087a38493a073a471a371437197317031 box27686_7_gram327_run0_eq (box27686_7_gram327_run32_eq)

def box27686_7_gram327 : Tree 12 := .close 51 0x52b6b2a3b573b792ba3292a0b7a8b398b265b2a39873b573ba32a05150319740b398b265b7839873b5735273907353719740b398b79487a375a392a38793a983b78397839873a2738741a34140313270a9409840974087a38493a073a471a371437197317031
private theorem box27686_7_gram327_checked : box27686_7_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram326_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram327_run (by decide +kernel)

private def box27686_7_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram326_right.bind (run row27686Orientation.signs 32 0x8691968198618621914086b996b898b661a590a396718261a651a6218621a940914086b996b861a590a3a2738273217376a29671a651a0515031a621862132a0914061a590a3a27376a2a62161a5a6752173a653635282a132a097839873a2738273527321736372537132a0a940974087a375a390a3a983a273a073a34140313270a94098409143a47184715371437197417031))).map Grid.toRows)
private def box27686_7_gram328_run0 : Option (Grid 12) := box27686_7_gram328_run0Rows.map Grid.ofRows
private theorem box27686_7_gram328_run0_eq : (box27686_7_gram326_right.bind (run row27686Orientation.signs 32 0x8691968198618621914086b996b898b661a590a396718261a651a6218621a940914086b996b861a590a3a2738273217376a29671a651a0515031a621862132a0914061a590a3a27376a2a62161a5a6752173a653635282a132a097839873a2738273527321736372537132a0a940974087a375a390a3a983a273a073a34140313270a94098409143a47184715371437197417031)) = box27686_7_gram328_run0 := by decide +kernel

private def box27686_7_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram328_run0.bind (run row27686Orientation.signs 32 0x8691968198618621914086b996b898b661a590a396718261a651a6218621a940914086b996b861a590a3a2738273217376a29671a651a0515031a621862132a0914061a590a3a27376a2a62161a5a6752173a653))).map Grid.toRows)
private def box27686_7_gram328_run32 : Option (Grid 12) := box27686_7_gram328_run32Rows.map Grid.ofRows
private theorem box27686_7_gram328_run32_eq : (box27686_7_gram328_run0.bind (run row27686Orientation.signs 32 0x8691968198618621914086b996b898b661a590a396718261a651a6218621a940914086b996b861a590a3a2738273217376a29671a651a0515031a621862132a0914061a590a3a27376a2a62161a5a6752173a653)) = box27686_7_gram328_run32 := by decide +kernel

private def box27686_7_gram328_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram328_run32.bind (run row27686Orientation.signs 10 0x8691968198618621914086b996b898b661a590a3))).map Grid.toRows)
private def box27686_7_gram328_run64 : Option (Grid 12) := box27686_7_gram328_run64Rows.map Grid.ofRows
private theorem box27686_7_gram328_run64_eq : (box27686_7_gram328_run32.bind (run row27686Orientation.signs 10 0x8691968198618621914086b996b898b661a590a3)) = box27686_7_gram328_run64 := by decide +kernel

private theorem box27686_7_gram328_run : box27686_7_gram326_right.bind (run row27686Orientation.signs 74 0x8691968198618621914086b996b898b661a590a396718261a651a6218621a940914086b996b861a590a3a2738273217376a29671a651a0515031a621862132a0914061a590a3a27376a2a62161a5a6752173a653635282a132a097839873a2738273527321736372537132a0a940974087a375a390a3a983a273a073a34140313270a94098409143a47184715371437197417031) = box27686_7_gram328_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x8691968198618621914086b996b898b661a590a396718261a651a6218621a940914086b996b861a590a3a2738273217376a29671a651a0515031a621862132a0914061a590a3a27376a2a62161a5a6752173a653635282a132a097839873a2738273527321736372537132a0a940974087a375a390a3a983a273a073a34140313270a94098409143a47184715371437197417031 box27686_7_gram328_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x8691968198618621914086b996b898b661a590a396718261a651a6218621a940914086b996b861a590a3a2738273217376a29671a651a0515031a621862132a0914061a590a3a27376a2a62161a5a6752173a653 box27686_7_gram328_run32_eq (box27686_7_gram328_run64_eq))

def box27686_7_gram328 : Tree 12 := .close 74 0x8691968198618621914086b996b898b661a590a396718261a651a6218621a940914086b996b861a590a3a2738273217376a29671a651a0515031a621862132a0914061a590a3a27376a2a62161a5a6752173a653635282a132a097839873a2738273527321736372537132a0a940974087a375a390a3a983a273a073a34140313270a94098409143a47184715371437197417031
private theorem box27686_7_gram328_checked : box27686_7_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram326_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram328_run (by decide +kernel)

def box27686_7_gram326 : Tree 12 := .split 8 0xa051984080735073847187a384937031 1 7 (-99572289266461) box27686_7_gram327 box27686_7_gram328
private theorem box27686_7_gram326_checked : box27686_7_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram322_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram326_run box27686_7_gram326_left_eq box27686_7_gram326_right_eq box27686_7_gram327_checked box27686_7_gram328_checked

def box27686_7_gram322 : Tree 12 := .split 11 0x98a3a341a94084a787a380a387a1a471a051a341a031 3 7 (196549327751) box27686_7_gram323 box27686_7_gram326
private theorem box27686_7_gram322_checked : box27686_7_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram321_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram322_run box27686_7_gram322_left_eq box27686_7_gram322_right_eq box27686_7_gram323_checked box27686_7_gram326_checked

private def box27686_7_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram321_right.bind (run row27686Orientation.signs 29 0x43b9b485b375b79497a375a38493a983b783857387a185a184715471a3714371981084a787a375a381a371a380a3a17373a1a341a931a431a031))).map Grid.toRows)
private def box27686_7_gram329_run0 : Option (Grid 12) := box27686_7_gram329_run0Rows.map Grid.ofRows
private theorem box27686_7_gram329_run0_eq : (box27686_7_gram321_right.bind (run row27686Orientation.signs 29 0x43b9b485b375b79497a375a38493a983b783857387a185a184715471a3714371981084a787a375a381a371a380a3a17373a1a341a931a431a031)) = box27686_7_gram329_run0 := by decide +kernel

private theorem box27686_7_gram329_run : box27686_7_gram321_right.bind (run row27686Orientation.signs 29 0x43b9b485b375b79497a375a38493a983b783857387a185a184715471a3714371981084a787a375a381a371a380a3a17373a1a341a931a431a031) = box27686_7_gram329_run0 :=
  box27686_7_gram329_run0_eq

def box27686_7_gram329 : Tree 12 := .close 29 0x43b9b485b375b79497a375a38493a983b783857387a185a184715471a3714371981084a787a375a381a371a380a3a17373a1a341a931a431a031
private theorem box27686_7_gram329_checked : box27686_7_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram321_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram329_run (by decide +kernel)

def box27686_7_gram321 : Tree 12 := .split 6 0x50419230a931403191434371 1 10 (177621302361841) box27686_7_gram322 box27686_7_gram329
private theorem box27686_7_gram321_checked : box27686_7_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram320_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram321_run box27686_7_gram321_left_eq box27686_7_gram321_right_eq box27686_7_gram322_checked box27686_7_gram329_checked

private def box27686_7_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram320_right.bind (run row27686Orientation.signs 19 0xa471632060525273a173504132a075a3a273a073a0315031403132709230a371537143717031))).map Grid.toRows)
private def box27686_7_gram330_run0 : Option (Grid 12) := box27686_7_gram330_run0Rows.map Grid.ofRows
private theorem box27686_7_gram330_run0_eq : (box27686_7_gram320_right.bind (run row27686Orientation.signs 19 0xa471632060525273a173504132a075a3a273a073a0315031403132709230a371537143717031)) = box27686_7_gram330_run0 := by decide +kernel

private theorem box27686_7_gram330_run : box27686_7_gram320_right.bind (run row27686Orientation.signs 19 0xa471632060525273a173504132a075a3a273a073a0315031403132709230a371537143717031) = box27686_7_gram330_run0 :=
  box27686_7_gram330_run0_eq

private def box27686_7_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram330_run0 0 0 1 10 (171814106806663) false).map Grid.toRows)
private def box27686_7_gram330_left : Option (Grid 12) := box27686_7_gram330_leftRows.map Grid.ofRows
private theorem box27686_7_gram330_left_eq : splitChild? row27686Orientation.signs box27686_7_gram330_run0 0 0 1 10 (171814106806663) false = box27686_7_gram330_left := by decide +kernel

private def box27686_7_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram330_run0 0 0 1 10 (171814106806663) true).map Grid.toRows)
private def box27686_7_gram330_right : Option (Grid 12) := box27686_7_gram330_rightRows.map Grid.ofRows
private theorem box27686_7_gram330_right_eq : splitChild? row27686Orientation.signs box27686_7_gram330_run0 0 0 1 10 (171814106806663) true = box27686_7_gram330_right := by decide +kernel

private def box27686_7_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram330_left.bind (run row27686Orientation.signs 32 0x61a5a62132a0213061a5a2732173a62132a0213061a58493a273a05132a0a940984050a3a2732173a65363528471a051a03132a0a67587a375a380a350a3a2735273a051a341a03132a084a787a375a350a3a27387a1a471a341a031))).map Grid.toRows)
private def box27686_7_gram331_run0 : Option (Grid 12) := box27686_7_gram331_run0Rows.map Grid.ofRows
private theorem box27686_7_gram331_run0_eq : (box27686_7_gram330_left.bind (run row27686Orientation.signs 32 0x61a5a62132a0213061a5a2732173a62132a0213061a58493a273a05132a0a940984050a3a2732173a65363528471a051a03132a0a67587a375a380a350a3a2735273a051a341a03132a084a787a375a350a3a27387a1a471a341a031)) = box27686_7_gram331_run0 := by decide +kernel

private def box27686_7_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram331_run0.bind (run row27686Orientation.signs 14 0x61a5a62132a0213061a5a2732173a62132a0213061a58493a273a051))).map Grid.toRows)
private def box27686_7_gram331_run32 : Option (Grid 12) := box27686_7_gram331_run32Rows.map Grid.ofRows
private theorem box27686_7_gram331_run32_eq : (box27686_7_gram331_run0.bind (run row27686Orientation.signs 14 0x61a5a62132a0213061a5a2732173a62132a0213061a58493a273a051)) = box27686_7_gram331_run32 := by decide +kernel

private theorem box27686_7_gram331_run : box27686_7_gram330_left.bind (run row27686Orientation.signs 46 0x61a5a62132a0213061a5a2732173a62132a0213061a58493a273a05132a0a940984050a3a2732173a65363528471a051a03132a0a67587a375a380a350a3a2735273a051a341a03132a084a787a375a350a3a27387a1a471a341a031) = box27686_7_gram331_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a5a62132a0213061a5a2732173a62132a0213061a58493a273a05132a0a940984050a3a2732173a65363528471a051a03132a0a67587a375a380a350a3a2735273a051a341a03132a084a787a375a350a3a27387a1a471a341a031 box27686_7_gram331_run0_eq (box27686_7_gram331_run32_eq)

private def box27686_7_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram331_run32 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram331_left : Option (Grid 12) := box27686_7_gram331_leftRows.map Grid.ofRows
private theorem box27686_7_gram331_left_eq : splitChild? row27686Orientation.signs box27686_7_gram331_run32 0 0 3 7 (196549327751) false = box27686_7_gram331_left := by decide +kernel

private def box27686_7_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram331_run32 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram331_right : Option (Grid 12) := box27686_7_gram331_rightRows.map Grid.ofRows
private theorem box27686_7_gram331_right_eq : splitChild? row27686Orientation.signs box27686_7_gram331_run32 0 0 3 7 (196549327751) true = box27686_7_gram331_right := by decide +kernel

private def box27686_7_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram331_left.bind (run row27686Orientation.signs 32 0x9754549397539562965292a0a9409540961096b898b695b692a390a350a3b573a273527360525471a0315031862132a0a940984021309610321061a5a675b79497a375a390a380a38493a2738273527381732173807391436052763282a184715371a341a03150314031a621632132a0a94098402130321087a375a371a390a3b783a27352732173a073a371537143717031))).map Grid.toRows)
private def box27686_7_gram332_run0 : Option (Grid 12) := box27686_7_gram332_run0Rows.map Grid.ofRows
private theorem box27686_7_gram332_run0_eq : (box27686_7_gram331_left.bind (run row27686Orientation.signs 32 0x9754549397539562965292a0a9409540961096b898b695b692a390a350a3b573a273527360525471a0315031862132a0a940984021309610321061a5a675b79497a375a390a380a38493a2738273527381732173807391436052763282a184715371a341a03150314031a621632132a0a94098402130321087a375a371a390a3b783a27352732173a073a371537143717031)) = box27686_7_gram332_run0 := by decide +kernel

private def box27686_7_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram332_run0.bind (run row27686Orientation.signs 32 0x9754549397539562965292a0a9409540961096b898b695b692a390a350a3b573a273527360525471a0315031862132a0a940984021309610321061a5a675b79497a375a390a380a38493a273827352738173))).map Grid.toRows)
private def box27686_7_gram332_run32 : Option (Grid 12) := box27686_7_gram332_run32Rows.map Grid.ofRows
private theorem box27686_7_gram332_run32_eq : (box27686_7_gram332_run0.bind (run row27686Orientation.signs 32 0x9754549397539562965292a0a9409540961096b898b695b692a390a350a3b573a273527360525471a0315031862132a0a940984021309610321061a5a675b79497a375a390a380a38493a273827352738173)) = box27686_7_gram332_run32 := by decide +kernel

private def box27686_7_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram332_run32.bind (run row27686Orientation.signs 9 0x9754549397539562965292a0a94095409610))).map Grid.toRows)
private def box27686_7_gram332_run64 : Option (Grid 12) := box27686_7_gram332_run64Rows.map Grid.ofRows
private theorem box27686_7_gram332_run64_eq : (box27686_7_gram332_run32.bind (run row27686Orientation.signs 9 0x9754549397539562965292a0a94095409610)) = box27686_7_gram332_run64 := by decide +kernel

private theorem box27686_7_gram332_run : box27686_7_gram331_left.bind (run row27686Orientation.signs 73 0x9754549397539562965292a0a9409540961096b898b695b692a390a350a3b573a273527360525471a0315031862132a0a940984021309610321061a5a675b79497a375a390a380a38493a2738273527381732173807391436052763282a184715371a341a03150314031a621632132a0a94098402130321087a375a371a390a3b783a27352732173a073a371537143717031) = box27686_7_gram332_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x9754549397539562965292a0a9409540961096b898b695b692a390a350a3b573a273527360525471a0315031862132a0a940984021309610321061a5a675b79497a375a390a380a38493a2738273527381732173807391436052763282a184715371a341a03150314031a621632132a0a94098402130321087a375a371a390a3b783a27352732173a073a371537143717031 box27686_7_gram332_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x9754549397539562965292a0a9409540961096b898b695b692a390a350a3b573a273527360525471a0315031862132a0a940984021309610321061a5a675b79497a375a390a380a38493a273827352738173 box27686_7_gram332_run32_eq (box27686_7_gram332_run64_eq))

def box27686_7_gram332 : Tree 12 := .close 73 0x9754549397539562965292a0a9409540961096b898b695b692a390a350a3b573a273527360525471a0315031862132a0a940984021309610321061a5a675b79497a375a390a380a38493a2738273527381732173807391436052763282a184715371a341a03150314031a621632132a0a94098402130321087a375a371a390a3b783a27352732173a073a371537143717031
private theorem box27686_7_gram332_checked : box27686_7_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram331_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram332_run (by decide +kernel)

private def box27686_7_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram331_right.bind (run row27686Orientation.signs 32 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651a031a621862196a032a0a9409840213096b861a590a380a38493a273827352732173605282a18471a651a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a07382a18471a651a3414031a62132a0a940984043a761a587a375a390a3a2732173a0738073a6517031a6212130))).map Grid.toRows)
private def box27686_7_gram333_run0 : Option (Grid 12) := box27686_7_gram333_run0Rows.map Grid.ofRows
private theorem box27686_7_gram333_run0_eq : (box27686_7_gram331_right.bind (run row27686Orientation.signs 32 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651a031a621862196a032a0a9409840213096b861a590a380a38493a273827352732173605282a18471a651a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a07382a18471a651a3414031a62132a0a940984043a761a587a375a390a3a2732173a0738073a6517031a6212130)) = box27686_7_gram333_run0 := by decide +kernel

private def box27686_7_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram333_run0.bind (run row27686Orientation.signs 32 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651a031a621862196a032a0a9409840213096b861a590a380a38493a273827352732173605282a18471a651a341a0314031a621862132a0a9409840213043a761a5))).map Grid.toRows)
private def box27686_7_gram333_run32 : Option (Grid 12) := box27686_7_gram333_run32Rows.map Grid.ofRows
private theorem box27686_7_gram333_run32_eq : (box27686_7_gram333_run0.bind (run row27686Orientation.signs 32 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651a031a621862196a032a0a9409840213096b861a590a380a38493a273827352732173605282a18471a651a341a0314031a621862132a0a9409840213043a761a5)) = box27686_7_gram333_run32 := by decide +kernel

private def box27686_7_gram333_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram333_run32.bind (run row27686Orientation.signs 30 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651))).map Grid.toRows)
private def box27686_7_gram333_run64 : Option (Grid 12) := box27686_7_gram333_run64Rows.map Grid.ofRows
private theorem box27686_7_gram333_run64_eq : (box27686_7_gram333_run32.bind (run row27686Orientation.signs 30 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651)) = box27686_7_gram333_run64 := by decide +kernel

private theorem box27686_7_gram333_run : box27686_7_gram331_right.bind (run row27686Orientation.signs 94 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651a031a621862196a032a0a9409840213096b861a590a380a38493a273827352732173605282a18471a651a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a07382a18471a651a3414031a62132a0a940984043a761a587a375a390a3a2732173a0738073a6517031a6212130) = box27686_7_gram333_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651a031a621862196a032a0a9409840213096b861a590a380a38493a273827352732173605282a18471a651a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a07382a18471a651a3414031a62132a0a940984043a761a587a375a390a3a2732173a0738073a6517031a6212130 box27686_7_gram333_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651a031a621862196a032a0a9409840213096b861a590a380a38493a273827352732173605282a18471a651a341a0314031a621862132a0a9409840213043a761a5 box27686_7_gram333_run32_eq (box27686_7_gram333_run64_eq))

def box27686_7_gram333 : Tree 12 := .close 94 0x869196819861862161909160961086b960a996b898b661a58261a651862196a0a690a940213086b996b898b661a590a3827321739143605282a1a651a031a621862196a032a0a9409840213096b861a590a380a38493a273827352732173605282a18471a651a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a07382a18471a651a3414031a62132a0a940984043a761a587a375a390a3a2732173a0738073a6517031a6212130
private theorem box27686_7_gram333_checked : box27686_7_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram331_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram333_run (by decide +kernel)

def box27686_7_gram331 : Tree 12 := .split 46 0x61a5a62132a0213061a5a2732173a62132a0213061a58493a273a05132a0a940984050a3a2732173a65363528471a051a03132a0a67587a375a380a350a3a2735273a051a341a03132a084a787a375a350a3a27387a1a471a341a031 3 7 (196549327751) box27686_7_gram332 box27686_7_gram333
private theorem box27686_7_gram331_checked : box27686_7_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram330_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram331_run box27686_7_gram331_left_eq box27686_7_gram331_right_eq box27686_7_gram332_checked box27686_7_gram333_checked

private def box27686_7_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram330_right.bind (run row27686Orientation.signs 4 0x71a3a37171a373a1))).map Grid.toRows)
private def box27686_7_gram334_run0 : Option (Grid 12) := box27686_7_gram334_run0Rows.map Grid.ofRows
private theorem box27686_7_gram334_run0_eq : (box27686_7_gram330_right.bind (run row27686Orientation.signs 4 0x71a3a37171a373a1)) = box27686_7_gram334_run0 := by decide +kernel

private theorem box27686_7_gram334_run : box27686_7_gram330_right.bind (run row27686Orientation.signs 4 0x71a3a37171a373a1) = box27686_7_gram334_run0 :=
  box27686_7_gram334_run0_eq

def box27686_7_gram334 : Tree 12 := .close 4 0x71a3a37171a373a1
private theorem box27686_7_gram334_checked : box27686_7_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram330_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram334_run (by decide +kernel)

def box27686_7_gram330 : Tree 12 := .split 19 0xa471632060525273a173504132a075a3a273a073a0315031403132709230a371537143717031 1 10 (171814106806663) box27686_7_gram331 box27686_7_gram334
private theorem box27686_7_gram330_checked : box27686_7_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram320_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram330_run box27686_7_gram330_left_eq box27686_7_gram330_right_eq box27686_7_gram331_checked box27686_7_gram334_checked

def box27686_7_gram320 : Tree 12 := .split 3 0x9541a93175a3 1 7 (-87828585099818) box27686_7_gram321 box27686_7_gram330
private theorem box27686_7_gram320_checked : box27686_7_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram312_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram320_run box27686_7_gram320_left_eq box27686_7_gram320_right_eq box27686_7_gram321_checked box27686_7_gram330_checked

def box27686_7_gram312 : Tree 12 := .split 5 0x437575a354a1a471a351 3 7 (-11866337580396) box27686_7_gram313 box27686_7_gram320
theorem box27686_7_gram312_checked : box27686_7_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram236_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram312_run box27686_7_gram312_left_eq box27686_7_gram312_right_eq box27686_7_gram313_checked box27686_7_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
