module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box29527_6_start : Option (Grid 12) := box29527_6_startRows.map Grid.ofRows
private theorem box29527_6_start_eq : (some (angleStart row29527Pattern row29527Cuts (207112806300908, 207482242207841))) = box29527_6_start := by decide +kernel

private def box29527_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_start.bind (run row29527Orientation.signs 7 0x84a69473a043b092327073407310))).map Grid.toRows)
private def box29527_6_gram0_run0 : Option (Grid 12) := box29527_6_gram0_run0Rows.map Grid.ofRows
private theorem box29527_6_gram0_run0_eq : (box29527_6_start.bind (run row29527Orientation.signs 7 0x84a69473a043b092327073407310)) = box29527_6_gram0_run0 := by decide +kernel

private theorem box29527_6_gram0_run : box29527_6_start.bind (run row29527Orientation.signs 7 0x84a69473a043b092327073407310) = box29527_6_gram0_run0 :=
  box29527_6_gram0_run0_eq

private def box29527_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_6_gram0_run0 0 0 2 4 (-104587583054282) false).map Grid.toRows)
private def box29527_6_gram0_left : Option (Grid 12) := box29527_6_gram0_leftRows.map Grid.ofRows
private theorem box29527_6_gram0_left_eq : splitChild? row29527Orientation.signs box29527_6_gram0_run0 0 0 2 4 (-104587583054282) false = box29527_6_gram0_left := by decide +kernel

private def box29527_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_6_gram0_run0 0 0 2 4 (-104587583054282) true).map Grid.toRows)
private def box29527_6_gram0_right : Option (Grid 12) := box29527_6_gram0_rightRows.map Grid.ofRows
private theorem box29527_6_gram0_right_eq : splitChild? row29527Orientation.signs box29527_6_gram0_run0 0 0 2 4 (-104587583054282) true = box29527_6_gram0_right := by decide +kernel

private theorem box29527_6_gram1_run : box29527_6_gram0_left.bind (run row29527Orientation.signs 0 0x0) = box29527_6_gram0_left :=
  run_from_zero row29527Orientation.signs 0 box29527_6_gram0_left

private def box29527_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_6_gram0_left 0 0 2 4 (-140948408522429) false).map Grid.toRows)
private def box29527_6_gram1_left : Option (Grid 12) := box29527_6_gram1_leftRows.map Grid.ofRows
private theorem box29527_6_gram1_left_eq : splitChild? row29527Orientation.signs box29527_6_gram0_left 0 0 2 4 (-140948408522429) false = box29527_6_gram1_left := by decide +kernel

private def box29527_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_6_gram0_left 0 0 2 4 (-140948408522429) true).map Grid.toRows)
private def box29527_6_gram1_right : Option (Grid 12) := box29527_6_gram1_rightRows.map Grid.ofRows
private theorem box29527_6_gram1_right_eq : splitChild? row29527Orientation.signs box29527_6_gram0_left 0 0 2 4 (-140948408522429) true = box29527_6_gram1_right := by decide +kernel

private def box29527_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_6_gram2_run0 : Option (Grid 12) := box29527_6_gram2_run0Rows.map Grid.ofRows
private theorem box29527_6_gram2_run0_eq : (box29527_6_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_6_gram2_run0 := by decide +kernel

private theorem box29527_6_gram2_run : box29527_6_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_6_gram2_run0 :=
  box29527_6_gram2_run0_eq

def box29527_6_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_6_gram2_checked : box29527_6_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_6_gram2_run (by decide +kernel)

private def box29527_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_gram1_right.bind (run row29527Orientation.signs 1 0xa264))).map Grid.toRows)
private def box29527_6_gram3_run0 : Option (Grid 12) := box29527_6_gram3_run0Rows.map Grid.ofRows
private theorem box29527_6_gram3_run0_eq : (box29527_6_gram1_right.bind (run row29527Orientation.signs 1 0xa264)) = box29527_6_gram3_run0 := by decide +kernel

private theorem box29527_6_gram3_run : box29527_6_gram1_right.bind (run row29527Orientation.signs 1 0xa264) = box29527_6_gram3_run0 :=
  box29527_6_gram3_run0_eq

private def box29527_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_6_gram3_run0 0 0 2 4 (-122767995788356) false).map Grid.toRows)
private def box29527_6_gram3_left : Option (Grid 12) := box29527_6_gram3_leftRows.map Grid.ofRows
private theorem box29527_6_gram3_left_eq : splitChild? row29527Orientation.signs box29527_6_gram3_run0 0 0 2 4 (-122767995788356) false = box29527_6_gram3_left := by decide +kernel

private def box29527_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_6_gram3_run0 0 0 2 4 (-122767995788356) true).map Grid.toRows)
private def box29527_6_gram3_right : Option (Grid 12) := box29527_6_gram3_rightRows.map Grid.ofRows
private theorem box29527_6_gram3_right_eq : splitChild? row29527Orientation.signs box29527_6_gram3_run0 0 0 2 4 (-122767995788356) true = box29527_6_gram3_right := by decide +kernel

private def box29527_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_gram3_left.bind (run row29527Orientation.signs 31 0xb2a8b274ba64ba82b482b672b472b642b791b291b4707140b2a8b0749143b482ba52b791b291b0719470b2a884a6a264914390436472ba529432b4212140))).map Grid.toRows)
private def box29527_6_gram4_run0 : Option (Grid 12) := box29527_6_gram4_run0Rows.map Grid.ofRows
private theorem box29527_6_gram4_run0_eq : (box29527_6_gram3_left.bind (run row29527Orientation.signs 31 0xb2a8b274ba64ba82b482b672b472b642b791b291b4707140b2a8b0749143b482ba52b791b291b0719470b2a884a6a264914390436472ba529432b4212140)) = box29527_6_gram4_run0 := by decide +kernel

private theorem box29527_6_gram4_run : box29527_6_gram3_left.bind (run row29527Orientation.signs 31 0xb2a8b274ba64ba82b482b672b472b642b791b291b4707140b2a8b0749143b482ba52b791b291b0719470b2a884a6a264914390436472ba529432b4212140) = box29527_6_gram4_run0 :=
  box29527_6_gram4_run0_eq

def box29527_6_gram4 : Tree 12 := .close 31 0xb2a8b274ba64ba82b482b672b472b642b791b291b4707140b2a8b0749143b482ba52b791b291b0719470b2a884a6a264914390436472ba529432b4212140
private theorem box29527_6_gram4_checked : box29527_6_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box29527_6_gram4_run (by decide +kernel)

private def box29527_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_gram3_right.bind (run row29527Orientation.signs 32 0xb482b472b791b291b781b28181402140b2a881b784a6b493914321438742864280429432b791817032407140842081b7327480647062ba5287426042b791734084a6647286427042))).map Grid.toRows)
private def box29527_6_gram5_run0 : Option (Grid 12) := box29527_6_gram5_run0Rows.map Grid.ofRows
private theorem box29527_6_gram5_run0_eq : (box29527_6_gram3_right.bind (run row29527Orientation.signs 32 0xb482b472b791b291b781b28181402140b2a881b784a6b493914321438742864280429432b791817032407140842081b7327480647062ba5287426042b791734084a6647286427042)) = box29527_6_gram5_run0 := by decide +kernel

private def box29527_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_gram5_run0.bind (run row29527Orientation.signs 4 0xb482b472b791b291))).map Grid.toRows)
private def box29527_6_gram5_run32 : Option (Grid 12) := box29527_6_gram5_run32Rows.map Grid.ofRows
private theorem box29527_6_gram5_run32_eq : (box29527_6_gram5_run0.bind (run row29527Orientation.signs 4 0xb482b472b791b291)) = box29527_6_gram5_run32 := by decide +kernel

private theorem box29527_6_gram5_run : box29527_6_gram3_right.bind (run row29527Orientation.signs 36 0xb482b472b791b291b781b28181402140b2a881b784a6b493914321438742864280429432b791817032407140842081b7327480647062ba5287426042b791734084a6647286427042) = box29527_6_gram5_run32 :=
  run_from_eq row29527Orientation.signs 32 4 0xb482b472b791b291b781b28181402140b2a881b784a6b493914321438742864280429432b791817032407140842081b7327480647062ba5287426042b791734084a6647286427042 box29527_6_gram5_run0_eq (box29527_6_gram5_run32_eq)

def box29527_6_gram5 : Tree 12 := .close 36 0xb482b472b791b291b781b28181402140b2a881b784a6b493914321438742864280429432b791817032407140842081b7327480647062ba5287426042b791734084a6647286427042
private theorem box29527_6_gram5_checked : box29527_6_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box29527_6_gram5_run (by decide +kernel)

def box29527_6_gram3 : Tree 12 := .split 1 0xa264 2 4 (-122767995788356) box29527_6_gram4 box29527_6_gram5
private theorem box29527_6_gram3_checked : box29527_6_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box29527_6_gram3_run box29527_6_gram3_left_eq box29527_6_gram3_right_eq box29527_6_gram4_checked box29527_6_gram5_checked

def box29527_6_gram1 : Tree 12 := .split 0 0x0 2 4 (-140948408522429) box29527_6_gram2 box29527_6_gram3
private theorem box29527_6_gram1_checked : box29527_6_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_6_gram1_run box29527_6_gram1_left_eq box29527_6_gram1_right_eq box29527_6_gram2_checked box29527_6_gram3_checked

private theorem box29527_6_gram6_run : box29527_6_gram0_right.bind (run row29527Orientation.signs 0 0x0) = box29527_6_gram0_right :=
  run_from_zero row29527Orientation.signs 0 box29527_6_gram0_right

private def box29527_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_6_gram0_right 0 0 2 4 (-66081239503189) false).map Grid.toRows)
private def box29527_6_gram6_left : Option (Grid 12) := box29527_6_gram6_leftRows.map Grid.ofRows
private theorem box29527_6_gram6_left_eq : splitChild? row29527Orientation.signs box29527_6_gram0_right 0 0 2 4 (-66081239503189) false = box29527_6_gram6_left := by decide +kernel

private def box29527_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_6_gram0_right 0 0 2 4 (-66081239503189) true).map Grid.toRows)
private def box29527_6_gram6_right : Option (Grid 12) := box29527_6_gram6_rightRows.map Grid.ofRows
private theorem box29527_6_gram6_right_eq : splitChild? row29527Orientation.signs box29527_6_gram0_right 0 0 2 4 (-66081239503189) true = box29527_6_gram6_right := by decide +kernel

private def box29527_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_gram6_left.bind (run row29527Orientation.signs 32 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70b470817087607560874032407140214021303210b4a8b2a884a6b1a581a421a4a2847062874286428042ba71b0415041a740a140a130b4a884a6a08675a3546360438642ba71b0715061a7406340a1406140a1302130842063206397619784a6a0863274a0648064964286426042b7917340714084a694726472607286427042))).map Grid.toRows)
private def box29527_6_gram7_run0 : Option (Grid 12) := box29527_6_gram7_run0Rows.map Grid.ofRows
private theorem box29527_6_gram7_run0_eq : (box29527_6_gram6_left.bind (run row29527Orientation.signs 32 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70b470817087607560874032407140214021303210b4a8b2a884a6b1a581a421a4a2847062874286428042ba71b0415041a740a140a130b4a884a6a08675a3546360438642ba71b0715061a7406340a1406140a1302130842063206397619784a6a0863274a0648064964286426042b7917340714084a694726472607286427042)) = box29527_6_gram7_run0 := by decide +kernel

private def box29527_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_gram7_run0.bind (run row29527Orientation.signs 32 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70b470817087607560874032407140214021303210b4a8b2a884a6b1a581a421a4a2847062874286428042ba71b0415041a740a140a130b4a884a6a08675a35463))).map Grid.toRows)
private def box29527_6_gram7_run32 : Option (Grid 12) := box29527_6_gram7_run32Rows.map Grid.ofRows
private theorem box29527_6_gram7_run32_eq : (box29527_6_gram7_run0.bind (run row29527Orientation.signs 32 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70b470817087607560874032407140214021303210b4a8b2a884a6b1a581a421a4a2847062874286428042ba71b0415041a740a140a130b4a884a6a08675a35463)) = box29527_6_gram7_run32 := by decide +kernel

private def box29527_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_gram7_run32.bind (run row29527Orientation.signs 16 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70))).map Grid.toRows)
private def box29527_6_gram7_run64 : Option (Grid 12) := box29527_6_gram7_run64Rows.map Grid.ofRows
private theorem box29527_6_gram7_run64_eq : (box29527_6_gram7_run32.bind (run row29527Orientation.signs 16 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70)) = box29527_6_gram7_run64 := by decide +kernel

private theorem box29527_6_gram7_run : box29527_6_gram6_left.bind (run row29527Orientation.signs 80 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70b470817087607560874032407140214021303210b4a8b2a884a6b1a581a421a4a2847062874286428042ba71b0415041a740a140a130b4a884a6a08675a3546360438642ba71b0715061a7406340a1406140a1302130842063206397619784a6a0863274a0648064964286426042b7917340714084a694726472607286427042) = box29527_6_gram7_run64 :=
  run_from_eq row29527Orientation.signs 32 48 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70b470817087607560874032407140214021303210b4a8b2a884a6b1a581a421a4a2847062874286428042ba71b0415041a740a140a130b4a884a6a08675a3546360438642ba71b0715061a7406340a1406140a1302130842063206397619784a6a0863274a0648064964286426042b7917340714084a694726472607286427042 box29527_6_gram7_run0_eq (run_from_eq row29527Orientation.signs 32 16 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70b470817087607560874032407140214021303210b4a8b2a884a6b1a581a421a4a2847062874286428042ba71b0415041a740a140a130b4a884a6a08675a35463 box29527_6_gram7_run32_eq (box29527_6_gram7_run64_eq))

def box29527_6_gram7 : Tree 12 := .close 80 0x8420421042b884a6a6b5b675b684b493b293b392943294b1b791b281b341ba70b470817087607560874032407140214021303210b4a8b2a884a6b1a581a421a4a2847062874286428042ba71b0415041a740a140a130b4a884a6a08675a3546360438642ba71b0715061a7406340a1406140a1302130842063206397619784a6a0863274a0648064964286426042b7917340714084a694726472607286427042
private theorem box29527_6_gram7_checked : box29527_6_gram7.checkToFrom row29527Orientation.signs (fun _ => false) box29527_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box29527_6_gram7_run (by decide +kernel)

private def box29527_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_6_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240))).map Grid.toRows)
private def box29527_6_gram8_run0 : Option (Grid 12) := box29527_6_gram8_run0Rows.map Grid.ofRows
private theorem box29527_6_gram8_run0_eq : (box29527_6_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240)) = box29527_6_gram8_run0 := by decide +kernel

private theorem box29527_6_gram8_run : box29527_6_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240) = box29527_6_gram8_run0 :=
  box29527_6_gram8_run0_eq

def box29527_6_gram8 : Tree 12 := .close 3 0x947294323240
private theorem box29527_6_gram8_checked : box29527_6_gram8.checkToFrom row29527Orientation.signs (fun _ => false) box29527_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box29527_6_gram8_run (by decide +kernel)

def box29527_6_gram6 : Tree 12 := .split 0 0x0 2 4 (-66081239503189) box29527_6_gram7 box29527_6_gram8
private theorem box29527_6_gram6_checked : box29527_6_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_6_gram6_run box29527_6_gram6_left_eq box29527_6_gram6_right_eq box29527_6_gram7_checked box29527_6_gram8_checked

def box29527_6_gram0 : Tree 12 := .split 7 0x84a69473a043b092327073407310 2 4 (-104587583054282) box29527_6_gram1 box29527_6_gram6
private theorem box29527_6_gram0_checked : box29527_6_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_6_start = true :=
  Tree.checkToFrom_split_eq box29527_6_gram0_run box29527_6_gram0_left_eq box29527_6_gram0_right_eq box29527_6_gram1_checked box29527_6_gram6_checked

def box29527_6 : CoherenceTree 12 := .box box29527_6_gram0

theorem box29527_6_checked : box29527_6.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box29527_6_gram0)
    box29527_6_start_eq box29527_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
