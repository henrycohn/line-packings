module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11145_10_start : Option (Grid 12) := box11145_10_startRows.map Grid.ofRows
private theorem box11145_10_start_eq : (some (angleStart row11145Pattern row11145Cuts (207482242207841, 207851678114774))) = box11145_10_start := by decide +kernel

private def box11145_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_10_start.bind (run row11145Orientation.signs 22 0x95b79387746597ba95ba75a9b3a8a8b795b7ba97b897a89797bab8a975a995b7ba97b38797bab176ba757261))).map Grid.toRows)
private def box11145_10_gram0_run0 : Option (Grid 12) := box11145_10_gram0_run0Rows.map Grid.ofRows
private theorem box11145_10_gram0_run0_eq : (box11145_10_start.bind (run row11145Orientation.signs 22 0x95b79387746597ba95ba75a9b3a8a8b795b7ba97b897a89797bab8a975a995b7ba97b38797bab176ba757261)) = box11145_10_gram0_run0 := by decide +kernel

private theorem box11145_10_gram0_run : box11145_10_start.bind (run row11145Orientation.signs 22 0x95b79387746597ba95ba75a9b3a8a8b795b7ba97b897a89797bab8a975a995b7ba97b38797bab176ba757261) = box11145_10_gram0_run0 :=
  box11145_10_gram0_run0_eq

private def box11145_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_10_gram0_run0 0 0 3 4 (103659857800506) false).map Grid.toRows)
private def box11145_10_gram0_left : Option (Grid 12) := box11145_10_gram0_leftRows.map Grid.ofRows
private theorem box11145_10_gram0_left_eq : splitChild? row11145Orientation.signs box11145_10_gram0_run0 0 0 3 4 (103659857800506) false = box11145_10_gram0_left := by decide +kernel

private def box11145_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_10_gram0_run0 0 0 3 4 (103659857800506) true).map Grid.toRows)
private def box11145_10_gram0_right : Option (Grid 12) := box11145_10_gram0_rightRows.map Grid.ofRows
private theorem box11145_10_gram0_right_eq : splitChild? row11145Orientation.signs box11145_10_gram0_run0 0 0 3 4 (103659857800506) true = box11145_10_gram0_right := by decide +kernel

private def box11145_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_10_gram0_left.bind (run row11145Orientation.signs 5 0x321092412140b4a34031))).map Grid.toRows)
private def box11145_10_gram1_run0 : Option (Grid 12) := box11145_10_gram1_run0Rows.map Grid.ofRows
private theorem box11145_10_gram1_run0_eq : (box11145_10_gram0_left.bind (run row11145Orientation.signs 5 0x321092412140b4a34031)) = box11145_10_gram1_run0 := by decide +kernel

private theorem box11145_10_gram1_run : box11145_10_gram0_left.bind (run row11145Orientation.signs 5 0x321092412140b4a34031) = box11145_10_gram1_run0 :=
  box11145_10_gram1_run0_eq

private def box11145_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_10_gram1_run0 0 0 4 7 (-110507914098437) false).map Grid.toRows)
private def box11145_10_gram1_left : Option (Grid 12) := box11145_10_gram1_leftRows.map Grid.ofRows
private theorem box11145_10_gram1_left_eq : splitChild? row11145Orientation.signs box11145_10_gram1_run0 0 0 4 7 (-110507914098437) false = box11145_10_gram1_left := by decide +kernel

private def box11145_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_10_gram1_run0 0 0 4 7 (-110507914098437) true).map Grid.toRows)
private def box11145_10_gram1_right : Option (Grid 12) := box11145_10_gram1_rightRows.map Grid.ofRows
private theorem box11145_10_gram1_right_eq : splitChild? row11145Orientation.signs box11145_10_gram1_run0 0 0 4 7 (-110507914098437) true = box11145_10_gram1_right := by decide +kernel

private def box11145_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_10_gram1_left.bind (run row11145Orientation.signs 5 0x92b5b194b254b4979174))).map Grid.toRows)
private def box11145_10_gram2_run0 : Option (Grid 12) := box11145_10_gram2_run0Rows.map Grid.ofRows
private theorem box11145_10_gram2_run0_eq : (box11145_10_gram1_left.bind (run row11145Orientation.signs 5 0x92b5b194b254b4979174)) = box11145_10_gram2_run0 := by decide +kernel

private theorem box11145_10_gram2_run : box11145_10_gram1_left.bind (run row11145Orientation.signs 5 0x92b5b194b254b4979174) = box11145_10_gram2_run0 :=
  box11145_10_gram2_run0_eq

private def box11145_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_10_gram2_run0 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11145_10_gram2_left : Option (Grid 12) := box11145_10_gram2_leftRows.map Grid.ofRows
private theorem box11145_10_gram2_left_eq : splitChild? row11145Orientation.signs box11145_10_gram2_run0 0 0 3 4 (64032788332378) false = box11145_10_gram2_left := by decide +kernel

private def box11145_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_10_gram2_run0 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11145_10_gram2_right : Option (Grid 12) := box11145_10_gram2_rightRows.map Grid.ofRows
private theorem box11145_10_gram2_right_eq : splitChild? row11145Orientation.signs box11145_10_gram2_run0 0 0 3 4 (64032788332378) true = box11145_10_gram2_right := by decide +kernel

private def box11145_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_10_gram2_left.bind (run row11145Orientation.signs 32 0x42b3b49343b2b3a24392b36293426342b2717261924121303210a29792b5b294329421949243924121303294321092b5b27192712140b19772a49174b4a392a37483a2434031))).map Grid.toRows)
private def box11145_10_gram3_run0 : Option (Grid 12) := box11145_10_gram3_run0Rows.map Grid.ofRows
private theorem box11145_10_gram3_run0_eq : (box11145_10_gram2_left.bind (run row11145Orientation.signs 32 0x42b3b49343b2b3a24392b36293426342b2717261924121303210a29792b5b294329421949243924121303294321092b5b27192712140b19772a49174b4a392a37483a2434031)) = box11145_10_gram3_run0 := by decide +kernel

private def box11145_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_10_gram3_run0.bind (run row11145Orientation.signs 3 0x42b3b49343b2))).map Grid.toRows)
private def box11145_10_gram3_run32 : Option (Grid 12) := box11145_10_gram3_run32Rows.map Grid.ofRows
private theorem box11145_10_gram3_run32_eq : (box11145_10_gram3_run0.bind (run row11145Orientation.signs 3 0x42b3b49343b2)) = box11145_10_gram3_run32 := by decide +kernel

private theorem box11145_10_gram3_run : box11145_10_gram2_left.bind (run row11145Orientation.signs 35 0x42b3b49343b2b3a24392b36293426342b2717261924121303210a29792b5b294329421949243924121303294321092b5b27192712140b19772a49174b4a392a37483a2434031) = box11145_10_gram3_run32 :=
  run_from_eq row11145Orientation.signs 32 3 0x42b3b49343b2b3a24392b36293426342b2717261924121303210a29792b5b294329421949243924121303294321092b5b27192712140b19772a49174b4a392a37483a2434031 box11145_10_gram3_run0_eq (box11145_10_gram3_run32_eq)

def box11145_10_gram3 : Tree 12 := .close 35 0x42b3b49343b2b3a24392b36293426342b2717261924121303210a29792b5b294329421949243924121303294321092b5b27192712140b19772a49174b4a392a37483a2434031
private theorem box11145_10_gram3_checked : box11145_10_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box11145_10_gram3_run (by decide +kernel)

private def box11145_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_10_gram2_right.bind (run row11145Orientation.signs 9 0x3120329421949374917492a37483a2439143))).map Grid.toRows)
private def box11145_10_gram4_run0 : Option (Grid 12) := box11145_10_gram4_run0Rows.map Grid.ofRows
private theorem box11145_10_gram4_run0_eq : (box11145_10_gram2_right.bind (run row11145Orientation.signs 9 0x3120329421949374917492a37483a2439143)) = box11145_10_gram4_run0 := by decide +kernel

private theorem box11145_10_gram4_run : box11145_10_gram2_right.bind (run row11145Orientation.signs 9 0x3120329421949374917492a37483a2439143) = box11145_10_gram4_run0 :=
  box11145_10_gram4_run0_eq

def box11145_10_gram4 : Tree 12 := .close 9 0x3120329421949374917492a37483a2439143
private theorem box11145_10_gram4_checked : box11145_10_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box11145_10_gram4_run (by decide +kernel)

def box11145_10_gram2 : Tree 12 := .split 5 0x92b5b194b254b4979174 3 4 (64032788332378) box11145_10_gram3 box11145_10_gram4
private theorem box11145_10_gram2_checked : box11145_10_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11145_10_gram2_run box11145_10_gram2_left_eq box11145_10_gram2_right_eq box11145_10_gram3_checked box11145_10_gram4_checked

private def box11145_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_10_gram1_right.bind (run row11145Orientation.signs 19 0x321032bab3a92194927391a293429271213092ba32a9b2a6a27692b5b26565a472a4a6747264))).map Grid.toRows)
private def box11145_10_gram5_run0 : Option (Grid 12) := box11145_10_gram5_run0Rows.map Grid.ofRows
private theorem box11145_10_gram5_run0_eq : (box11145_10_gram1_right.bind (run row11145Orientation.signs 19 0x321032bab3a92194927391a293429271213092ba32a9b2a6a27692b5b26565a472a4a6747264)) = box11145_10_gram5_run0 := by decide +kernel

private theorem box11145_10_gram5_run : box11145_10_gram1_right.bind (run row11145Orientation.signs 19 0x321032bab3a92194927391a293429271213092ba32a9b2a6a27692b5b26565a472a4a6747264) = box11145_10_gram5_run0 :=
  box11145_10_gram5_run0_eq

def box11145_10_gram5 : Tree 12 := .close 19 0x321032bab3a92194927391a293429271213092ba32a9b2a6a27692b5b26565a472a4a6747264
private theorem box11145_10_gram5_checked : box11145_10_gram5.checkToFrom row11145Orientation.signs (fun _ => false) box11145_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_10_gram5_run (by decide +kernel)

def box11145_10_gram1 : Tree 12 := .split 5 0x321092412140b4a34031 4 7 (-110507914098437) box11145_10_gram2 box11145_10_gram5
private theorem box11145_10_gram1_checked : box11145_10_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_10_gram1_run box11145_10_gram1_left_eq box11145_10_gram1_right_eq box11145_10_gram2_checked box11145_10_gram5_checked

private def box11145_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_10_gram0_right.bind (run row11145Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11145_10_gram6_run0 : Option (Grid 12) := box11145_10_gram6_run0Rows.map Grid.ofRows
private theorem box11145_10_gram6_run0_eq : (box11145_10_gram0_right.bind (run row11145Orientation.signs 1 0x3041)) = box11145_10_gram6_run0 := by decide +kernel

private theorem box11145_10_gram6_run : box11145_10_gram0_right.bind (run row11145Orientation.signs 1 0x3041) = box11145_10_gram6_run0 :=
  box11145_10_gram6_run0_eq

def box11145_10_gram6 : Tree 12 := .close 1 0x3041
private theorem box11145_10_gram6_checked : box11145_10_gram6.checkToFrom row11145Orientation.signs (fun _ => false) box11145_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box11145_10_gram6_run (by decide +kernel)

def box11145_10_gram0 : Tree 12 := .split 22 0x95b79387746597ba95ba75a9b3a8a8b795b7ba97b897a89797bab8a975a995b7ba97b38797bab176ba757261 3 4 (103659857800506) box11145_10_gram1 box11145_10_gram6
private theorem box11145_10_gram0_checked : box11145_10_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_10_start = true :=
  Tree.checkToFrom_split_eq box11145_10_gram0_run box11145_10_gram0_left_eq box11145_10_gram0_right_eq box11145_10_gram1_checked box11145_10_gram6_checked

def box11145_10 : CoherenceTree 12 := .box box11145_10_gram0

theorem box11145_10_checked : box11145_10.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11145_10_gram0)
    box11145_10_start_eq box11145_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
