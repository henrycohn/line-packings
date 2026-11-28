module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box11145_12_start : Option (Grid 12) := box11145_12_startRows.map Grid.ofRows
private theorem box11145_12_start_eq : (some (angleStart row11145Pattern row11145Cuts (208221114021707, 208959985835573))) = box11145_12_start := by decide +kernel

private def box11145_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_12_start.bind (run row11145Orientation.signs 26 0x95b7b4979387b176746597ba95bab7a975a9b3a9b3a8a9b7a8b795b7ba97b897a89797bab8a9b7a975a9ba97b38797baba757261))).map Grid.toRows)
private def box11145_12_gram0_run0 : Option (Grid 12) := box11145_12_gram0_run0Rows.map Grid.ofRows
private theorem box11145_12_gram0_run0_eq : (box11145_12_start.bind (run row11145Orientation.signs 26 0x95b7b4979387b176746597ba95bab7a975a9b3a9b3a8a9b7a8b795b7ba97b897a89797bab8a9b7a975a9ba97b38797baba757261)) = box11145_12_gram0_run0 := by decide +kernel

private theorem box11145_12_gram0_run : box11145_12_start.bind (run row11145Orientation.signs 26 0x95b7b4979387b176746597ba95bab7a975a9b3a9b3a8a9b7a8b795b7ba97b897a89797bab8a9b7a975a9ba97b38797baba757261) = box11145_12_gram0_run0 :=
  box11145_12_gram0_run0_eq

private def box11145_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_12_gram0_run0 0 0 3 4 (95645546831428) false).map Grid.toRows)
private def box11145_12_gram0_left : Option (Grid 12) := box11145_12_gram0_leftRows.map Grid.ofRows
private theorem box11145_12_gram0_left_eq : splitChild? row11145Orientation.signs box11145_12_gram0_run0 0 0 3 4 (95645546831428) false = box11145_12_gram0_left := by decide +kernel

private def box11145_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_12_gram0_run0 0 0 3 4 (95645546831428) true).map Grid.toRows)
private def box11145_12_gram0_right : Option (Grid 12) := box11145_12_gram0_rightRows.map Grid.ofRows
private theorem box11145_12_gram0_right_eq : splitChild? row11145Orientation.signs box11145_12_gram0_run0 0 0 3 4 (95645546831428) true = box11145_12_gram0_right := by decide +kernel

private def box11145_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_12_gram0_left.bind (run row11145Orientation.signs 6 0x3210214072a4b4a374834031))).map Grid.toRows)
private def box11145_12_gram1_run0 : Option (Grid 12) := box11145_12_gram1_run0Rows.map Grid.ofRows
private theorem box11145_12_gram1_run0_eq : (box11145_12_gram0_left.bind (run row11145Orientation.signs 6 0x3210214072a4b4a374834031)) = box11145_12_gram1_run0 := by decide +kernel

private theorem box11145_12_gram1_run : box11145_12_gram0_left.bind (run row11145Orientation.signs 6 0x3210214072a4b4a374834031) = box11145_12_gram1_run0 :=
  box11145_12_gram1_run0_eq

private def box11145_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_12_gram1_run0 0 0 4 7 (-111950074787299) false).map Grid.toRows)
private def box11145_12_gram1_left : Option (Grid 12) := box11145_12_gram1_leftRows.map Grid.ofRows
private theorem box11145_12_gram1_left_eq : splitChild? row11145Orientation.signs box11145_12_gram1_run0 0 0 4 7 (-111950074787299) false = box11145_12_gram1_left := by decide +kernel

private def box11145_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_12_gram1_run0 0 0 4 7 (-111950074787299) true).map Grid.toRows)
private def box11145_12_gram1_right : Option (Grid 12) := box11145_12_gram1_rightRows.map Grid.ofRows
private theorem box11145_12_gram1_right_eq : splitChild? row11145Orientation.signs box11145_12_gram1_run0 0 0 4 7 (-111950074787299) true = box11145_12_gram1_right := by decide +kernel

private def box11145_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_12_gram1_left.bind (run row11145Orientation.signs 20 0x312032bab3a9a297219472b1b271924121303294927192b59254b27154bab497b197b19493749174))).map Grid.toRows)
private def box11145_12_gram2_run0 : Option (Grid 12) := box11145_12_gram2_run0Rows.map Grid.ofRows
private theorem box11145_12_gram2_run0_eq : (box11145_12_gram1_left.bind (run row11145Orientation.signs 20 0x312032bab3a9a297219472b1b271924121303294927192b59254b27154bab497b197b19493749174)) = box11145_12_gram2_run0 := by decide +kernel

private theorem box11145_12_gram2_run : box11145_12_gram1_left.bind (run row11145Orientation.signs 20 0x312032bab3a9a297219472b1b271924121303294927192b59254b27154bab497b197b19493749174) = box11145_12_gram2_run0 :=
  box11145_12_gram2_run0_eq

def box11145_12_gram2 : Tree 12 := .close 20 0x312032bab3a9a297219472b1b271924121303294927192b59254b27154bab497b197b19493749174
private theorem box11145_12_gram2_checked : box11145_12_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11145_12_gram2_run (by decide +kernel)

private def box11145_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_12_gram1_right.bind (run row11145Orientation.signs 13 0x917291429271213092ba32baa2b642b6b2a6b47692b572a4a674))).map Grid.toRows)
private def box11145_12_gram3_run0 : Option (Grid 12) := box11145_12_gram3_run0Rows.map Grid.ofRows
private theorem box11145_12_gram3_run0_eq : (box11145_12_gram1_right.bind (run row11145Orientation.signs 13 0x917291429271213092ba32baa2b642b6b2a6b47692b572a4a674)) = box11145_12_gram3_run0 := by decide +kernel

private theorem box11145_12_gram3_run : box11145_12_gram1_right.bind (run row11145Orientation.signs 13 0x917291429271213092ba32baa2b642b6b2a6b47692b572a4a674) = box11145_12_gram3_run0 :=
  box11145_12_gram3_run0_eq

def box11145_12_gram3 : Tree 12 := .close 13 0x917291429271213092ba32baa2b642b6b2a6b47692b572a4a674
private theorem box11145_12_gram3_checked : box11145_12_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_12_gram3_run (by decide +kernel)

def box11145_12_gram1 : Tree 12 := .split 6 0x3210214072a4b4a374834031 4 7 (-111950074787299) box11145_12_gram2 box11145_12_gram3
private theorem box11145_12_gram1_checked : box11145_12_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_12_gram1_run box11145_12_gram1_left_eq box11145_12_gram1_right_eq box11145_12_gram2_checked box11145_12_gram3_checked

private def box11145_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_12_gram0_right.bind (run row11145Orientation.signs 9 0x432032baa27672b4b3a4b4a37483a6434031))).map Grid.toRows)
private def box11145_12_gram4_run0 : Option (Grid 12) := box11145_12_gram4_run0Rows.map Grid.ofRows
private theorem box11145_12_gram4_run0_eq : (box11145_12_gram0_right.bind (run row11145Orientation.signs 9 0x432032baa27672b4b3a4b4a37483a6434031)) = box11145_12_gram4_run0 := by decide +kernel

private theorem box11145_12_gram4_run : box11145_12_gram0_right.bind (run row11145Orientation.signs 9 0x432032baa27672b4b3a4b4a37483a6434031) = box11145_12_gram4_run0 :=
  box11145_12_gram4_run0_eq

def box11145_12_gram4 : Tree 12 := .close 9 0x432032baa27672b4b3a4b4a37483a6434031
private theorem box11145_12_gram4_checked : box11145_12_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box11145_12_gram4_run (by decide +kernel)

def box11145_12_gram0 : Tree 12 := .split 26 0x95b7b4979387b176746597ba95bab7a975a9b3a9b3a8a9b7a8b795b7ba97b897a89797bab8a9b7a975a9ba97b38797baba757261 3 4 (95645546831428) box11145_12_gram1 box11145_12_gram4
private theorem box11145_12_gram0_checked : box11145_12_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_12_start = true :=
  Tree.checkToFrom_split_eq box11145_12_gram0_run box11145_12_gram0_left_eq box11145_12_gram0_right_eq box11145_12_gram1_checked box11145_12_gram4_checked

def box11145_12 : CoherenceTree 12 := .box box11145_12_gram0

theorem box11145_12_checked : box11145_12.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box11145_12_gram0)
    box11145_12_start_eq box11145_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
