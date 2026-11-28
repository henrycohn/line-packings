module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17160 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17160_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17160Pattern row17160Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box17160_9_start : Option (Grid 12) := box17160_9_startRows.map Grid.ofRows
private theorem box17160_9_start_eq : (some (angleStart row17160Pattern row17160Cuts (208590549928640, 208959985835573))) = box17160_9_start := by decide +kernel

private def box17160_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_9_start.bind (run row17160Orientation.signs 2 0x61848264))).map Grid.toRows)
private def box17160_9_gram0_run0 : Option (Grid 12) := box17160_9_gram0_run0Rows.map Grid.ofRows
private theorem box17160_9_gram0_run0_eq : (box17160_9_start.bind (run row17160Orientation.signs 2 0x61848264)) = box17160_9_gram0_run0 := by decide +kernel

private theorem box17160_9_gram0_run : box17160_9_start.bind (run row17160Orientation.signs 2 0x61848264) = box17160_9_gram0_run0 :=
  box17160_9_gram0_run0_eq

private def box17160_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_9_gram0_run0 0 0 4 7 (-132560542895747) false).map Grid.toRows)
private def box17160_9_gram0_left : Option (Grid 12) := box17160_9_gram0_leftRows.map Grid.ofRows
private theorem box17160_9_gram0_left_eq : splitChild? row17160Orientation.signs box17160_9_gram0_run0 0 0 4 7 (-132560542895747) false = box17160_9_gram0_left := by decide +kernel

private def box17160_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_9_gram0_run0 0 0 4 7 (-132560542895747) true).map Grid.toRows)
private def box17160_9_gram0_right : Option (Grid 12) := box17160_9_gram0_rightRows.map Grid.ofRows
private theorem box17160_9_gram0_right_eq : splitChild? row17160Orientation.signs box17160_9_gram0_run0 0 0 4 7 (-132560542895747) true = box17160_9_gram0_right := by decide +kernel

private theorem box17160_9_gram1_run : box17160_9_gram0_left.bind (run row17160Orientation.signs 0 0x0) = box17160_9_gram0_left :=
  run_from_zero row17160Orientation.signs 0 box17160_9_gram0_left

private def box17160_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_9_gram0_left 0 0 4 7 (-170760264365660) false).map Grid.toRows)
private def box17160_9_gram1_left : Option (Grid 12) := box17160_9_gram1_leftRows.map Grid.ofRows
private theorem box17160_9_gram1_left_eq : splitChild? row17160Orientation.signs box17160_9_gram0_left 0 0 4 7 (-170760264365660) false = box17160_9_gram1_left := by decide +kernel

private def box17160_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_9_gram0_left 0 0 4 7 (-170760264365660) true).map Grid.toRows)
private def box17160_9_gram1_right : Option (Grid 12) := box17160_9_gram1_rightRows.map Grid.ofRows
private theorem box17160_9_gram1_right_eq : splitChild? row17160Orientation.signs box17160_9_gram0_left 0 0 4 7 (-170760264365660) true = box17160_9_gram1_right := by decide +kernel

private def box17160_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_9_gram1_left.bind (run row17160Orientation.signs 4 0x4021a6b7a276a674))).map Grid.toRows)
private def box17160_9_gram2_run0 : Option (Grid 12) := box17160_9_gram2_run0Rows.map Grid.ofRows
private theorem box17160_9_gram2_run0_eq : (box17160_9_gram1_left.bind (run row17160Orientation.signs 4 0x4021a6b7a276a674)) = box17160_9_gram2_run0 := by decide +kernel

private theorem box17160_9_gram2_run : box17160_9_gram1_left.bind (run row17160Orientation.signs 4 0x4021a6b7a276a674) = box17160_9_gram2_run0 :=
  box17160_9_gram2_run0_eq

private def box17160_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_9_gram2_run0 0 0 4 7 (-189860125100617) false).map Grid.toRows)
private def box17160_9_gram2_left : Option (Grid 12) := box17160_9_gram2_leftRows.map Grid.ofRows
private theorem box17160_9_gram2_left_eq : splitChild? row17160Orientation.signs box17160_9_gram2_run0 0 0 4 7 (-189860125100617) false = box17160_9_gram2_left := by decide +kernel

private def box17160_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_9_gram2_run0 0 0 4 7 (-189860125100617) true).map Grid.toRows)
private def box17160_9_gram2_right : Option (Grid 12) := box17160_9_gram2_rightRows.map Grid.ofRows
private theorem box17160_9_gram2_right_eq : splitChild? row17160Orientation.signs box17160_9_gram2_run0 0 0 4 7 (-189860125100617) true = box17160_9_gram2_right := by decide +kernel

private def box17160_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_9_gram2_left.bind (run row17160Orientation.signs 32 0x62a4a684a284a674826486ba84bab8a77486847642b5b8a4876486ba84bab8a7b89797b6b8768476b975756287a165b7b276b6a4716487a2654282a12140a6b782a7a2764276b7a461a4a6748764))).map Grid.toRows)
private def box17160_9_gram3_run0 : Option (Grid 12) := box17160_9_gram3_run0Rows.map Grid.ofRows
private theorem box17160_9_gram3_run0_eq : (box17160_9_gram2_left.bind (run row17160Orientation.signs 32 0x62a4a684a284a674826486ba84bab8a77486847642b5b8a4876486ba84bab8a7b89797b6b8768476b975756287a165b7b276b6a4716487a2654282a12140a6b782a7a2764276b7a461a4a6748764)) = box17160_9_gram3_run0 := by decide +kernel

private def box17160_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_9_gram3_run0.bind (run row17160Orientation.signs 7 0x62a4a684a284a674826486ba84ba))).map Grid.toRows)
private def box17160_9_gram3_run32 : Option (Grid 12) := box17160_9_gram3_run32Rows.map Grid.ofRows
private theorem box17160_9_gram3_run32_eq : (box17160_9_gram3_run0.bind (run row17160Orientation.signs 7 0x62a4a684a284a674826486ba84ba)) = box17160_9_gram3_run32 := by decide +kernel

private theorem box17160_9_gram3_run : box17160_9_gram2_left.bind (run row17160Orientation.signs 39 0x62a4a684a284a674826486ba84bab8a77486847642b5b8a4876486ba84bab8a7b89797b6b8768476b975756287a165b7b276b6a4716487a2654282a12140a6b782a7a2764276b7a461a4a6748764) = box17160_9_gram3_run32 :=
  run_from_eq row17160Orientation.signs 32 7 0x62a4a684a284a674826486ba84bab8a77486847642b5b8a4876486ba84bab8a7b89797b6b8768476b975756287a165b7b276b6a4716487a2654282a12140a6b782a7a2764276b7a461a4a6748764 box17160_9_gram3_run0_eq (box17160_9_gram3_run32_eq)

def box17160_9_gram3 : Tree 12 := .close 39 0x62a4a684a284a674826486ba84bab8a77486847642b5b8a4876486ba84bab8a7b89797b6b8768476b975756287a165b7b276b6a4716487a2654282a12140a6b782a7a2764276b7a461a4a6748764
private theorem box17160_9_gram3_checked : box17160_9_gram3.checkToFrom row17160Orientation.signs (fun _ => false) box17160_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box17160_9_gram3_run (by decide +kernel)

private def box17160_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_9_gram2_right.bind (run row17160Orientation.signs 8 0x42b5b2a442b5b2a442b5b2a4a2744276))).map Grid.toRows)
private def box17160_9_gram4_run0 : Option (Grid 12) := box17160_9_gram4_run0Rows.map Grid.ofRows
private theorem box17160_9_gram4_run0_eq : (box17160_9_gram2_right.bind (run row17160Orientation.signs 8 0x42b5b2a442b5b2a442b5b2a4a2744276)) = box17160_9_gram4_run0 := by decide +kernel

private theorem box17160_9_gram4_run : box17160_9_gram2_right.bind (run row17160Orientation.signs 8 0x42b5b2a442b5b2a442b5b2a4a2744276) = box17160_9_gram4_run0 :=
  box17160_9_gram4_run0_eq

def box17160_9_gram4 : Tree 12 := .close 8 0x42b5b2a442b5b2a442b5b2a4a2744276
private theorem box17160_9_gram4_checked : box17160_9_gram4.checkToFrom row17160Orientation.signs (fun _ => false) box17160_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box17160_9_gram4_run (by decide +kernel)

def box17160_9_gram2 : Tree 12 := .split 4 0x4021a6b7a276a674 4 7 (-189860125100617) box17160_9_gram3 box17160_9_gram4
private theorem box17160_9_gram2_checked : box17160_9_gram2.checkToFrom row17160Orientation.signs (fun _ => false) box17160_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box17160_9_gram2_run box17160_9_gram2_left_eq box17160_9_gram2_right_eq box17160_9_gram3_checked box17160_9_gram4_checked

private def box17160_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_9_gram1_right.bind (run row17160Orientation.signs 25 0x42b5b2a4a26442b5b2a4a27642b5a672b276a276b6a4a672a642a276a672a276a672a642a276a672a642a2764276b7a4a674))).map Grid.toRows)
private def box17160_9_gram5_run0 : Option (Grid 12) := box17160_9_gram5_run0Rows.map Grid.ofRows
private theorem box17160_9_gram5_run0_eq : (box17160_9_gram1_right.bind (run row17160Orientation.signs 25 0x42b5b2a4a26442b5b2a4a27642b5a672b276a276b6a4a672a642a276a672a276a672a642a276a672a642a2764276b7a4a674)) = box17160_9_gram5_run0 := by decide +kernel

private theorem box17160_9_gram5_run : box17160_9_gram1_right.bind (run row17160Orientation.signs 25 0x42b5b2a4a26442b5b2a4a27642b5a672b276a276b6a4a672a642a276a672a276a672a642a276a672a642a2764276b7a4a674) = box17160_9_gram5_run0 :=
  box17160_9_gram5_run0_eq

def box17160_9_gram5 : Tree 12 := .close 25 0x42b5b2a4a26442b5b2a4a27642b5a672b276a276b6a4a672a642a276a672a276a672a642a276a672a642a2764276b7a4a674
private theorem box17160_9_gram5_checked : box17160_9_gram5.checkToFrom row17160Orientation.signs (fun _ => false) box17160_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box17160_9_gram5_run (by decide +kernel)

def box17160_9_gram1 : Tree 12 := .split 0 0x0 4 7 (-170760264365660) box17160_9_gram2 box17160_9_gram5
private theorem box17160_9_gram1_checked : box17160_9_gram1.checkToFrom row17160Orientation.signs (fun _ => false) box17160_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17160_9_gram1_run box17160_9_gram1_left_eq box17160_9_gram1_right_eq box17160_9_gram2_checked box17160_9_gram5_checked

private def box17160_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_9_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17160_9_gram6_run0 : Option (Grid 12) := box17160_9_gram6_run0Rows.map Grid.ofRows
private theorem box17160_9_gram6_run0_eq : (box17160_9_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674)) = box17160_9_gram6_run0 := by decide +kernel

private theorem box17160_9_gram6_run : box17160_9_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674) = box17160_9_gram6_run0 :=
  box17160_9_gram6_run0_eq

def box17160_9_gram6 : Tree 12 := .close 2 0x62a7a674
private theorem box17160_9_gram6_checked : box17160_9_gram6.checkToFrom row17160Orientation.signs (fun _ => false) box17160_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box17160_9_gram6_run (by decide +kernel)

def box17160_9_gram0 : Tree 12 := .split 2 0x61848264 4 7 (-132560542895747) box17160_9_gram1 box17160_9_gram6
private theorem box17160_9_gram0_checked : box17160_9_gram0.checkToFrom row17160Orientation.signs (fun _ => false) box17160_9_start = true :=
  Tree.checkToFrom_split_eq box17160_9_gram0_run box17160_9_gram0_left_eq box17160_9_gram0_right_eq box17160_9_gram1_checked box17160_9_gram6_checked

def box17160_9 : CoherenceTree 12 := .box box17160_9_gram0

theorem box17160_9_checked : box17160_9.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17160Pattern) (s := row17160Orientation.signs) (cuts := row17160Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17160_9_gram0)
    box17160_9_start_eq box17160_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
