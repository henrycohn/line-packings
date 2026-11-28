module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box17459_0_start : Option (Grid 12) := box17459_0_startRows.map Grid.ofRows
private theorem box17459_0_start_eq : (some (angleStart row17459Pattern row17459Cuts (203787883138514, 204526754952379))) = box17459_0_start := by decide +kernel

private def box17459_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_0_start.bind (run row17459Orientation.signs 7 0x213040313280b6984253b0824391))).map Grid.toRows)
private def box17459_0_gram0_run0 : Option (Grid 12) := box17459_0_gram0_run0Rows.map Grid.ofRows
private theorem box17459_0_gram0_run0_eq : (box17459_0_start.bind (run row17459Orientation.signs 7 0x213040313280b6984253b0824391)) = box17459_0_gram0_run0 := by decide +kernel

private theorem box17459_0_gram0_run : box17459_0_start.bind (run row17459Orientation.signs 7 0x213040313280b6984253b0824391) = box17459_0_gram0_run0 :=
  box17459_0_gram0_run0_eq

private def box17459_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_0_gram0_run0 0 0 0 5 (106471156089714) false).map Grid.toRows)
private def box17459_0_gram0_left : Option (Grid 12) := box17459_0_gram0_leftRows.map Grid.ofRows
private theorem box17459_0_gram0_left_eq : splitChild? row17459Orientation.signs box17459_0_gram0_run0 0 0 0 5 (106471156089714) false = box17459_0_gram0_left := by decide +kernel

private def box17459_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_0_gram0_run0 0 0 0 5 (106471156089714) true).map Grid.toRows)
private def box17459_0_gram0_right : Option (Grid 12) := box17459_0_gram0_rightRows.map Grid.ofRows
private theorem box17459_0_gram0_right_eq : splitChild? row17459Orientation.signs box17459_0_gram0_run0 0 0 0 5 (106471156089714) true = box17459_0_gram0_right := by decide +kernel

private def box17459_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_0_gram0_left.bind (run row17459Orientation.signs 14 0x8352321021b882b7b2878762b2817650213032102150513050626590))).map Grid.toRows)
private def box17459_0_gram1_run0 : Option (Grid 12) := box17459_0_gram1_run0Rows.map Grid.ofRows
private theorem box17459_0_gram1_run0_eq : (box17459_0_gram0_left.bind (run row17459Orientation.signs 14 0x8352321021b882b7b2878762b2817650213032102150513050626590)) = box17459_0_gram1_run0 := by decide +kernel

private theorem box17459_0_gram1_run : box17459_0_gram0_left.bind (run row17459Orientation.signs 14 0x8352321021b882b7b2878762b2817650213032102150513050626590) = box17459_0_gram1_run0 :=
  box17459_0_gram1_run0_eq

def box17459_0_gram1 : Tree 12 := .close 14 0x8352321021b882b7b2878762b2817650213032102150513050626590
private theorem box17459_0_gram1_checked : box17459_0_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box17459_0_gram1_run (by decide +kernel)

private def box17459_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_0_gram0_right.bind (run row17459Orientation.signs 27 0x90b6b096b67276a2b287a286a8b484534310a296a9b4ba42b28192814031b69043108193914340318490918021804310b09480534053))).map Grid.toRows)
private def box17459_0_gram2_run0 : Option (Grid 12) := box17459_0_gram2_run0Rows.map Grid.ofRows
private theorem box17459_0_gram2_run0_eq : (box17459_0_gram0_right.bind (run row17459Orientation.signs 27 0x90b6b096b67276a2b287a286a8b484534310a296a9b4ba42b28192814031b69043108193914340318490918021804310b09480534053)) = box17459_0_gram2_run0 := by decide +kernel

private theorem box17459_0_gram2_run : box17459_0_gram0_right.bind (run row17459Orientation.signs 27 0x90b6b096b67276a2b287a286a8b484534310a296a9b4ba42b28192814031b69043108193914340318490918021804310b09480534053) = box17459_0_gram2_run0 :=
  box17459_0_gram2_run0_eq

def box17459_0_gram2 : Tree 12 := .close 27 0x90b6b096b67276a2b287a286a8b484534310a296a9b4ba42b28192814031b69043108193914340318490918021804310b09480534053
private theorem box17459_0_gram2_checked : box17459_0_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_0_gram2_run (by decide +kernel)

def box17459_0_gram0 : Tree 12 := .split 7 0x213040313280b6984253b0824391 0 5 (106471156089714) box17459_0_gram1 box17459_0_gram2
private theorem box17459_0_gram0_checked : box17459_0_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_0_start = true :=
  Tree.checkToFrom_split_eq box17459_0_gram0_run box17459_0_gram0_left_eq box17459_0_gram0_right_eq box17459_0_gram1_checked box17459_0_gram2_checked

def box17459_0 : CoherenceTree 12 := .box box17459_0_gram0

theorem box17459_0_checked : box17459_0.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box17459_0_gram0)
    box17459_0_start_eq box17459_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
