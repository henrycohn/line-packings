module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27793_9_start : Option (Grid 12) := box27793_9_startRows.map Grid.ofRows
private theorem box27793_9_start_eq : (some (angleStart row27793Pattern row27793Cuts (207112806300908, 207482242207841))) = box27793_9_start := by decide +kernel

private def box27793_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_9_start.bind (run row27793Orientation.signs 10 0xa784a653b78163a9b69571b495a3a65384b1b781))).map Grid.toRows)
private def box27793_9_gram0_run0 : Option (Grid 12) := box27793_9_gram0_run0Rows.map Grid.ofRows
private theorem box27793_9_gram0_run0_eq : (box27793_9_start.bind (run row27793Orientation.signs 10 0xa784a653b78163a9b69571b495a3a65384b1b781)) = box27793_9_gram0_run0 := by decide +kernel

private theorem box27793_9_gram0_run : box27793_9_start.bind (run row27793Orientation.signs 10 0xa784a653b78163a9b69571b495a3a65384b1b781) = box27793_9_gram0_run0 :=
  box27793_9_gram0_run0_eq

private def box27793_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_9_gram0_run0 0 0 1 9 (122813761428532) false).map Grid.toRows)
private def box27793_9_gram0_left : Option (Grid 12) := box27793_9_gram0_leftRows.map Grid.ofRows
private theorem box27793_9_gram0_left_eq : splitChild? row27793Orientation.signs box27793_9_gram0_run0 0 0 1 9 (122813761428532) false = box27793_9_gram0_left := by decide +kernel

private def box27793_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_9_gram0_run0 0 0 1 9 (122813761428532) true).map Grid.toRows)
private def box27793_9_gram0_right : Option (Grid 12) := box27793_9_gram0_rightRows.map Grid.ofRows
private theorem box27793_9_gram0_right_eq : splitChild? row27793Orientation.signs box27793_9_gram0_run0 0 0 1 9 (122813761428532) true = box27793_9_gram0_right := by decide +kernel

private def box27793_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_9_gram0_left.bind (run row27793Orientation.signs 17 0xb741b1a5ba6571a4a174ba41a1b471a4a194a97497a1ba7191a471a4a194a1939731))).map Grid.toRows)
private def box27793_9_gram1_run0 : Option (Grid 12) := box27793_9_gram1_run0Rows.map Grid.ofRows
private theorem box27793_9_gram1_run0_eq : (box27793_9_gram0_left.bind (run row27793Orientation.signs 17 0xb741b1a5ba6571a4a174ba41a1b471a4a194a97497a1ba7191a471a4a194a1939731)) = box27793_9_gram1_run0 := by decide +kernel

private theorem box27793_9_gram1_run : box27793_9_gram0_left.bind (run row27793Orientation.signs 17 0xb741b1a5ba6571a4a174ba41a1b471a4a194a97497a1ba7191a471a4a194a1939731) = box27793_9_gram1_run0 :=
  box27793_9_gram1_run0_eq

def box27793_9_gram1 : Tree 12 := .close 17 0xb741b1a5ba6571a4a174ba41a1b471a4a194a97497a1ba7191a471a4a194a1939731
private theorem box27793_9_gram1_checked : box27793_9_gram1.checkToFrom row27793Orientation.signs (fun _ => false) box27793_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box27793_9_gram1_run (by decide +kernel)

private def box27793_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_9_gram0_right.bind (run row27793Orientation.signs 23 0x86b976a895b698a6b695a19586b995b698a686b998a686b998a686b998a686b998a686b186b986a99784619398b1))).map Grid.toRows)
private def box27793_9_gram2_run0 : Option (Grid 12) := box27793_9_gram2_run0Rows.map Grid.ofRows
private theorem box27793_9_gram2_run0_eq : (box27793_9_gram0_right.bind (run row27793Orientation.signs 23 0x86b976a895b698a6b695a19586b995b698a686b998a686b998a686b998a686b998a686b186b986a99784619398b1)) = box27793_9_gram2_run0 := by decide +kernel

private theorem box27793_9_gram2_run : box27793_9_gram0_right.bind (run row27793Orientation.signs 23 0x86b976a895b698a6b695a19586b995b698a686b998a686b998a686b998a686b998a686b186b986a99784619398b1) = box27793_9_gram2_run0 :=
  box27793_9_gram2_run0_eq

private def box27793_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_9_gram2_run0 0 0 1 9 (153751224758203) false).map Grid.toRows)
private def box27793_9_gram2_left : Option (Grid 12) := box27793_9_gram2_leftRows.map Grid.ofRows
private theorem box27793_9_gram2_left_eq : splitChild? row27793Orientation.signs box27793_9_gram2_run0 0 0 1 9 (153751224758203) false = box27793_9_gram2_left := by decide +kernel

private def box27793_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_9_gram2_run0 0 0 1 9 (153751224758203) true).map Grid.toRows)
private def box27793_9_gram2_right : Option (Grid 12) := box27793_9_gram2_rightRows.map Grid.ofRows
private theorem box27793_9_gram2_right_eq : splitChild? row27793Orientation.signs box27793_9_gram2_run0 0 0 1 9 (153751224758203) true = box27793_9_gram2_right := by decide +kernel

private def box27793_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_9_gram2_left.bind (run row27793Orientation.signs 32 0xa63063b9b3a9a3b8b398a097a087a6b5ba656072706297b170b1a091ba71ba419741b34176a8b06571a4a193a093608360724391b09180917091509197419031))).map Grid.toRows)
private def box27793_9_gram3_run0 : Option (Grid 12) := box27793_9_gram3_run0Rows.map Grid.ofRows
private theorem box27793_9_gram3_run0_eq : (box27793_9_gram2_left.bind (run row27793Orientation.signs 32 0xa63063b9b3a9a3b8b398a097a087a6b5ba656072706297b170b1a091ba71ba419741b34176a8b06571a4a193a093608360724391b09180917091509197419031)) = box27793_9_gram3_run0 := by decide +kernel

private theorem box27793_9_gram3_run : box27793_9_gram2_left.bind (run row27793Orientation.signs 32 0xa63063b9b3a9a3b8b398a097a087a6b5ba656072706297b170b1a091ba71ba419741b34176a8b06571a4a193a093608360724391b09180917091509197419031) = box27793_9_gram3_run0 :=
  box27793_9_gram3_run0_eq

def box27793_9_gram3 : Tree 12 := .close 32 0xa63063b9b3a9a3b8b398a097a087a6b5ba656072706297b170b1a091ba71ba419741b34176a8b06571a4a193a093608360724391b09180917091509197419031
private theorem box27793_9_gram3_checked : box27793_9_gram3.checkToFrom row27793Orientation.signs (fun _ => false) box27793_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27793_9_gram3_run (by decide +kernel)

private def box27793_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_9_gram2_right.bind (run row27793Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27793_9_gram4_run0 : Option (Grid 12) := box27793_9_gram4_run0Rows.map Grid.ofRows
private theorem box27793_9_gram4_run0_eq : (box27793_9_gram2_right.bind (run row27793Orientation.signs 1 0xb691)) = box27793_9_gram4_run0 := by decide +kernel

private theorem box27793_9_gram4_run : box27793_9_gram2_right.bind (run row27793Orientation.signs 1 0xb691) = box27793_9_gram4_run0 :=
  box27793_9_gram4_run0_eq

def box27793_9_gram4 : Tree 12 := .close 1 0xb691
private theorem box27793_9_gram4_checked : box27793_9_gram4.checkToFrom row27793Orientation.signs (fun _ => false) box27793_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27793_9_gram4_run (by decide +kernel)

def box27793_9_gram2 : Tree 12 := .split 23 0x86b976a895b698a6b695a19586b995b698a686b998a686b998a686b998a686b998a686b186b986a99784619398b1 1 9 (153751224758203) box27793_9_gram3 box27793_9_gram4
private theorem box27793_9_gram2_checked : box27793_9_gram2.checkToFrom row27793Orientation.signs (fun _ => false) box27793_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27793_9_gram2_run box27793_9_gram2_left_eq box27793_9_gram2_right_eq box27793_9_gram3_checked box27793_9_gram4_checked

def box27793_9_gram0 : Tree 12 := .split 10 0xa784a653b78163a9b69571b495a3a65384b1b781 1 9 (122813761428532) box27793_9_gram1 box27793_9_gram2
private theorem box27793_9_gram0_checked : box27793_9_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_9_start = true :=
  Tree.checkToFrom_split_eq box27793_9_gram0_run box27793_9_gram0_left_eq box27793_9_gram0_right_eq box27793_9_gram1_checked box27793_9_gram2_checked

def box27793_9 : CoherenceTree 12 := .box box27793_9_gram0

theorem box27793_9_checked : box27793_9.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27793_9_gram0)
    box27793_9_start_eq box27793_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
