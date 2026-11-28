module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_12_gram93_run : box27658_12_gram55_right.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram55_right :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram55_right

private def box27658_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram55_right 0 0 1 7 (-104065979444149) false).map Grid.toRows)
private def box27658_12_gram93_left : Option (Grid 12) := box27658_12_gram93_leftRows.map Grid.ofRows
private theorem box27658_12_gram93_left_eq : splitChild? row27658Orientation.signs box27658_12_gram55_right 0 0 1 7 (-104065979444149) false = box27658_12_gram93_left := by decide +kernel

private def box27658_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram55_right 0 0 1 7 (-104065979444149) true).map Grid.toRows)
private def box27658_12_gram93_right : Option (Grid 12) := box27658_12_gram93_rightRows.map Grid.ofRows
private theorem box27658_12_gram93_right_eq : splitChild? row27658Orientation.signs box27658_12_gram55_right 0 0 1 7 (-104065979444149) true = box27658_12_gram93_right := by decide +kernel

private def box27658_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram93_left.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_12_gram94_run0 : Option (Grid 12) := box27658_12_gram94_run0Rows.map Grid.ofRows
private theorem box27658_12_gram94_run0_eq : (box27658_12_gram93_left.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_12_gram94_run0 := by decide +kernel

private theorem box27658_12_gram94_run : box27658_12_gram93_left.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_12_gram94_run0 :=
  box27658_12_gram94_run0_eq

private def box27658_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram94_run0 0 0 0 7 (102778600487551) false).map Grid.toRows)
private def box27658_12_gram94_left : Option (Grid 12) := box27658_12_gram94_leftRows.map Grid.ofRows
private theorem box27658_12_gram94_left_eq : splitChild? row27658Orientation.signs box27658_12_gram94_run0 0 0 0 7 (102778600487551) false = box27658_12_gram94_left := by decide +kernel

private def box27658_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram94_run0 0 0 0 7 (102778600487551) true).map Grid.toRows)
private def box27658_12_gram94_right : Option (Grid 12) := box27658_12_gram94_rightRows.map Grid.ofRows
private theorem box27658_12_gram94_right_eq : splitChild? row27658Orientation.signs box27658_12_gram94_run0 0 0 0 7 (102778600487551) true = box27658_12_gram94_right := by decide +kernel

private def box27658_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram94_left.bind (run row27658Orientation.signs 7 0x5073534140317632437132707310))).map Grid.toRows)
private def box27658_12_gram95_run0 : Option (Grid 12) := box27658_12_gram95_run0Rows.map Grid.ofRows
private theorem box27658_12_gram95_run0_eq : (box27658_12_gram94_left.bind (run row27658Orientation.signs 7 0x5073534140317632437132707310)) = box27658_12_gram95_run0 := by decide +kernel

private theorem box27658_12_gram95_run : box27658_12_gram94_left.bind (run row27658Orientation.signs 7 0x5073534140317632437132707310) = box27658_12_gram95_run0 :=
  box27658_12_gram95_run0_eq

private def box27658_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram95_run0 0 0 1 7 (-109600109298413) false).map Grid.toRows)
private def box27658_12_gram95_left : Option (Grid 12) := box27658_12_gram95_leftRows.map Grid.ofRows
private theorem box27658_12_gram95_left_eq : splitChild? row27658Orientation.signs box27658_12_gram95_run0 0 0 1 7 (-109600109298413) false = box27658_12_gram95_left := by decide +kernel

private def box27658_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram95_run0 0 0 1 7 (-109600109298413) true).map Grid.toRows)
private def box27658_12_gram95_right : Option (Grid 12) := box27658_12_gram95_rightRows.map Grid.ofRows
private theorem box27658_12_gram95_right_eq : splitChild? row27658Orientation.signs box27658_12_gram95_run0 0 0 1 7 (-109600109298413) true = box27658_12_gram95_right := by decide +kernel

private def box27658_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram95_left.bind (run row27658Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27658_12_gram96_run0 : Option (Grid 12) := box27658_12_gram96_run0Rows.map Grid.ofRows
private theorem box27658_12_gram96_run0_eq : (box27658_12_gram95_left.bind (run row27658Orientation.signs 1 0x7310)) = box27658_12_gram96_run0 := by decide +kernel

private theorem box27658_12_gram96_run : box27658_12_gram95_left.bind (run row27658Orientation.signs 1 0x7310) = box27658_12_gram96_run0 :=
  box27658_12_gram96_run0_eq

def box27658_12_gram96 : Tree 12 := .close 1 0x7310
private theorem box27658_12_gram96_checked : box27658_12_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram96_run (by decide +kernel)

private def box27658_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram95_right.bind (run row27658Orientation.signs 29 0x65a36593a352635265baa3b9a9b6b6a5b695a265b593954065bab6a5b695b5936573527390535341504140319540b38490535471437150719540))).map Grid.toRows)
private def box27658_12_gram97_run0 : Option (Grid 12) := box27658_12_gram97_run0Rows.map Grid.ofRows
private theorem box27658_12_gram97_run0_eq : (box27658_12_gram95_right.bind (run row27658Orientation.signs 29 0x65a36593a352635265baa3b9a9b6b6a5b695a265b593954065bab6a5b695b5936573527390535341504140319540b38490535471437150719540)) = box27658_12_gram97_run0 := by decide +kernel

private theorem box27658_12_gram97_run : box27658_12_gram95_right.bind (run row27658Orientation.signs 29 0x65a36593a352635265baa3b9a9b6b6a5b695a265b593954065bab6a5b695b5936573527390535341504140319540b38490535471437150719540) = box27658_12_gram97_run0 :=
  box27658_12_gram97_run0_eq

def box27658_12_gram97 : Tree 12 := .close 29 0x65a36593a352635265baa3b9a9b6b6a5b695a265b593954065bab6a5b695b5936573527390535341504140319540b38490535471437150719540
private theorem box27658_12_gram97_checked : box27658_12_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram95_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram97_run (by decide +kernel)

def box27658_12_gram95 : Tree 12 := .split 7 0x5073534140317632437132707310 1 7 (-109600109298413) box27658_12_gram96 box27658_12_gram97
private theorem box27658_12_gram95_checked : box27658_12_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram95_run box27658_12_gram95_left_eq box27658_12_gram95_right_eq box27658_12_gram96_checked box27658_12_gram97_checked

private def box27658_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram94_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_12_gram98_run0 : Option (Grid 12) := box27658_12_gram98_run0Rows.map Grid.ofRows
private theorem box27658_12_gram98_run0_eq : (box27658_12_gram94_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_12_gram98_run0 := by decide +kernel

private theorem box27658_12_gram98_run : box27658_12_gram94_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_12_gram98_run0 :=
  box27658_12_gram98_run0_eq

def box27658_12_gram98 : Tree 12 := .close 1 0x7210
private theorem box27658_12_gram98_checked : box27658_12_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram98_run (by decide +kernel)

def box27658_12_gram94 : Tree 12 := .split 3 0x435054715071 0 7 (102778600487551) box27658_12_gram95 box27658_12_gram98
private theorem box27658_12_gram94_checked : box27658_12_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram94_run box27658_12_gram94_left_eq box27658_12_gram94_right_eq box27658_12_gram95_checked box27658_12_gram98_checked

private def box27658_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram93_right.bind (run row27658Orientation.signs 4 0x8541435054715071))).map Grid.toRows)
private def box27658_12_gram99_run0 : Option (Grid 12) := box27658_12_gram99_run0Rows.map Grid.ofRows
private theorem box27658_12_gram99_run0_eq : (box27658_12_gram93_right.bind (run row27658Orientation.signs 4 0x8541435054715071)) = box27658_12_gram99_run0 := by decide +kernel

private theorem box27658_12_gram99_run : box27658_12_gram93_right.bind (run row27658Orientation.signs 4 0x8541435054715071) = box27658_12_gram99_run0 :=
  box27658_12_gram99_run0_eq

private def box27658_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram99_run0 0 0 0 7 (102827631686452) false).map Grid.toRows)
private def box27658_12_gram99_left : Option (Grid 12) := box27658_12_gram99_leftRows.map Grid.ofRows
private theorem box27658_12_gram99_left_eq : splitChild? row27658Orientation.signs box27658_12_gram99_run0 0 0 0 7 (102827631686452) false = box27658_12_gram99_left := by decide +kernel

private def box27658_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram99_run0 0 0 0 7 (102827631686452) true).map Grid.toRows)
private def box27658_12_gram99_right : Option (Grid 12) := box27658_12_gram99_rightRows.map Grid.ofRows
private theorem box27658_12_gram99_right_eq : splitChild? row27658Orientation.signs box27658_12_gram99_run0 0 0 0 7 (102827631686452) true = box27658_12_gram99_right := by decide +kernel

private def box27658_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram99_left.bind (run row27658Orientation.signs 8 0x95405341423140312130437132707310))).map Grid.toRows)
private def box27658_12_gram100_run0 : Option (Grid 12) := box27658_12_gram100_run0Rows.map Grid.ofRows
private theorem box27658_12_gram100_run0_eq : (box27658_12_gram99_left.bind (run row27658Orientation.signs 8 0x95405341423140312130437132707310)) = box27658_12_gram100_run0 := by decide +kernel

private theorem box27658_12_gram100_run : box27658_12_gram99_left.bind (run row27658Orientation.signs 8 0x95405341423140312130437132707310) = box27658_12_gram100_run0 :=
  box27658_12_gram100_run0_eq

private def box27658_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram100_run0 0 0 1 7 (-98531849589886) false).map Grid.toRows)
private def box27658_12_gram100_left : Option (Grid 12) := box27658_12_gram100_leftRows.map Grid.ofRows
private theorem box27658_12_gram100_left_eq : splitChild? row27658Orientation.signs box27658_12_gram100_run0 0 0 1 7 (-98531849589886) false = box27658_12_gram100_left := by decide +kernel

private def box27658_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram100_run0 0 0 1 7 (-98531849589886) true).map Grid.toRows)
private def box27658_12_gram100_right : Option (Grid 12) := box27658_12_gram100_rightRows.map Grid.ofRows
private theorem box27658_12_gram100_right_eq : splitChild? row27658Orientation.signs box27658_12_gram100_run0 0 0 1 7 (-98531849589886) true = box27658_12_gram100_right := by decide +kernel

private def box27658_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram100_left.bind (run row27658Orientation.signs 12 0xb593954090535341504140319540b3845471437150717310))).map Grid.toRows)
private def box27658_12_gram101_run0 : Option (Grid 12) := box27658_12_gram101_run0Rows.map Grid.ofRows
private theorem box27658_12_gram101_run0_eq : (box27658_12_gram100_left.bind (run row27658Orientation.signs 12 0xb593954090535341504140319540b3845471437150717310)) = box27658_12_gram101_run0 := by decide +kernel

private theorem box27658_12_gram101_run : box27658_12_gram100_left.bind (run row27658Orientation.signs 12 0xb593954090535341504140319540b3845471437150717310) = box27658_12_gram101_run0 :=
  box27658_12_gram101_run0_eq

private def box27658_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram101_run0 0 0 0 7 (97381955243452) false).map Grid.toRows)
private def box27658_12_gram101_left : Option (Grid 12) := box27658_12_gram101_leftRows.map Grid.ofRows
private theorem box27658_12_gram101_left_eq : splitChild? row27658Orientation.signs box27658_12_gram101_run0 0 0 0 7 (97381955243452) false = box27658_12_gram101_left := by decide +kernel

private def box27658_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram101_run0 0 0 0 7 (97381955243452) true).map Grid.toRows)
private def box27658_12_gram101_right : Option (Grid 12) := box27658_12_gram101_rightRows.map Grid.ofRows
private theorem box27658_12_gram101_right_eq : splitChild? row27658Orientation.signs box27658_12_gram101_run0 0 0 0 7 (97381955243452) true = box27658_12_gram101_right := by decide +kernel

private def box27658_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram101_left.bind (run row27658Orientation.signs 16 0x65bab695b5939540905365325341403195402130b38452735073437132707310))).map Grid.toRows)
private def box27658_12_gram102_run0 : Option (Grid 12) := box27658_12_gram102_run0Rows.map Grid.ofRows
private theorem box27658_12_gram102_run0_eq : (box27658_12_gram101_left.bind (run row27658Orientation.signs 16 0x65bab695b5939540905365325341403195402130b38452735073437132707310)) = box27658_12_gram102_run0 := by decide +kernel

private theorem box27658_12_gram102_run : box27658_12_gram101_left.bind (run row27658Orientation.signs 16 0x65bab695b5939540905365325341403195402130b38452735073437132707310) = box27658_12_gram102_run0 :=
  box27658_12_gram102_run0_eq

private def box27658_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram102_run0 0 0 1 7 (-101298914517018) false).map Grid.toRows)
private def box27658_12_gram102_left : Option (Grid 12) := box27658_12_gram102_leftRows.map Grid.ofRows
private theorem box27658_12_gram102_left_eq : splitChild? row27658Orientation.signs box27658_12_gram102_run0 0 0 1 7 (-101298914517018) false = box27658_12_gram102_left := by decide +kernel

private def box27658_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram102_run0 0 0 1 7 (-101298914517018) true).map Grid.toRows)
private def box27658_12_gram102_right : Option (Grid 12) := box27658_12_gram102_rightRows.map Grid.ofRows
private theorem box27658_12_gram102_right_eq : splitChild? row27658Orientation.signs box27658_12_gram102_run0 0 0 1 7 (-101298914517018) true = box27658_12_gram102_right := by decide +kernel

private def box27658_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram102_left.bind (run row27658Orientation.signs 25 0x96539562635265bab6956395b5936573527392535341954065bab6a5b695b384657390537632547143715071407132707310))).map Grid.toRows)
private def box27658_12_gram103_run0 : Option (Grid 12) := box27658_12_gram103_run0Rows.map Grid.ofRows
private theorem box27658_12_gram103_run0_eq : (box27658_12_gram102_left.bind (run row27658Orientation.signs 25 0x96539562635265bab6956395b5936573527392535341954065bab6a5b695b384657390537632547143715071407132707310)) = box27658_12_gram103_run0 := by decide +kernel

private theorem box27658_12_gram103_run : box27658_12_gram102_left.bind (run row27658Orientation.signs 25 0x96539562635265bab6956395b5936573527392535341954065bab6a5b695b384657390537632547143715071407132707310) = box27658_12_gram103_run0 :=
  box27658_12_gram103_run0_eq

def box27658_12_gram103 : Tree 12 := .close 25 0x96539562635265bab6956395b5936573527392535341954065bab6a5b695b384657390537632547143715071407132707310
private theorem box27658_12_gram103_checked : box27658_12_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram103_run (by decide +kernel)

private def box27658_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram102_right.bind (run row27658Orientation.signs 24 0x3295926595636352954065bab6a5b695b593905365325341954065bab695b38490536532547143715271507140712170))).map Grid.toRows)
private def box27658_12_gram104_run0 : Option (Grid 12) := box27658_12_gram104_run0Rows.map Grid.ofRows
private theorem box27658_12_gram104_run0_eq : (box27658_12_gram102_right.bind (run row27658Orientation.signs 24 0x3295926595636352954065bab6a5b695b593905365325341954065bab695b38490536532547143715271507140712170)) = box27658_12_gram104_run0 := by decide +kernel

private theorem box27658_12_gram104_run : box27658_12_gram102_right.bind (run row27658Orientation.signs 24 0x3295926595636352954065bab6a5b695b593905365325341954065bab695b38490536532547143715271507140712170) = box27658_12_gram104_run0 :=
  box27658_12_gram104_run0_eq

def box27658_12_gram104 : Tree 12 := .close 24 0x3295926595636352954065bab6a5b695b593905365325341954065bab695b38490536532547143715271507140712170
private theorem box27658_12_gram104_checked : box27658_12_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram104_run (by decide +kernel)

def box27658_12_gram102 : Tree 12 := .split 16 0x65bab695b5939540905365325341403195402130b38452735073437132707310 1 7 (-101298914517018) box27658_12_gram103 box27658_12_gram104
private theorem box27658_12_gram102_checked : box27658_12_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram101_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram102_run box27658_12_gram102_left_eq box27658_12_gram102_right_eq box27658_12_gram103_checked box27658_12_gram104_checked

private def box27658_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram101_right.bind (run row27658Orientation.signs 25 0x659395636352954065bab6a5b695b5936573527390535341954065bab695b384657350739053763243715071407132707310))).map Grid.toRows)
private def box27658_12_gram105_run0 : Option (Grid 12) := box27658_12_gram105_run0Rows.map Grid.ofRows
private theorem box27658_12_gram105_run0_eq : (box27658_12_gram101_right.bind (run row27658Orientation.signs 25 0x659395636352954065bab6a5b695b5936573527390535341954065bab695b384657350739053763243715071407132707310)) = box27658_12_gram105_run0 := by decide +kernel

private theorem box27658_12_gram105_run : box27658_12_gram101_right.bind (run row27658Orientation.signs 25 0x659395636352954065bab6a5b695b5936573527390535341954065bab695b384657350739053763243715071407132707310) = box27658_12_gram105_run0 :=
  box27658_12_gram105_run0_eq

def box27658_12_gram105 : Tree 12 := .close 25 0x659395636352954065bab6a5b695b5936573527390535341954065bab695b384657350739053763243715071407132707310
private theorem box27658_12_gram105_checked : box27658_12_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram105_run (by decide +kernel)

def box27658_12_gram101 : Tree 12 := .split 12 0xb593954090535341504140319540b3845471437150717310 0 7 (97381955243452) box27658_12_gram102 box27658_12_gram105
private theorem box27658_12_gram101_checked : box27658_12_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram100_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram101_run box27658_12_gram101_left_eq box27658_12_gram101_right_eq box27658_12_gram102_checked box27658_12_gram105_checked

private def box27658_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram100_right.bind (run row27658Orientation.signs 19 0x9053b184b193917591749740954090535341504140319540b384905384715471437150714071))).map Grid.toRows)
private def box27658_12_gram106_run0 : Option (Grid 12) := box27658_12_gram106_run0Rows.map Grid.ofRows
private theorem box27658_12_gram106_run0_eq : (box27658_12_gram100_right.bind (run row27658Orientation.signs 19 0x9053b184b193917591749740954090535341504140319540b384905384715471437150714071)) = box27658_12_gram106_run0 := by decide +kernel

private theorem box27658_12_gram106_run : box27658_12_gram100_right.bind (run row27658Orientation.signs 19 0x9053b184b193917591749740954090535341504140319540b384905384715471437150714071) = box27658_12_gram106_run0 :=
  box27658_12_gram106_run0_eq

private def box27658_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram106_run0 0 0 0 7 (97381955243452) false).map Grid.toRows)
private def box27658_12_gram106_left : Option (Grid 12) := box27658_12_gram106_leftRows.map Grid.ofRows
private theorem box27658_12_gram106_left_eq : splitChild? row27658Orientation.signs box27658_12_gram106_run0 0 0 0 7 (97381955243452) false = box27658_12_gram106_left := by decide +kernel

private def box27658_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram106_run0 0 0 0 7 (97381955243452) true).map Grid.toRows)
private def box27658_12_gram106_right : Option (Grid 12) := box27658_12_gram106_rightRows.map Grid.ofRows
private theorem box27658_12_gram106_right_eq : splitChild? row27658Orientation.signs box27658_12_gram106_run0 0 0 0 7 (97381955243452) true = box27658_12_gram106_right := by decide +kernel

private def box27658_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram106_left.bind (run row27658Orientation.signs 32 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152b281b621954065bab296b6a5b19390536152b281b62165bab2969174b593b193b281b621927097409540b2969174b19392539053b621927097409540b2969174b193917392539053b62197409540b296b28491749253905365326132b281827152714271507153412170974095402130b3845074b28382734371407132707310))).map Grid.toRows)
private def box27658_12_gram107_run0 : Option (Grid 12) := box27658_12_gram107_run0Rows.map Grid.ofRows
private theorem box27658_12_gram107_run0_eq : (box27658_12_gram106_left.bind (run row27658Orientation.signs 32 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152b281b621954065bab296b6a5b19390536152b281b62165bab2969174b593b193b281b621927097409540b2969174b19392539053b621927097409540b2969174b193917392539053b62197409540b296b28491749253905365326132b281827152714271507153412170974095402130b3845074b28382734371407132707310)) = box27658_12_gram107_run0 := by decide +kernel

private def box27658_12_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram107_run0.bind (run row27658Orientation.signs 32 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152b281b621954065bab296b6a5b19390536152b281b62165bab2969174b593b193b281b621927097409540b2969174b19392539053b621927097409540b2969174))).map Grid.toRows)
private def box27658_12_gram107_run32 : Option (Grid 12) := box27658_12_gram107_run32Rows.map Grid.ofRows
private theorem box27658_12_gram107_run32_eq : (box27658_12_gram107_run0.bind (run row27658Orientation.signs 32 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152b281b621954065bab296b6a5b19390536152b281b62165bab2969174b593b193b281b621927097409540b2969174b19392539053b621927097409540b2969174)) = box27658_12_gram107_run32 := by decide +kernel

private def box27658_12_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram107_run32.bind (run row27658Orientation.signs 16 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152))).map Grid.toRows)
private def box27658_12_gram107_run64 : Option (Grid 12) := box27658_12_gram107_run64Rows.map Grid.ofRows
private theorem box27658_12_gram107_run64_eq : (box27658_12_gram107_run32.bind (run row27658Orientation.signs 16 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152)) = box27658_12_gram107_run64 := by decide +kernel

private theorem box27658_12_gram107_run : box27658_12_gram106_left.bind (run row27658Orientation.signs 80 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152b281b621954065bab296b6a5b19390536152b281b62165bab2969174b593b193b281b621927097409540b2969174b19392539053b621927097409540b2969174b193917392539053b62197409540b296b28491749253905365326132b281827152714271507153412170974095402130b3845074b28382734371407132707310) = box27658_12_gram107_run64 :=
  run_from_eq row27658Orientation.signs 32 48 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152b281b621954065bab296b6a5b19390536152b281b62165bab2969174b593b193b281b621927097409540b2969174b19392539053b621927097409540b2969174b193917392539053b62197409540b296b28491749253905365326132b281827152714271507153412170974095402130b3845074b28382734371407132707310 box27658_12_gram107_run0_eq (run_from_eq row27658Orientation.signs 32 16 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152b281b621954065bab296b6a5b19390536152b281b62165bab2969174b593b193b281b621927097409540b2969174b19392539053b621927097409540b2969174 box27658_12_gram107_run32_eq (box27658_12_gram107_run64_eq))

def box27658_12_gram107 : Tree 12 := .close 80 0x329592659563635265bab5a6b6a56395b593b621b32165bab296b6a5b5936152b281b621954065bab296b6a5b19390536152b281b62165bab2969174b593b193b281b621927097409540b2969174b19392539053b621927097409540b2969174b193917392539053b62197409540b296b28491749253905365326132b281827152714271507153412170974095402130b3845074b28382734371407132707310
private theorem box27658_12_gram107_checked : box27658_12_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram106_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram107_run (by decide +kernel)

private def box27658_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram106_right.bind (run row27658Orientation.signs 14 0x95409053b59350735341403195402130b38490534371507132707310))).map Grid.toRows)
private def box27658_12_gram108_run0 : Option (Grid 12) := box27658_12_gram108_run0Rows.map Grid.ofRows
private theorem box27658_12_gram108_run0_eq : (box27658_12_gram106_right.bind (run row27658Orientation.signs 14 0x95409053b59350735341403195402130b38490534371507132707310)) = box27658_12_gram108_run0 := by decide +kernel

private theorem box27658_12_gram108_run : box27658_12_gram106_right.bind (run row27658Orientation.signs 14 0x95409053b59350735341403195402130b38490534371507132707310) = box27658_12_gram108_run0 :=
  box27658_12_gram108_run0_eq

private def box27658_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram108_run0 0 0 1 7 (-95764784662754) false).map Grid.toRows)
private def box27658_12_gram108_left : Option (Grid 12) := box27658_12_gram108_leftRows.map Grid.ofRows
private theorem box27658_12_gram108_left_eq : splitChild? row27658Orientation.signs box27658_12_gram108_run0 0 0 1 7 (-95764784662754) false = box27658_12_gram108_left := by decide +kernel

private def box27658_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram108_run0 0 0 1 7 (-95764784662754) true).map Grid.toRows)
private def box27658_12_gram108_right : Option (Grid 12) := box27658_12_gram108_rightRows.map Grid.ofRows
private theorem box27658_12_gram108_right_eq : splitChild? row27658Orientation.signs box27658_12_gram108_run0 0 0 1 7 (-95764784662754) true = box27658_12_gram108_right := by decide +kernel

private def box27658_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram108_left.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a5b69586756175b59385936593b19391737653956263526132b790927098409740954065ba86b9b6a5b695b593b083657352739853905386715071534150414031862182709840954065bab695b38486736573617350739053763285715471437180715071407132707310))).map Grid.toRows)
private def box27658_12_gram109_run0 : Option (Grid 12) := box27658_12_gram109_run0Rows.map Grid.ofRows
private theorem box27658_12_gram109_run0_eq : (box27658_12_gram108_left.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a5b69586756175b59385936593b19391737653956263526132b790927098409740954065ba86b9b6a5b695b593b083657352739853905386715071534150414031862182709840954065bab695b38486736573617350739053763285715471437180715071407132707310)) = box27658_12_gram109_run0 := by decide +kernel

private def box27658_12_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram109_run0.bind (run row27658Orientation.signs 25 0xb186b17686b5b6a5b69586756175b59385936593b19391737653956263526132b790927098409740954065ba86b9b6a5b695))).map Grid.toRows)
private def box27658_12_gram109_run32 : Option (Grid 12) := box27658_12_gram109_run32Rows.map Grid.ofRows
private theorem box27658_12_gram109_run32_eq : (box27658_12_gram109_run0.bind (run row27658Orientation.signs 25 0xb186b17686b5b6a5b69586756175b59385936593b19391737653956263526132b790927098409740954065ba86b9b6a5b695)) = box27658_12_gram109_run32 := by decide +kernel

private theorem box27658_12_gram109_run : box27658_12_gram108_left.bind (run row27658Orientation.signs 57 0xb186b17686b5b6a5b69586756175b59385936593b19391737653956263526132b790927098409740954065ba86b9b6a5b695b593b083657352739853905386715071534150414031862182709840954065bab695b38486736573617350739053763285715471437180715071407132707310) = box27658_12_gram109_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0xb186b17686b5b6a5b69586756175b59385936593b19391737653956263526132b790927098409740954065ba86b9b6a5b695b593b083657352739853905386715071534150414031862182709840954065bab695b38486736573617350739053763285715471437180715071407132707310 box27658_12_gram109_run0_eq (box27658_12_gram109_run32_eq)

def box27658_12_gram109 : Tree 12 := .close 57 0xb186b17686b5b6a5b69586756175b59385936593b19391737653956263526132b790927098409740954065ba86b9b6a5b695b593b083657352739853905386715071534150414031862182709840954065bab695b38486736573617350739053763285715471437180715071407132707310
private theorem box27658_12_gram109_checked : box27658_12_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram108_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram109_run (by decide +kernel)

private def box27658_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram108_right.bind (run row27658Orientation.signs 21 0x659395636352954065bab6a5b695b5939053653253419540b38454714371527150714071327021707310))).map Grid.toRows)
private def box27658_12_gram110_run0 : Option (Grid 12) := box27658_12_gram110_run0Rows.map Grid.ofRows
private theorem box27658_12_gram110_run0_eq : (box27658_12_gram108_right.bind (run row27658Orientation.signs 21 0x659395636352954065bab6a5b695b5939053653253419540b38454714371527150714071327021707310)) = box27658_12_gram110_run0 := by decide +kernel

private theorem box27658_12_gram110_run : box27658_12_gram108_right.bind (run row27658Orientation.signs 21 0x659395636352954065bab6a5b695b5939053653253419540b38454714371527150714071327021707310) = box27658_12_gram110_run0 :=
  box27658_12_gram110_run0_eq

def box27658_12_gram110 : Tree 12 := .close 21 0x659395636352954065bab6a5b695b5939053653253419540b38454714371527150714071327021707310
private theorem box27658_12_gram110_checked : box27658_12_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram108_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram110_run (by decide +kernel)

def box27658_12_gram108 : Tree 12 := .split 14 0x95409053b59350735341403195402130b38490534371507132707310 1 7 (-95764784662754) box27658_12_gram109 box27658_12_gram110
private theorem box27658_12_gram108_checked : box27658_12_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram108_run box27658_12_gram108_left_eq box27658_12_gram108_right_eq box27658_12_gram109_checked box27658_12_gram110_checked

def box27658_12_gram106 : Tree 12 := .split 19 0x9053b184b193917591749740954090535341504140319540b384905384715471437150714071 0 7 (97381955243452) box27658_12_gram107 box27658_12_gram108
private theorem box27658_12_gram106_checked : box27658_12_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram100_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram106_run box27658_12_gram106_left_eq box27658_12_gram106_right_eq box27658_12_gram107_checked box27658_12_gram108_checked

def box27658_12_gram100 : Tree 12 := .split 8 0x95405341423140312130437132707310 1 7 (-98531849589886) box27658_12_gram101 box27658_12_gram106
private theorem box27658_12_gram100_checked : box27658_12_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram99_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram100_run box27658_12_gram100_left_eq box27658_12_gram100_right_eq box27658_12_gram101_checked box27658_12_gram106_checked

private def box27658_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram99_right.bind (run row27658Orientation.signs 15 0x954090535031954053415041403182707632437180715071327021707310))).map Grid.toRows)
private def box27658_12_gram111_run0 : Option (Grid 12) := box27658_12_gram111_run0Rows.map Grid.ofRows
private theorem box27658_12_gram111_run0_eq : (box27658_12_gram99_right.bind (run row27658Orientation.signs 15 0x954090535031954053415041403182707632437180715071327021707310)) = box27658_12_gram111_run0 := by decide +kernel

private theorem box27658_12_gram111_run : box27658_12_gram99_right.bind (run row27658Orientation.signs 15 0x954090535031954053415041403182707632437180715071327021707310) = box27658_12_gram111_run0 :=
  box27658_12_gram111_run0_eq

private def box27658_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram111_run0 0 0 1 7 (-98531849589886) false).map Grid.toRows)
private def box27658_12_gram111_left : Option (Grid 12) := box27658_12_gram111_leftRows.map Grid.ofRows
private theorem box27658_12_gram111_left_eq : splitChild? row27658Orientation.signs box27658_12_gram111_run0 0 0 1 7 (-98531849589886) false = box27658_12_gram111_left := by decide +kernel

private def box27658_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram111_run0 0 0 1 7 (-98531849589886) true).map Grid.toRows)
private def box27658_12_gram111_right : Option (Grid 12) := box27658_12_gram111_rightRows.map Grid.ofRows
private theorem box27658_12_gram111_right_eq : splitChild? row27658Orientation.signs box27658_12_gram111_run0 0 0 1 7 (-98531849589886) true = box27658_12_gram111_right := by decide +kernel

private def box27658_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram111_left.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_12_gram112_run0 : Option (Grid 12) := box27658_12_gram112_run0Rows.map Grid.ofRows
private theorem box27658_12_gram112_run0_eq : (box27658_12_gram111_left.bind (run row27658Orientation.signs 1 0x3071)) = box27658_12_gram112_run0 := by decide +kernel

private theorem box27658_12_gram112_run : box27658_12_gram111_left.bind (run row27658Orientation.signs 1 0x3071) = box27658_12_gram112_run0 :=
  box27658_12_gram112_run0_eq

def box27658_12_gram112 : Tree 12 := .close 1 0x3071
private theorem box27658_12_gram112_checked : box27658_12_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram111_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram112_run (by decide +kernel)

private def box27658_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram111_right.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a296b7a5a975a175b193a763a753a35263527632b79092709740954065baa3b9a9b6b6a5b2a5b6956395a2659174b5939053954065bab695b59390535031954065bab6a5b695b593b08365735273905353415041403197409540b3849053547143715071))).map Grid.toRows)
private def box27658_12_gram113_run0 : Option (Grid 12) := box27658_12_gram113_run0Rows.map Grid.ofRows
private theorem box27658_12_gram113_run0_eq : (box27658_12_gram111_right.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a296b7a5a975a175b193a763a753a35263527632b79092709740954065baa3b9a9b6b6a5b2a5b6956395a2659174b5939053954065bab695b59390535031954065bab6a5b695b593b08365735273905353415041403197409540b3849053547143715071)) = box27658_12_gram113_run0 := by decide +kernel

private def box27658_12_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram113_run0.bind (run row27658Orientation.signs 22 0x21bab1a7b287b187a296b7a5a975a175b193a763a753a35263527632b79092709740954065baa3b9a9b6b6a5))).map Grid.toRows)
private def box27658_12_gram113_run32 : Option (Grid 12) := box27658_12_gram113_run32Rows.map Grid.ofRows
private theorem box27658_12_gram113_run32_eq : (box27658_12_gram113_run0.bind (run row27658Orientation.signs 22 0x21bab1a7b287b187a296b7a5a975a175b193a763a753a35263527632b79092709740954065baa3b9a9b6b6a5)) = box27658_12_gram113_run32 := by decide +kernel

private theorem box27658_12_gram113_run : box27658_12_gram111_right.bind (run row27658Orientation.signs 54 0x21bab1a7b287b187a296b7a5a975a175b193a763a753a35263527632b79092709740954065baa3b9a9b6b6a5b2a5b6956395a2659174b5939053954065bab695b59390535031954065bab6a5b695b593b08365735273905353415041403197409540b3849053547143715071) = box27658_12_gram113_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0x21bab1a7b287b187a296b7a5a975a175b193a763a753a35263527632b79092709740954065baa3b9a9b6b6a5b2a5b6956395a2659174b5939053954065bab695b59390535031954065bab6a5b695b593b08365735273905353415041403197409540b3849053547143715071 box27658_12_gram113_run0_eq (box27658_12_gram113_run32_eq)

def box27658_12_gram113 : Tree 12 := .close 54 0x21bab1a7b287b187a296b7a5a975a175b193a763a753a35263527632b79092709740954065baa3b9a9b6b6a5b2a5b6956395a2659174b5939053954065bab695b59390535031954065bab6a5b695b593b08365735273905353415041403197409540b3849053547143715071
private theorem box27658_12_gram113_checked : box27658_12_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram111_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram113_run (by decide +kernel)

def box27658_12_gram111 : Tree 12 := .split 15 0x954090535031954053415041403182707632437180715071327021707310 1 7 (-98531849589886) box27658_12_gram112 box27658_12_gram113
private theorem box27658_12_gram111_checked : box27658_12_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram99_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram111_run box27658_12_gram111_left_eq box27658_12_gram111_right_eq box27658_12_gram112_checked box27658_12_gram113_checked

def box27658_12_gram99 : Tree 12 := .split 4 0x8541435054715071 0 7 (102827631686452) box27658_12_gram100 box27658_12_gram111
private theorem box27658_12_gram99_checked : box27658_12_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram93_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram99_run box27658_12_gram99_left_eq box27658_12_gram99_right_eq box27658_12_gram100_checked box27658_12_gram111_checked

def box27658_12_gram93 : Tree 12 := .split 0 0x0 1 7 (-104065979444149) box27658_12_gram94 box27658_12_gram99
theorem box27658_12_gram93_checked : box27658_12_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram93_run box27658_12_gram93_left_eq box27658_12_gram93_right_eq box27658_12_gram94_checked box27658_12_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
