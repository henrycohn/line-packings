module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram98_run : box17503_7_gram97_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram97_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram97_left

private def box17503_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram97_left 0 0 1 10 (70943010843551) false).map Grid.toRows)
private def box17503_7_gram98_left : Option (Grid 11) := box17503_7_gram98_leftRows.map Grid.ofRows
private theorem box17503_7_gram98_left_eq : splitChild? row17503Orientation.signs box17503_7_gram97_left 0 0 1 10 (70943010843551) false = box17503_7_gram98_left := by decide +kernel

private def box17503_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram97_left 0 0 1 10 (70943010843551) true).map Grid.toRows)
private def box17503_7_gram98_right : Option (Grid 11) := box17503_7_gram98_rightRows.map Grid.ofRows
private theorem box17503_7_gram98_right_eq : splitChild? row17503Orientation.signs box17503_7_gram97_left 0 0 1 10 (70943010843551) true = box17503_7_gram98_right := by decide +kernel

private theorem box17503_7_gram99_run : box17503_7_gram98_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram98_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram98_left

private def box17503_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram98_left 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram99_left : Option (Grid 11) := box17503_7_gram99_leftRows.map Grid.ofRows
private theorem box17503_7_gram99_left_eq : splitChild? row17503Orientation.signs box17503_7_gram98_left 0 0 8 10 (-172313925735363) false = box17503_7_gram99_left := by decide +kernel

private def box17503_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram98_left 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram99_right : Option (Grid 11) := box17503_7_gram99_rightRows.map Grid.ofRows
private theorem box17503_7_gram99_right_eq : splitChild? row17503Orientation.signs box17503_7_gram98_left 0 0 8 10 (-172313925735363) true = box17503_7_gram99_right := by decide +kernel

private def box17503_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram99_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_7_gram100_run0 : Option (Grid 11) := box17503_7_gram100_run0Rows.map Grid.ofRows
private theorem box17503_7_gram100_run0_eq : (box17503_7_gram99_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_7_gram100_run0 := by decide +kernel

private theorem box17503_7_gram100_run : box17503_7_gram99_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_7_gram100_run0 :=
  box17503_7_gram100_run0_eq

private def box17503_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram100_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram100_left : Option (Grid 11) := box17503_7_gram100_leftRows.map Grid.ofRows
private theorem box17503_7_gram100_left_eq : splitChild? row17503Orientation.signs box17503_7_gram100_run0 0 0 1 8 (123978338667382) false = box17503_7_gram100_left := by decide +kernel

private def box17503_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram100_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram100_right : Option (Grid 11) := box17503_7_gram100_rightRows.map Grid.ofRows
private theorem box17503_7_gram100_right_eq : splitChild? row17503Orientation.signs box17503_7_gram100_run0 0 0 1 8 (123978338667382) true = box17503_7_gram100_right := by decide +kernel

private def box17503_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram100_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9803210a04190412180908484a1a08140818031))).map Grid.toRows)
private def box17503_7_gram101_run0 : Option (Grid 11) := box17503_7_gram101_run0Rows.map Grid.ofRows
private theorem box17503_7_gram101_run0_eq : (box17503_7_gram100_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9803210a04190412180908484a1a08140818031)) = box17503_7_gram101_run0 := by decide +kernel

private def box17503_7_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram101_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9803210))).map Grid.toRows)
private def box17503_7_gram101_run8 : Option (Grid 11) := box17503_7_gram101_run8Rows.map Grid.ofRows
private theorem box17503_7_gram101_run8_eq : (box17503_7_gram101_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9803210)) = box17503_7_gram101_run8 := by decide +kernel

private theorem box17503_7_gram101_run : box17503_7_gram100_left.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a18231a9803210a04190412180908484a1a08140818031) = box17503_7_gram101_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a18231a9803210a04190412180908484a1a08140818031 box17503_7_gram101_run0_eq (box17503_7_gram101_run8_eq)

def box17503_7_gram101 : Tree 11 := .close 16 0x21a77296a28597a192a18231a9803210a04190412180908484a1a08140818031
private theorem box17503_7_gram101_checked : box17503_7_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram100_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram101_run (by decide +kernel)

private def box17503_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram100_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a041403143819184908384a1a9819381a0818031))).map Grid.toRows)
private def box17503_7_gram102_run0 : Option (Grid 11) := box17503_7_gram102_run0Rows.map Grid.ofRows
private theorem box17503_7_gram102_run0_eq : (box17503_7_gram100_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a041403143819184908384a1a9819381a0818031)) = box17503_7_gram102_run0 := by decide +kernel

private def box17503_7_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram102_run0.bind (run row17503Orientation.signs 5 0x90a1a98090a1a0414031))).map Grid.toRows)
private def box17503_7_gram102_run8 : Option (Grid 11) := box17503_7_gram102_run8Rows.map Grid.ofRows
private theorem box17503_7_gram102_run8_eq : (box17503_7_gram102_run0.bind (run row17503Orientation.signs 5 0x90a1a98090a1a0414031)) = box17503_7_gram102_run8 := by decide +kernel

private theorem box17503_7_gram102_run : box17503_7_gram100_right.bind (run row17503Orientation.signs 13 0x90a1a98090a1a041403143819184908384a1a9819381a0818031) = box17503_7_gram102_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a1a98090a1a041403143819184908384a1a9819381a0818031 box17503_7_gram102_run0_eq (box17503_7_gram102_run8_eq)

private def box17503_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram102_run8 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram102_left : Option (Grid 11) := box17503_7_gram102_leftRows.map Grid.ofRows
private theorem box17503_7_gram102_left_eq : splitChild? row17503Orientation.signs box17503_7_gram102_run8 0 0 1 10 (58271646482075) false = box17503_7_gram102_left := by decide +kernel

private def box17503_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram102_run8 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram102_right : Option (Grid 11) := box17503_7_gram102_rightRows.map Grid.ofRows
private theorem box17503_7_gram102_right_eq : splitChild? row17503Orientation.signs box17503_7_gram102_run8 0 0 1 10 (58271646482075) true = box17503_7_gram102_right := by decide +kernel

private def box17503_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram102_left.bind (run row17503Orientation.signs 8 0xa852a27182312180321021a97296927682a592a172a1a2712130321021a97296927697a192a1a98090a1a980918484a172a190a1a041))).map Grid.toRows)
private def box17503_7_gram103_run0 : Option (Grid 11) := box17503_7_gram103_run0Rows.map Grid.ofRows
private theorem box17503_7_gram103_run0_eq : (box17503_7_gram102_left.bind (run row17503Orientation.signs 8 0xa852a27182312180321021a97296927682a592a172a1a2712130321021a97296927697a192a1a98090a1a980918484a172a190a1a041)) = box17503_7_gram103_run0 := by decide +kernel

private def box17503_7_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram103_run0.bind (run row17503Orientation.signs 8 0xa852a27182312180321021a97296927682a592a172a1a2712130321021a97296927697a192a1))).map Grid.toRows)
private def box17503_7_gram103_run8 : Option (Grid 11) := box17503_7_gram103_run8Rows.map Grid.ofRows
private theorem box17503_7_gram103_run8_eq : (box17503_7_gram103_run0.bind (run row17503Orientation.signs 8 0xa852a27182312180321021a97296927682a592a172a1a2712130321021a97296927697a192a1)) = box17503_7_gram103_run8 := by decide +kernel

private def box17503_7_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram103_run8.bind (run row17503Orientation.signs 8 0xa852a27182312180321021a97296927682a592a172a1))).map Grid.toRows)
private def box17503_7_gram103_run16 : Option (Grid 11) := box17503_7_gram103_run16Rows.map Grid.ofRows
private theorem box17503_7_gram103_run16_eq : (box17503_7_gram103_run8.bind (run row17503Orientation.signs 8 0xa852a27182312180321021a97296927682a592a172a1)) = box17503_7_gram103_run16 := by decide +kernel

private def box17503_7_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram103_run16.bind (run row17503Orientation.signs 3 0xa852a2718231))).map Grid.toRows)
private def box17503_7_gram103_run24 : Option (Grid 11) := box17503_7_gram103_run24Rows.map Grid.ofRows
private theorem box17503_7_gram103_run24_eq : (box17503_7_gram103_run16.bind (run row17503Orientation.signs 3 0xa852a2718231)) = box17503_7_gram103_run24 := by decide +kernel

private theorem box17503_7_gram103_run : box17503_7_gram102_left.bind (run row17503Orientation.signs 27 0xa852a27182312180321021a97296927682a592a172a1a2712130321021a97296927697a192a1a98090a1a980918484a172a190a1a041) = box17503_7_gram103_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa852a27182312180321021a97296927682a592a172a1a2712130321021a97296927697a192a1a98090a1a980918484a172a190a1a041 box17503_7_gram103_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa852a27182312180321021a97296927682a592a172a1a2712130321021a97296927697a192a1 box17503_7_gram103_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a27182312180321021a97296927682a592a172a1 box17503_7_gram103_run16_eq (box17503_7_gram103_run24_eq)))

def box17503_7_gram103 : Tree 11 := .close 27 0xa852a27182312180321021a97296927682a592a172a1a2712130321021a97296927697a192a1a98090a1a980918484a172a190a1a041
private theorem box17503_7_gram103_checked : box17503_7_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram102_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram103_run (by decide +kernel)

private def box17503_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram102_right.bind (run row17503Orientation.signs 8 0x21a0a041403143819081918497a184a190a1a081a980))).map Grid.toRows)
private def box17503_7_gram104_run0 : Option (Grid 11) := box17503_7_gram104_run0Rows.map Grid.ofRows
private theorem box17503_7_gram104_run0_eq : (box17503_7_gram102_right.bind (run row17503Orientation.signs 8 0x21a0a041403143819081918497a184a190a1a081a980)) = box17503_7_gram104_run0 := by decide +kernel

private def box17503_7_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram104_run0.bind (run row17503Orientation.signs 3 0x21a0a0414031))).map Grid.toRows)
private def box17503_7_gram104_run8 : Option (Grid 11) := box17503_7_gram104_run8Rows.map Grid.ofRows
private theorem box17503_7_gram104_run8_eq : (box17503_7_gram104_run0.bind (run row17503Orientation.signs 3 0x21a0a0414031)) = box17503_7_gram104_run8 := by decide +kernel

private theorem box17503_7_gram104_run : box17503_7_gram102_right.bind (run row17503Orientation.signs 11 0x21a0a041403143819081918497a184a190a1a081a980) = box17503_7_gram104_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a0a041403143819081918497a184a190a1a081a980 box17503_7_gram104_run0_eq (box17503_7_gram104_run8_eq)

private def box17503_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram104_run8 0 0 8 10 (-184985290096839) false).map Grid.toRows)
private def box17503_7_gram104_left : Option (Grid 11) := box17503_7_gram104_leftRows.map Grid.ofRows
private theorem box17503_7_gram104_left_eq : splitChild? row17503Orientation.signs box17503_7_gram104_run8 0 0 8 10 (-184985290096839) false = box17503_7_gram104_left := by decide +kernel

private def box17503_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram104_run8 0 0 8 10 (-184985290096839) true).map Grid.toRows)
private def box17503_7_gram104_right : Option (Grid 11) := box17503_7_gram104_rightRows.map Grid.ofRows
private theorem box17503_7_gram104_right_eq : splitChild? row17503Orientation.signs box17503_7_gram104_run8 0 0 8 10 (-184985290096839) true = box17503_7_gram104_right := by decide +kernel

private def box17503_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram104_left.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a172a193814381a27121a0a98091a87296718387a184a192a190a1a081a980))).map Grid.toRows)
private def box17503_7_gram105_run0 : Option (Grid 11) := box17503_7_gram105_run0Rows.map Grid.ofRows
private theorem box17503_7_gram105_run0_eq : (box17503_7_gram104_left.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a172a193814381a27121a0a98091a87296718387a184a192a190a1a081a980)) = box17503_7_gram105_run0 := by decide +kernel

private def box17503_7_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram105_run0.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a172a193814381a27121a0a98091a8))).map Grid.toRows)
private def box17503_7_gram105_run8 : Option (Grid 11) := box17503_7_gram105_run8Rows.map Grid.ofRows
private theorem box17503_7_gram105_run8_eq : (box17503_7_gram105_run0.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a172a193814381a27121a0a98091a8)) = box17503_7_gram105_run8 := by decide +kernel

private def box17503_7_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram105_run8.bind (run row17503Orientation.signs 7 0x312021a93298927682a5938497a1))).map Grid.toRows)
private def box17503_7_gram105_run16 : Option (Grid 11) := box17503_7_gram105_run16Rows.map Grid.ofRows
private theorem box17503_7_gram105_run16_eq : (box17503_7_gram105_run8.bind (run row17503Orientation.signs 7 0x312021a93298927682a5938497a1)) = box17503_7_gram105_run16 := by decide +kernel

private theorem box17503_7_gram105_run : box17503_7_gram104_left.bind (run row17503Orientation.signs 23 0x312021a93298927682a5938497a192a172a193814381a27121a0a98091a87296718387a184a192a190a1a081a980) = box17503_7_gram105_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312021a93298927682a5938497a192a172a193814381a27121a0a98091a87296718387a184a192a190a1a081a980 box17503_7_gram105_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a93298927682a5938497a192a172a193814381a27121a0a98091a8 box17503_7_gram105_run8_eq (box17503_7_gram105_run16_eq))

def box17503_7_gram105 : Tree 11 := .close 23 0x312021a93298927682a5938497a192a172a193814381a27121a0a98091a87296718387a184a192a190a1a081a980
private theorem box17503_7_gram105_checked : box17503_7_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram104_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram105_run (by decide +kernel)

private def box17503_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram104_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_7_gram106_run0 : Option (Grid 11) := box17503_7_gram106_run0Rows.map Grid.ofRows
private theorem box17503_7_gram106_run0_eq : (box17503_7_gram104_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_7_gram106_run0 := by decide +kernel

private theorem box17503_7_gram106_run : box17503_7_gram104_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_7_gram106_run0 :=
  box17503_7_gram106_run0_eq

private def box17503_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram106_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram106_left : Option (Grid 11) := box17503_7_gram106_leftRows.map Grid.ofRows
private theorem box17503_7_gram106_left_eq : splitChild? row17503Orientation.signs box17503_7_gram106_run0 0 0 1 8 (136258057965871) false = box17503_7_gram106_left := by decide +kernel

private def box17503_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram106_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram106_right : Option (Grid 11) := box17503_7_gram106_rightRows.map Grid.ofRows
private theorem box17503_7_gram106_right_eq : splitChild? row17503Orientation.signs box17503_7_gram106_run0 0 0 1 8 (136258057965871) true = box17503_7_gram106_right := by decide +kernel

private def box17503_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram106_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a85183a0818031))).map Grid.toRows)
private def box17503_7_gram107_run0 : Option (Grid 11) := box17503_7_gram107_run0Rows.map Grid.ofRows
private theorem box17503_7_gram107_run0_eq : (box17503_7_gram106_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a85183a0818031)) = box17503_7_gram107_run0 := by decide +kernel

private def box17503_7_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram107_run0.bind (run row17503Orientation.signs 3 0x927692a172a1))).map Grid.toRows)
private def box17503_7_gram107_run8 : Option (Grid 11) := box17503_7_gram107_run8Rows.map Grid.ofRows
private theorem box17503_7_gram107_run8_eq : (box17503_7_gram107_run0.bind (run row17503Orientation.signs 3 0x927692a172a1)) = box17503_7_gram107_run8 := by decide +kernel

private theorem box17503_7_gram107_run : box17503_7_gram106_left.bind (run row17503Orientation.signs 11 0x927692a172a1a2512180215051a850a85183a0818031) = box17503_7_gram107_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927692a172a1a2512180215051a850a85183a0818031 box17503_7_gram107_run0_eq (box17503_7_gram107_run8_eq)

def box17503_7_gram107 : Tree 11 := .close 11 0x927692a172a1a2512180215051a850a85183a0818031
private theorem box17503_7_gram107_checked : box17503_7_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram106_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram107_run (by decide +kernel)

private def box17503_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram106_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_7_gram108_run0 : Option (Grid 11) := box17503_7_gram108_run0Rows.map Grid.ofRows
private theorem box17503_7_gram108_run0_eq : (box17503_7_gram106_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8718387a1a0818031)) = box17503_7_gram108_run0 := by decide +kernel

private def box17503_7_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram108_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_7_gram108_run8 : Option (Grid 11) := box17503_7_gram108_run8Rows.map Grid.ofRows
private theorem box17503_7_gram108_run8_eq : (box17503_7_gram108_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_7_gram108_run8 := by decide +kernel

private theorem box17503_7_gram108_run : box17503_7_gram106_right.bind (run row17503Orientation.signs 14 0x927697a192a172a1a25121a0a980512051a850a8718387a1a0818031) = box17503_7_gram108_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0a980512051a850a8718387a1a0818031 box17503_7_gram108_run0_eq (box17503_7_gram108_run8_eq)

def box17503_7_gram108 : Tree 11 := .close 14 0x927697a192a172a1a25121a0a980512051a850a8718387a1a0818031
private theorem box17503_7_gram108_checked : box17503_7_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram106_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram108_run (by decide +kernel)

def box17503_7_gram106 : Tree 11 := .split 1 0x53a8 1 8 (136258057965871) box17503_7_gram107 box17503_7_gram108
private theorem box17503_7_gram106_checked : box17503_7_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram104_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram106_run box17503_7_gram106_left_eq box17503_7_gram106_right_eq box17503_7_gram107_checked box17503_7_gram108_checked

def box17503_7_gram104 : Tree 11 := .split 11 0x21a0a041403143819081918497a184a190a1a081a980 8 10 (-184985290096839) box17503_7_gram105 box17503_7_gram106
private theorem box17503_7_gram104_checked : box17503_7_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram102_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram104_run box17503_7_gram104_left_eq box17503_7_gram104_right_eq box17503_7_gram105_checked box17503_7_gram106_checked

def box17503_7_gram102 : Tree 11 := .split 13 0x90a1a98090a1a041403143819184908384a1a9819381a0818031 1 10 (58271646482075) box17503_7_gram103 box17503_7_gram104
private theorem box17503_7_gram102_checked : box17503_7_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram100_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram102_run box17503_7_gram102_left_eq box17503_7_gram102_right_eq box17503_7_gram103_checked box17503_7_gram104_checked

def box17503_7_gram100 : Tree 11 := .split 2 0x918484a1 1 8 (123978338667382) box17503_7_gram101 box17503_7_gram102
private theorem box17503_7_gram100_checked : box17503_7_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram99_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram100_run box17503_7_gram100_left_eq box17503_7_gram100_right_eq box17503_7_gram101_checked box17503_7_gram102_checked

private theorem box17503_7_gram109_run : box17503_7_gram99_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram99_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram99_right

private def box17503_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram99_right 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram109_left : Option (Grid 11) := box17503_7_gram109_leftRows.map Grid.ofRows
private theorem box17503_7_gram109_left_eq : splitChild? row17503Orientation.signs box17503_7_gram99_right 0 0 1 8 (123978338667382) false = box17503_7_gram109_left := by decide +kernel

private def box17503_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram99_right 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram109_right : Option (Grid 11) := box17503_7_gram109_rightRows.map Grid.ofRows
private theorem box17503_7_gram109_right_eq : splitChild? row17503Orientation.signs box17503_7_gram99_right 0 0 1 8 (123978338667382) true = box17503_7_gram109_right := by decide +kernel

private def box17503_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram109_left.bind (run row17503Orientation.signs 8 0x821021a9927682a5a28582a197817281827187312180718387a1a9818031))).map Grid.toRows)
private def box17503_7_gram110_run0 : Option (Grid 11) := box17503_7_gram110_run0Rows.map Grid.ofRows
private theorem box17503_7_gram110_run0_eq : (box17503_7_gram109_left.bind (run row17503Orientation.signs 8 0x821021a9927682a5a28582a197817281827187312180718387a1a9818031)) = box17503_7_gram110_run0 := by decide +kernel

private def box17503_7_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram110_run0.bind (run row17503Orientation.signs 7 0x821021a9927682a5a28582a19781))).map Grid.toRows)
private def box17503_7_gram110_run8 : Option (Grid 11) := box17503_7_gram110_run8Rows.map Grid.ofRows
private theorem box17503_7_gram110_run8_eq : (box17503_7_gram110_run0.bind (run row17503Orientation.signs 7 0x821021a9927682a5a28582a19781)) = box17503_7_gram110_run8 := by decide +kernel

private theorem box17503_7_gram110_run : box17503_7_gram109_left.bind (run row17503Orientation.signs 15 0x821021a9927682a5a28582a197817281827187312180718387a1a9818031) = box17503_7_gram110_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x821021a9927682a5a28582a197817281827187312180718387a1a9818031 box17503_7_gram110_run0_eq (box17503_7_gram110_run8_eq)

def box17503_7_gram110 : Tree 11 := .close 15 0x821021a9927682a5a28582a197817281827187312180718387a1a9818031
private theorem box17503_7_gram110_checked : box17503_7_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram109_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram110_run (by decide +kernel)

private def box17503_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram109_right.bind (run row17503Orientation.signs 8 0x518353a8a341a0414031438184a18031))).map Grid.toRows)
private def box17503_7_gram111_run0 : Option (Grid 11) := box17503_7_gram111_run0Rows.map Grid.ofRows
private theorem box17503_7_gram111_run0_eq : (box17503_7_gram109_right.bind (run row17503Orientation.signs 8 0x518353a8a341a0414031438184a18031)) = box17503_7_gram111_run0 := by decide +kernel

private theorem box17503_7_gram111_run : box17503_7_gram109_right.bind (run row17503Orientation.signs 8 0x518353a8a341a0414031438184a18031) = box17503_7_gram111_run0 :=
  box17503_7_gram111_run0_eq

private def box17503_7_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram111_run0 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram111_left : Option (Grid 11) := box17503_7_gram111_leftRows.map Grid.ofRows
private theorem box17503_7_gram111_left_eq : splitChild? row17503Orientation.signs box17503_7_gram111_run0 0 0 8 10 (-159642561373887) false = box17503_7_gram111_left := by decide +kernel

private def box17503_7_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram111_run0 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram111_right : Option (Grid 11) := box17503_7_gram111_rightRows.map Grid.ofRows
private theorem box17503_7_gram111_right_eq : splitChild? row17503Orientation.signs box17503_7_gram111_run0 0 0 8 10 (-159642561373887) true = box17503_7_gram111_right := by decide +kernel

private def box17503_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram111_left.bind (run row17503Orientation.signs 8 0x725175a151a851839083938175a853a8918484a1))).map Grid.toRows)
private def box17503_7_gram112_run0 : Option (Grid 11) := box17503_7_gram112_run0Rows.map Grid.ofRows
private theorem box17503_7_gram112_run0_eq : (box17503_7_gram111_left.bind (run row17503Orientation.signs 8 0x725175a151a851839083938175a853a8918484a1)) = box17503_7_gram112_run0 := by decide +kernel

private def box17503_7_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram112_run0.bind (run row17503Orientation.signs 2 0x725175a1))).map Grid.toRows)
private def box17503_7_gram112_run8 : Option (Grid 11) := box17503_7_gram112_run8Rows.map Grid.ofRows
private theorem box17503_7_gram112_run8_eq : (box17503_7_gram112_run0.bind (run row17503Orientation.signs 2 0x725175a1)) = box17503_7_gram112_run8 := by decide +kernel

private theorem box17503_7_gram112_run : box17503_7_gram111_left.bind (run row17503Orientation.signs 10 0x725175a151a851839083938175a853a8918484a1) = box17503_7_gram112_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x725175a151a851839083938175a853a8918484a1 box17503_7_gram112_run0_eq (box17503_7_gram112_run8_eq)

private def box17503_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram112_run8 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram112_left : Option (Grid 11) := box17503_7_gram112_leftRows.map Grid.ofRows
private theorem box17503_7_gram112_left_eq : splitChild? row17503Orientation.signs box17503_7_gram112_run8 0 0 1 10 (58271646482075) false = box17503_7_gram112_left := by decide +kernel

private def box17503_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram112_run8 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram112_right : Option (Grid 11) := box17503_7_gram112_rightRows.map Grid.ofRows
private theorem box17503_7_gram112_right_eq : splitChild? row17503Orientation.signs box17503_7_gram112_run8 0 0 1 10 (58271646482075) true = box17503_7_gram112_right := by decide +kernel

private def box17503_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram112_left.bind (run row17503Orientation.signs 8 0x512021a951879276a28597a175a182a172a1a25121a0a98051a850a8518787a582a59184908487a175a184a140a1a081a251))).map Grid.toRows)
private def box17503_7_gram113_run0 : Option (Grid 11) := box17503_7_gram113_run0Rows.map Grid.ofRows
private theorem box17503_7_gram113_run0_eq : (box17503_7_gram112_left.bind (run row17503Orientation.signs 8 0x512021a951879276a28597a175a182a172a1a25121a0a98051a850a8518787a582a59184908487a175a184a140a1a081a251)) = box17503_7_gram113_run0 := by decide +kernel

private def box17503_7_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram113_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a28597a175a182a172a1a25121a0a98051a850a8518787a582a5))).map Grid.toRows)
private def box17503_7_gram113_run8 : Option (Grid 11) := box17503_7_gram113_run8Rows.map Grid.ofRows
private theorem box17503_7_gram113_run8_eq : (box17503_7_gram113_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a28597a175a182a172a1a25121a0a98051a850a8518787a582a5)) = box17503_7_gram113_run8 := by decide +kernel

private def box17503_7_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram113_run8.bind (run row17503Orientation.signs 8 0x512021a951879276a28597a175a182a172a1))).map Grid.toRows)
private def box17503_7_gram113_run16 : Option (Grid 11) := box17503_7_gram113_run16Rows.map Grid.ofRows
private theorem box17503_7_gram113_run16_eq : (box17503_7_gram113_run8.bind (run row17503Orientation.signs 8 0x512021a951879276a28597a175a182a172a1)) = box17503_7_gram113_run16 := by decide +kernel

private def box17503_7_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram113_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_7_gram113_run24 : Option (Grid 11) := box17503_7_gram113_run24Rows.map Grid.ofRows
private theorem box17503_7_gram113_run24_eq : (box17503_7_gram113_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_7_gram113_run24 := by decide +kernel

private theorem box17503_7_gram113_run : box17503_7_gram112_left.bind (run row17503Orientation.signs 25 0x512021a951879276a28597a175a182a172a1a25121a0a98051a850a8518787a582a59184908487a175a184a140a1a081a251) = box17503_7_gram113_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a951879276a28597a175a182a172a1a25121a0a98051a850a8518787a582a59184908487a175a184a140a1a081a251 box17503_7_gram113_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a951879276a28597a175a182a172a1a25121a0a98051a850a8518787a582a5 box17503_7_gram113_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a951879276a28597a175a182a172a1 box17503_7_gram113_run16_eq (box17503_7_gram113_run24_eq)))

def box17503_7_gram113 : Tree 11 := .close 25 0x512021a951879276a28597a175a182a172a1a25121a0a98051a850a8518787a582a59184908487a175a184a140a1a081a251
private theorem box17503_7_gram113_checked : box17503_7_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram112_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram113_run (by decide +kernel)

private def box17503_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram112_right.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a59062605297a190a1a251725121a0a98051a850a89276918497a175a184a1a981a081a251))).map Grid.toRows)
private def box17503_7_gram114_run0 : Option (Grid 11) := box17503_7_gram114_run0Rows.map Grid.ofRows
private theorem box17503_7_gram114_run0_eq : (box17503_7_gram112_right.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a59062605297a190a1a251725121a0a98051a850a89276918497a175a184a1a981a081a251)) = box17503_7_gram114_run0 := by decide +kernel

private def box17503_7_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram114_run0.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a59062605297a190a1a251725121a0a98051a850a8))).map Grid.toRows)
private def box17503_7_gram114_run8 : Option (Grid 11) := box17503_7_gram114_run8Rows.map Grid.ofRows
private theorem box17503_7_gram114_run8_eq : (box17503_7_gram114_run0.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a59062605297a190a1a251725121a0a98051a850a8)) = box17503_7_gram114_run8 := by decide +kernel

private def box17503_7_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram114_run8.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a590626052))).map Grid.toRows)
private def box17503_7_gram114_run16 : Option (Grid 11) := box17503_7_gram114_run16Rows.map Grid.ofRows
private theorem box17503_7_gram114_run16_eq : (box17503_7_gram114_run8.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a590626052)) = box17503_7_gram114_run16 := by decide +kernel

private def box17503_7_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram114_run16.bind (run row17503Orientation.signs 5 0x92a1a251a98021808230))).map Grid.toRows)
private def box17503_7_gram114_run24 : Option (Grid 11) := box17503_7_gram114_run24Rows.map Grid.ofRows
private theorem box17503_7_gram114_run24_eq : (box17503_7_gram114_run16.bind (run row17503Orientation.signs 5 0x92a1a251a98021808230)) = box17503_7_gram114_run24 := by decide +kernel

private theorem box17503_7_gram114_run : box17503_7_gram112_right.bind (run row17503Orientation.signs 29 0x92a1a251a9802180823021305120321021a9927682a59062605297a190a1a251725121a0a98051a850a89276918497a175a184a1a981a081a251) = box17503_7_gram114_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x92a1a251a9802180823021305120321021a9927682a59062605297a190a1a251725121a0a98051a850a89276918497a175a184a1a981a081a251 box17503_7_gram114_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a251a9802180823021305120321021a9927682a59062605297a190a1a251725121a0a98051a850a8 box17503_7_gram114_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a251a9802180823021305120321021a9927682a590626052 box17503_7_gram114_run16_eq (box17503_7_gram114_run24_eq)))

def box17503_7_gram114 : Tree 11 := .close 29 0x92a1a251a9802180823021305120321021a9927682a59062605297a190a1a251725121a0a98051a850a89276918497a175a184a1a981a081a251
private theorem box17503_7_gram114_checked : box17503_7_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram112_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram114_run (by decide +kernel)

def box17503_7_gram112 : Tree 11 := .split 10 0x725175a151a851839083938175a853a8918484a1 1 10 (58271646482075) box17503_7_gram113 box17503_7_gram114
private theorem box17503_7_gram112_checked : box17503_7_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram111_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram112_run box17503_7_gram112_left_eq box17503_7_gram112_right_eq box17503_7_gram113_checked box17503_7_gram114_checked

private def box17503_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram111_right.bind (run row17503Orientation.signs 8 0x906254a1a2515187927697a175a197817251a98051879184908387a18753605275a1938175a851a850a8a081))).map Grid.toRows)
private def box17503_7_gram115_run0 : Option (Grid 11) := box17503_7_gram115_run0Rows.map Grid.ofRows
private theorem box17503_7_gram115_run0_eq : (box17503_7_gram111_right.bind (run row17503Orientation.signs 8 0x906254a1a2515187927697a175a197817251a98051879184908387a18753605275a1938175a851a850a8a081)) = box17503_7_gram115_run0 := by decide +kernel

private def box17503_7_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram115_run0.bind (run row17503Orientation.signs 8 0x906254a1a2515187927697a175a197817251a98051879184908387a1))).map Grid.toRows)
private def box17503_7_gram115_run8 : Option (Grid 11) := box17503_7_gram115_run8Rows.map Grid.ofRows
private theorem box17503_7_gram115_run8_eq : (box17503_7_gram115_run0.bind (run row17503Orientation.signs 8 0x906254a1a2515187927697a175a197817251a98051879184908387a1)) = box17503_7_gram115_run8 := by decide +kernel

private def box17503_7_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram115_run8.bind (run row17503Orientation.signs 6 0x906254a1a2515187927697a1))).map Grid.toRows)
private def box17503_7_gram115_run16 : Option (Grid 11) := box17503_7_gram115_run16Rows.map Grid.ofRows
private theorem box17503_7_gram115_run16_eq : (box17503_7_gram115_run8.bind (run row17503Orientation.signs 6 0x906254a1a2515187927697a1)) = box17503_7_gram115_run16 := by decide +kernel

private theorem box17503_7_gram115_run : box17503_7_gram111_right.bind (run row17503Orientation.signs 22 0x906254a1a2515187927697a175a197817251a98051879184908387a18753605275a1938175a851a850a8a081) = box17503_7_gram115_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x906254a1a2515187927697a175a197817251a98051879184908387a18753605275a1938175a851a850a8a081 box17503_7_gram115_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x906254a1a2515187927697a175a197817251a98051879184908387a1 box17503_7_gram115_run8_eq (box17503_7_gram115_run16_eq))

private def box17503_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram115_run16 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram115_left : Option (Grid 11) := box17503_7_gram115_leftRows.map Grid.ofRows
private theorem box17503_7_gram115_left_eq : splitChild? row17503Orientation.signs box17503_7_gram115_run16 0 0 1 10 (58271646482075) false = box17503_7_gram115_left := by decide +kernel

private def box17503_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram115_run16 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram115_right : Option (Grid 11) := box17503_7_gram115_rightRows.map Grid.ofRows
private theorem box17503_7_gram115_right_eq : splitChild? row17503Orientation.signs box17503_7_gram115_run16 0 0 1 10 (58271646482075) true = box17503_7_gram115_right := by decide +kernel

private def box17503_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram115_left.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94298927682a5a28597a184a182a172a140a1a081a251425121a0a980))).map Grid.toRows)
private def box17503_7_gram116_run0 : Option (Grid 11) := box17503_7_gram116_run0Rows.map Grid.ofRows
private theorem box17503_7_gram116_run0_eq : (box17503_7_gram115_left.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94298927682a5a28597a184a182a172a140a1a081a251425121a0a980)) = box17503_7_gram116_run0 := by decide +kernel

private def box17503_7_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram116_run0.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94298927682a5a28597a184a1))).map Grid.toRows)
private def box17503_7_gram116_run8 : Option (Grid 11) := box17503_7_gram116_run8Rows.map Grid.ofRows
private theorem box17503_7_gram116_run8_eq : (box17503_7_gram116_run0.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94298927682a5a28597a184a1)) = box17503_7_gram116_run8 := by decide +kernel

private def box17503_7_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram116_run8.bind (run row17503Orientation.signs 6 0x813232818231218082402130))).map Grid.toRows)
private def box17503_7_gram116_run16 : Option (Grid 11) := box17503_7_gram116_run16Rows.map Grid.ofRows
private theorem box17503_7_gram116_run16_eq : (box17503_7_gram116_run8.bind (run row17503Orientation.signs 6 0x813232818231218082402130)) = box17503_7_gram116_run16 := by decide +kernel

private theorem box17503_7_gram116_run : box17503_7_gram115_left.bind (run row17503Orientation.signs 22 0x813232818231218082402130321021a94298927682a5a28597a184a182a172a140a1a081a251425121a0a980) = box17503_7_gram116_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x813232818231218082402130321021a94298927682a5a28597a184a182a172a140a1a081a251425121a0a980 box17503_7_gram116_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x813232818231218082402130321021a94298927682a5a28597a184a1 box17503_7_gram116_run8_eq (box17503_7_gram116_run16_eq))

def box17503_7_gram116 : Tree 11 := .close 22 0x813232818231218082402130321021a94298927682a5a28597a184a182a172a140a1a081a251425121a0a980
private theorem box17503_7_gram116_checked : box17503_7_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram115_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram116_run (by decide +kernel)

private def box17503_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram115_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a1a251725121a0a98051a89184908375a184a19381a081a251))).map Grid.toRows)
private def box17503_7_gram117_run0 : Option (Grid 11) := box17503_7_gram117_run0Rows.map Grid.ofRows
private theorem box17503_7_gram117_run0_eq : (box17503_7_gram115_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a1a251725121a0a98051a89184908375a184a19381a081a251)) = box17503_7_gram117_run0 := by decide +kernel

private def box17503_7_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram117_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a1a251725121a0a980))).map Grid.toRows)
private def box17503_7_gram117_run8 : Option (Grid 11) := box17503_7_gram117_run8Rows.map Grid.ofRows
private theorem box17503_7_gram117_run8_eq : (box17503_7_gram117_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a1a251725121a0a980)) = box17503_7_gram117_run8 := by decide +kernel

private def box17503_7_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram117_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276))).map Grid.toRows)
private def box17503_7_gram117_run16 : Option (Grid 11) := box17503_7_gram117_run16Rows.map Grid.ofRows
private theorem box17503_7_gram117_run16_eq : (box17503_7_gram117_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276)) = box17503_7_gram117_run16 := by decide +kernel

private theorem box17503_7_gram117_run : box17503_7_gram115_right.bind (run row17503Orientation.signs 22 0x218021308210321021a9927682a5a28597a182a1a251725121a0a98051a89184908375a184a19381a081a251) = box17503_7_gram117_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x218021308210321021a9927682a5a28597a182a1a251725121a0a98051a89184908375a184a19381a081a251 box17503_7_gram117_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x218021308210321021a9927682a5a28597a182a1a251725121a0a980 box17503_7_gram117_run8_eq (box17503_7_gram117_run16_eq))

def box17503_7_gram117 : Tree 11 := .close 22 0x218021308210321021a9927682a5a28597a182a1a251725121a0a98051a89184908375a184a19381a081a251
private theorem box17503_7_gram117_checked : box17503_7_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram115_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram117_run (by decide +kernel)

def box17503_7_gram115 : Tree 11 := .split 22 0x906254a1a2515187927697a175a197817251a98051879184908387a18753605275a1938175a851a850a8a081 1 10 (58271646482075) box17503_7_gram116 box17503_7_gram117
private theorem box17503_7_gram115_checked : box17503_7_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram111_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram115_run box17503_7_gram115_left_eq box17503_7_gram115_right_eq box17503_7_gram116_checked box17503_7_gram117_checked

def box17503_7_gram111 : Tree 11 := .split 8 0x518353a8a341a0414031438184a18031 8 10 (-159642561373887) box17503_7_gram112 box17503_7_gram115
private theorem box17503_7_gram111_checked : box17503_7_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram109_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram111_run box17503_7_gram111_left_eq box17503_7_gram111_right_eq box17503_7_gram112_checked box17503_7_gram115_checked

def box17503_7_gram109 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram110 box17503_7_gram111
private theorem box17503_7_gram109_checked : box17503_7_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram99_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram109_run box17503_7_gram109_left_eq box17503_7_gram109_right_eq box17503_7_gram110_checked box17503_7_gram111_checked

def box17503_7_gram99 : Tree 11 := .split 0 0x0 8 10 (-172313925735363) box17503_7_gram100 box17503_7_gram109
private theorem box17503_7_gram99_checked : box17503_7_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram98_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram99_run box17503_7_gram99_left_eq box17503_7_gram99_right_eq box17503_7_gram100_checked box17503_7_gram109_checked

private def box17503_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram98_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_7_gram118_run0 : Option (Grid 11) := box17503_7_gram118_run0Rows.map Grid.ofRows
private theorem box17503_7_gram118_run0_eq : (box17503_7_gram98_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_7_gram118_run0 := by decide +kernel

private theorem box17503_7_gram118_run : box17503_7_gram98_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_7_gram118_run0 :=
  box17503_7_gram118_run0_eq

private def box17503_7_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram118_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram118_left : Option (Grid 11) := box17503_7_gram118_leftRows.map Grid.ofRows
private theorem box17503_7_gram118_left_eq : splitChild? row17503Orientation.signs box17503_7_gram118_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram118_left := by decide +kernel

private def box17503_7_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram118_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram118_right : Option (Grid 11) := box17503_7_gram118_rightRows.map Grid.ofRows
private theorem box17503_7_gram118_right_eq : splitChild? row17503Orientation.signs box17503_7_gram118_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram118_right := by decide +kernel

private def box17503_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram118_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_7_gram119_run0 : Option (Grid 11) := box17503_7_gram119_run0Rows.map Grid.ofRows
private theorem box17503_7_gram119_run0_eq : (box17503_7_gram118_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_7_gram119_run0 := by decide +kernel

private theorem box17503_7_gram119_run : box17503_7_gram118_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_7_gram119_run0 :=
  box17503_7_gram119_run0_eq

private def box17503_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram119_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram119_left : Option (Grid 11) := box17503_7_gram119_leftRows.map Grid.ofRows
private theorem box17503_7_gram119_left_eq : splitChild? row17503Orientation.signs box17503_7_gram119_run0 0 0 1 8 (123978338667382) false = box17503_7_gram119_left := by decide +kernel

private def box17503_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram119_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram119_right : Option (Grid 11) := box17503_7_gram119_rightRows.map Grid.ofRows
private theorem box17503_7_gram119_right_eq : splitChild? row17503Orientation.signs box17503_7_gram119_run0 0 0 1 8 (123978338667382) true = box17503_7_gram119_right := by decide +kernel

private def box17503_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram119_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a18231218082a5a28597a18231a9803210a04190412180918484a1a08140818031))).map Grid.toRows)
private def box17503_7_gram120_run0 : Option (Grid 11) := box17503_7_gram120_run0Rows.map Grid.ofRows
private theorem box17503_7_gram120_run0_eq : (box17503_7_gram119_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a18231218082a5a28597a18231a9803210a04190412180918484a1a08140818031)) = box17503_7_gram120_run0 := by decide +kernel

private def box17503_7_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram120_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a18231218082a5a28597a18231a9803210))).map Grid.toRows)
private def box17503_7_gram120_run8 : Option (Grid 11) := box17503_7_gram120_run8Rows.map Grid.ofRows
private theorem box17503_7_gram120_run8_eq : (box17503_7_gram120_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a18231218082a5a28597a18231a9803210)) = box17503_7_gram120_run8 := by decide +kernel

private def box17503_7_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram120_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592a172a1))).map Grid.toRows)
private def box17503_7_gram120_run16 : Option (Grid 11) := box17503_7_gram120_run16Rows.map Grid.ofRows
private theorem box17503_7_gram120_run16_eq : (box17503_7_gram120_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592a172a1)) = box17503_7_gram120_run16 := by decide +kernel

private theorem box17503_7_gram120_run : box17503_7_gram119_left.bind (run row17503Orientation.signs 23 0x21a921a772969276a28592a172a18231218082a5a28597a18231a9803210a04190412180918484a1a08140818031) = box17503_7_gram120_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a28592a172a18231218082a5a28597a18231a9803210a04190412180918484a1a08140818031 box17503_7_gram120_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a28592a172a18231218082a5a28597a18231a9803210 box17503_7_gram120_run8_eq (box17503_7_gram120_run16_eq))

def box17503_7_gram120 : Tree 11 := .close 23 0x21a921a772969276a28592a172a18231218082a5a28597a18231a9803210a04190412180918484a1a08140818031
private theorem box17503_7_gram120_checked : box17503_7_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram119_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram120_run (by decide +kernel)

private def box17503_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram119_right.bind (run row17503Orientation.signs 8 0xa0414031438191a87483908387a184a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram121_run0 : Option (Grid 11) := box17503_7_gram121_run0Rows.map Grid.ofRows
private theorem box17503_7_gram121_run0_eq : (box17503_7_gram119_right.bind (run row17503Orientation.signs 8 0xa0414031438191a87483908387a184a193814381a0818031)) = box17503_7_gram121_run0 := by decide +kernel

private def box17503_7_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram121_run0.bind (run row17503Orientation.signs 4 0xa0414031438191a8))).map Grid.toRows)
private def box17503_7_gram121_run8 : Option (Grid 11) := box17503_7_gram121_run8Rows.map Grid.ofRows
private theorem box17503_7_gram121_run8_eq : (box17503_7_gram121_run0.bind (run row17503Orientation.signs 4 0xa0414031438191a8)) = box17503_7_gram121_run8 := by decide +kernel

private theorem box17503_7_gram121_run : box17503_7_gram119_right.bind (run row17503Orientation.signs 12 0xa0414031438191a87483908387a184a193814381a0818031) = box17503_7_gram121_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa0414031438191a87483908387a184a193814381a0818031 box17503_7_gram121_run0_eq (box17503_7_gram121_run8_eq)

private def box17503_7_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram121_run8 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram121_left : Option (Grid 11) := box17503_7_gram121_leftRows.map Grid.ofRows
private theorem box17503_7_gram121_left_eq : splitChild? row17503Orientation.signs box17503_7_gram121_run8 0 0 1 10 (83614375205027) false = box17503_7_gram121_left := by decide +kernel

private def box17503_7_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram121_run8 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram121_right : Option (Grid 11) := box17503_7_gram121_rightRows.map Grid.ofRows
private theorem box17503_7_gram121_right_eq : splitChild? row17503Orientation.signs box17503_7_gram121_run8 0 0 1 10 (83614375205027) true = box17503_7_gram121_right := by decide +kernel

private def box17503_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram121_left.bind (run row17503Orientation.signs 8 0x3210427664a7729697a174a192a172a1a980718387a19081a37121a071a474a190a1a941a041))).map Grid.toRows)
private def box17503_7_gram122_run0 : Option (Grid 11) := box17503_7_gram122_run0Rows.map Grid.ofRows
private theorem box17503_7_gram122_run0_eq : (box17503_7_gram121_left.bind (run row17503Orientation.signs 8 0x3210427664a7729697a174a192a172a1a980718387a19081a37121a071a474a190a1a941a041)) = box17503_7_gram122_run0 := by decide +kernel

private def box17503_7_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram122_run0.bind (run row17503Orientation.signs 8 0x3210427664a7729697a174a192a172a1a980718387a1))).map Grid.toRows)
private def box17503_7_gram122_run8 : Option (Grid 11) := box17503_7_gram122_run8Rows.map Grid.ofRows
private theorem box17503_7_gram122_run8_eq : (box17503_7_gram122_run0.bind (run row17503Orientation.signs 8 0x3210427664a7729697a174a192a172a1a980718387a1)) = box17503_7_gram122_run8 := by decide +kernel

private def box17503_7_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram122_run8.bind (run row17503Orientation.signs 3 0x3210427664a7))).map Grid.toRows)
private def box17503_7_gram122_run16 : Option (Grid 11) := box17503_7_gram122_run16Rows.map Grid.ofRows
private theorem box17503_7_gram122_run16_eq : (box17503_7_gram122_run8.bind (run row17503Orientation.signs 3 0x3210427664a7)) = box17503_7_gram122_run16 := by decide +kernel

private theorem box17503_7_gram122_run : box17503_7_gram121_left.bind (run row17503Orientation.signs 19 0x3210427664a7729697a174a192a172a1a980718387a19081a37121a071a474a190a1a941a041) = box17503_7_gram122_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x3210427664a7729697a174a192a172a1a980718387a19081a37121a071a474a190a1a941a041 box17503_7_gram122_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x3210427664a7729697a174a192a172a1a980718387a1 box17503_7_gram122_run8_eq (box17503_7_gram122_run16_eq))

private def box17503_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram122_run16 0 0 8 10 (-184985290096839) false).map Grid.toRows)
private def box17503_7_gram122_left : Option (Grid 11) := box17503_7_gram122_leftRows.map Grid.ofRows
private theorem box17503_7_gram122_left_eq : splitChild? row17503Orientation.signs box17503_7_gram122_run16 0 0 8 10 (-184985290096839) false = box17503_7_gram122_left := by decide +kernel

private def box17503_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram122_run16 0 0 8 10 (-184985290096839) true).map Grid.toRows)
private def box17503_7_gram122_right : Option (Grid 11) := box17503_7_gram122_rightRows.map Grid.ofRows
private theorem box17503_7_gram122_right_eq : splitChild? row17503Orientation.signs box17503_7_gram122_run16 0 0 8 10 (-184985290096839) true = box17503_7_gram122_right := by decide +kernel

private def box17503_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram122_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980))).map Grid.toRows)
private def box17503_7_gram123_run0 : Option (Grid 11) := box17503_7_gram123_run0Rows.map Grid.ofRows
private theorem box17503_7_gram123_run0_eq : (box17503_7_gram122_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980)) = box17503_7_gram123_run0 := by decide +kernel

private def box17503_7_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram123_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a8))).map Grid.toRows)
private def box17503_7_gram123_run8 : Option (Grid 11) := box17503_7_gram123_run8Rows.map Grid.ofRows
private theorem box17503_7_gram123_run8_eq : (box17503_7_gram123_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a8)) = box17503_7_gram123_run8 := by decide +kernel

private def box17503_7_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram123_run8.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285))).map Grid.toRows)
private def box17503_7_gram123_run16 : Option (Grid 11) := box17503_7_gram123_run16Rows.map Grid.ofRows
private theorem box17503_7_gram123_run16_eq : (box17503_7_gram123_run8.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285)) = box17503_7_gram123_run16 := by decide +kernel

private theorem box17503_7_gram123_run : box17503_7_gram122_left.bind (run row17503Orientation.signs 21 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980) = box17503_7_gram123_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980 box17503_7_gram123_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a72187729682a5a285824397a192a14381a27142a021a091a8 box17503_7_gram123_run8_eq (box17503_7_gram123_run16_eq))

def box17503_7_gram123 : Tree 11 := .close 21 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980
private theorem box17503_7_gram123_checked : box17503_7_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram122_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram123_run (by decide +kernel)

private def box17503_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram122_right.bind (run row17503Orientation.signs 4 0x53a8a38553a8a385))).map Grid.toRows)
private def box17503_7_gram124_run0 : Option (Grid 11) := box17503_7_gram124_run0Rows.map Grid.ofRows
private theorem box17503_7_gram124_run0_eq : (box17503_7_gram122_right.bind (run row17503Orientation.signs 4 0x53a8a38553a8a385)) = box17503_7_gram124_run0 := by decide +kernel

private theorem box17503_7_gram124_run : box17503_7_gram122_right.bind (run row17503Orientation.signs 4 0x53a8a38553a8a385) = box17503_7_gram124_run0 :=
  box17503_7_gram124_run0_eq

private def box17503_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram124_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram124_left : Option (Grid 11) := box17503_7_gram124_leftRows.map Grid.ofRows
private theorem box17503_7_gram124_left_eq : splitChild? row17503Orientation.signs box17503_7_gram124_run0 0 0 1 8 (136258057965871) false = box17503_7_gram124_left := by decide +kernel

private def box17503_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram124_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram124_right : Option (Grid 11) := box17503_7_gram124_rightRows.map Grid.ofRows
private theorem box17503_7_gram124_right_eq : splitChild? row17503Orientation.signs box17503_7_gram124_run0 0 0 1 8 (136258057965871) true = box17503_7_gram124_right := by decide +kernel

private def box17503_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram124_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031))).map Grid.toRows)
private def box17503_7_gram125_run0 : Option (Grid 11) := box17503_7_gram125_run0Rows.map Grid.ofRows
private theorem box17503_7_gram125_run0_eq : (box17503_7_gram124_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031)) = box17503_7_gram125_run0 := by decide +kernel

private theorem box17503_7_gram125_run : box17503_7_gram124_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031) = box17503_7_gram125_run0 :=
  box17503_7_gram125_run0_eq

def box17503_7_gram125 : Tree 11 := .close 8 0x927692a172a1a251218051a851838031
private theorem box17503_7_gram125_checked : box17503_7_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram124_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram125_run (by decide +kernel)

private def box17503_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram124_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a98091a8718387a184a140a1a0819081))).map Grid.toRows)
private def box17503_7_gram126_run0 : Option (Grid 11) := box17503_7_gram126_run0Rows.map Grid.ofRows
private theorem box17503_7_gram126_run0_eq : (box17503_7_gram124_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a98091a8718387a184a140a1a0819081)) = box17503_7_gram126_run0 := by decide +kernel

private def box17503_7_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram126_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0))).map Grid.toRows)
private def box17503_7_gram126_run8 : Option (Grid 11) := box17503_7_gram126_run8Rows.map Grid.ofRows
private theorem box17503_7_gram126_run8_eq : (box17503_7_gram126_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0)) = box17503_7_gram126_run8 := by decide +kernel

private def box17503_7_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram126_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_7_gram126_run16 : Option (Grid 11) := box17503_7_gram126_run16Rows.map Grid.ofRows
private theorem box17503_7_gram126_run16_eq : (box17503_7_gram126_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_7_gram126_run16 := by decide +kernel

private theorem box17503_7_gram126_run : box17503_7_gram124_right.bind (run row17503Orientation.signs 17 0x21a77296a285824397a192a1438142a021a0a98091a8718387a184a140a1a0819081) = box17503_7_gram126_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a285824397a192a1438142a021a0a98091a8718387a184a140a1a0819081 box17503_7_gram126_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a285824397a192a1438142a021a0 box17503_7_gram126_run8_eq (box17503_7_gram126_run16_eq))

def box17503_7_gram126 : Tree 11 := .close 17 0x21a77296a285824397a192a1438142a021a0a98091a8718387a184a140a1a0819081
private theorem box17503_7_gram126_checked : box17503_7_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram124_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram126_run (by decide +kernel)

def box17503_7_gram124 : Tree 11 := .split 4 0x53a8a38553a8a385 1 8 (136258057965871) box17503_7_gram125 box17503_7_gram126
private theorem box17503_7_gram124_checked : box17503_7_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram122_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram124_run box17503_7_gram124_left_eq box17503_7_gram124_right_eq box17503_7_gram125_checked box17503_7_gram126_checked

def box17503_7_gram122 : Tree 11 := .split 19 0x3210427664a7729697a174a192a172a1a980718387a19081a37121a071a474a190a1a941a041 8 10 (-184985290096839) box17503_7_gram123 box17503_7_gram124
private theorem box17503_7_gram122_checked : box17503_7_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram121_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram122_run box17503_7_gram122_left_eq box17503_7_gram122_right_eq box17503_7_gram123_checked box17503_7_gram124_checked

private def box17503_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram121_right.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a187a174a192a14381a94142a021a091a891a471a4718387a184a174a140a1a081))).map Grid.toRows)
private def box17503_7_gram127_run0 : Option (Grid 11) := box17503_7_gram127_run0Rows.map Grid.ofRows
private theorem box17503_7_gram127_run0_eq : (box17503_7_gram121_right.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a187a174a192a14381a94142a021a091a891a471a4718387a184a174a140a1a081)) = box17503_7_gram127_run0 := by decide +kernel

private def box17503_7_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram127_run0.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a187a174a192a14381a94142a021a091a8))).map Grid.toRows)
private def box17503_7_gram127_run8 : Option (Grid 11) := box17503_7_gram127_run8Rows.map Grid.ofRows
private theorem box17503_7_gram127_run8_eq : (box17503_7_gram127_run0.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a187a174a192a14381a94142a021a091a8)) = box17503_7_gram127_run8 := by decide +kernel

private def box17503_7_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram127_run8.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a1))).map Grid.toRows)
private def box17503_7_gram127_run16 : Option (Grid 11) := box17503_7_gram127_run16Rows.map Grid.ofRows
private theorem box17503_7_gram127_run16_eq : (box17503_7_gram127_run8.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a1)) = box17503_7_gram127_run16 := by decide +kernel

private def box17503_7_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram127_run16.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1))).map Grid.toRows)
private def box17503_7_gram127_run24 : Option (Grid 11) := box17503_7_gram127_run24Rows.map Grid.ofRows
private theorem box17503_7_gram127_run24_eq : (box17503_7_gram127_run16.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1)) = box17503_7_gram127_run24 := by decide +kernel

private def box17503_7_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram127_run24.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a2717261823187212180))).map Grid.toRows)
private def box17503_7_gram127_run32 : Option (Grid 11) := box17503_7_gram127_run32Rows.map Grid.ofRows
private theorem box17503_7_gram127_run32_eq : (box17503_7_gram127_run24.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a1a2717261823187212180)) = box17503_7_gram127_run32 := by decide +kernel

private def box17503_7_gram127_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram127_run32.bind (run row17503Orientation.signs 3 0x218772969276))).map Grid.toRows)
private def box17503_7_gram127_run40 : Option (Grid 11) := box17503_7_gram127_run40Rows.map Grid.ofRows
private theorem box17503_7_gram127_run40_eq : (box17503_7_gram127_run32.bind (run row17503Orientation.signs 3 0x218772969276)) = box17503_7_gram127_run40 := by decide +kernel

private theorem box17503_7_gram127_run : box17503_7_gram121_right.bind (run row17503Orientation.signs 43 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a187a174a192a14381a94142a021a091a891a471a4718387a184a174a140a1a081) = box17503_7_gram127_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a187a174a192a14381a94142a021a091a891a471a4718387a184a174a140a1a081 box17503_7_gram127_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a187a174a192a14381a94142a021a091a8 box17503_7_gram127_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a1 box17503_7_gram127_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1 box17503_7_gram127_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21877296927682a5a28592a1a2717261823187212180 box17503_7_gram127_run32_eq (box17503_7_gram127_run40_eq)))))

def box17503_7_gram127 : Tree 11 := .close 43 0x21877296927682a5a28592a1a271726182318721218082407296427682a5619497a192a172a1a2714031321061a964a77296718397a187a174a192a14381a94142a021a091a891a471a4718387a184a174a140a1a081
private theorem box17503_7_gram127_checked : box17503_7_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram121_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram127_run (by decide +kernel)

def box17503_7_gram121 : Tree 11 := .split 12 0xa0414031438191a87483908387a184a193814381a0818031 1 10 (83614375205027) box17503_7_gram122 box17503_7_gram127
private theorem box17503_7_gram121_checked : box17503_7_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram119_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram121_run box17503_7_gram121_left_eq box17503_7_gram121_right_eq box17503_7_gram122_checked box17503_7_gram127_checked

def box17503_7_gram119 : Tree 11 := .split 1 0x84a1 1 8 (123978338667382) box17503_7_gram120 box17503_7_gram121
private theorem box17503_7_gram119_checked : box17503_7_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram118_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram119_run box17503_7_gram119_left_eq box17503_7_gram119_right_eq box17503_7_gram120_checked box17503_7_gram121_checked

private def box17503_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram118_right.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285))).map Grid.toRows)
private def box17503_7_gram128_run0 : Option (Grid 11) := box17503_7_gram128_run0Rows.map Grid.ofRows
private theorem box17503_7_gram128_run0_eq : (box17503_7_gram118_right.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285)) = box17503_7_gram128_run0 := by decide +kernel

private theorem box17503_7_gram128_run : box17503_7_gram118_right.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285) = box17503_7_gram128_run0 :=
  box17503_7_gram128_run0_eq

private def box17503_7_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram128_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram128_left : Option (Grid 11) := box17503_7_gram128_leftRows.map Grid.ofRows
private theorem box17503_7_gram128_left_eq : splitChild? row17503Orientation.signs box17503_7_gram128_run0 0 0 1 8 (123978338667382) false = box17503_7_gram128_left := by decide +kernel

private def box17503_7_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram128_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram128_right : Option (Grid 11) := box17503_7_gram128_rightRows.map Grid.ofRows
private theorem box17503_7_gram128_right_eq : splitChild? row17503Orientation.signs box17503_7_gram128_run0 0 0 1 8 (123978338667382) true = box17503_7_gram128_right := by decide +kernel

private def box17503_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram128_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a4a08282a0a2859184823184a03210a081a041218040818031))).map Grid.toRows)
private def box17503_7_gram129_run0 : Option (Grid 11) := box17503_7_gram129_run0Rows.map Grid.ofRows
private theorem box17503_7_gram129_run0_eq : (box17503_7_gram128_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a4a08282a0a2859184823184a03210a081a041218040818031)) = box17503_7_gram129_run0 := by decide +kernel

private def box17503_7_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram129_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a4a08282a0a2859184))).map Grid.toRows)
private def box17503_7_gram129_run8 : Option (Grid 11) := box17503_7_gram129_run8Rows.map Grid.ofRows
private theorem box17503_7_gram129_run8_eq : (box17503_7_gram129_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a4a08282a0a2859184)) = box17503_7_gram129_run8 := by decide +kernel

private def box17503_7_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram129_run8.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_7_gram129_run16 : Option (Grid 11) := box17503_7_gram129_run16Rows.map Grid.ofRows
private theorem box17503_7_gram129_run16_eq : (box17503_7_gram129_run8.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_7_gram129_run16 := by decide +kernel

private theorem box17503_7_gram129_run : box17503_7_gram128_left.bind (run row17503Orientation.signs 20 0x927697a192a172a121a0a980a28590a4a08282a0a2859184823184a03210a081a041218040818031) = box17503_7_gram129_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927697a192a172a121a0a980a28590a4a08282a0a2859184823184a03210a081a041218040818031 box17503_7_gram129_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a121a0a980a28590a4a08282a0a2859184 box17503_7_gram129_run8_eq (box17503_7_gram129_run16_eq))

def box17503_7_gram129 : Tree 11 := .close 20 0x927697a192a172a121a0a980a28590a4a08282a0a2859184823184a03210a081a041218040818031
private theorem box17503_7_gram129_checked : box17503_7_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram128_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram129_run (by decide +kernel)

private def box17503_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram128_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram130_run0 : Option (Grid 11) := box17503_7_gram130_run0Rows.map Grid.ofRows
private theorem box17503_7_gram130_run0_eq : (box17503_7_gram128_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram130_run0 := by decide +kernel

private theorem box17503_7_gram130_run : box17503_7_gram128_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram130_run0 :=
  box17503_7_gram130_run0_eq

private def box17503_7_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram130_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram130_left : Option (Grid 11) := box17503_7_gram130_leftRows.map Grid.ofRows
private theorem box17503_7_gram130_left_eq : splitChild? row17503Orientation.signs box17503_7_gram130_run0 0 0 1 10 (83614375205027) false = box17503_7_gram130_left := by decide +kernel

private def box17503_7_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram130_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram130_right : Option (Grid 11) := box17503_7_gram130_rightRows.map Grid.ofRows
private theorem box17503_7_gram130_right_eq : splitChild? row17503Orientation.signs box17503_7_gram130_run0 0 0 1 10 (83614375205027) true = box17503_7_gram130_right := by decide +kernel

private def box17503_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram130_left.bind (run row17503Orientation.signs 3 0xa38590839381))).map Grid.toRows)
private def box17503_7_gram131_run0 : Option (Grid 11) := box17503_7_gram131_run0Rows.map Grid.ofRows
private theorem box17503_7_gram131_run0_eq : (box17503_7_gram130_left.bind (run row17503Orientation.signs 3 0xa38590839381)) = box17503_7_gram131_run0 := by decide +kernel

private theorem box17503_7_gram131_run : box17503_7_gram130_left.bind (run row17503Orientation.signs 3 0xa38590839381) = box17503_7_gram131_run0 :=
  box17503_7_gram131_run0_eq

private def box17503_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram131_run0 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram131_left : Option (Grid 11) := box17503_7_gram131_leftRows.map Grid.ofRows
private theorem box17503_7_gram131_left_eq : splitChild? row17503Orientation.signs box17503_7_gram131_run0 0 0 8 10 (-159642561373887) false = box17503_7_gram131_left := by decide +kernel

private def box17503_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram131_run0 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram131_right : Option (Grid 11) := box17503_7_gram131_rightRows.map Grid.ofRows
private theorem box17503_7_gram131_right_eq : splitChild? row17503Orientation.signs box17503_7_gram131_run0 0 0 8 10 (-159642561373887) true = box17503_7_gram131_right := by decide +kernel

private def box17503_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram131_left.bind (run row17503Orientation.signs 6 0xa041403153a84381918484a1))).map Grid.toRows)
private def box17503_7_gram132_run0 : Option (Grid 11) := box17503_7_gram132_run0Rows.map Grid.ofRows
private theorem box17503_7_gram132_run0_eq : (box17503_7_gram131_left.bind (run row17503Orientation.signs 6 0xa041403153a84381918484a1)) = box17503_7_gram132_run0 := by decide +kernel

private theorem box17503_7_gram132_run : box17503_7_gram131_left.bind (run row17503Orientation.signs 6 0xa041403153a84381918484a1) = box17503_7_gram132_run0 :=
  box17503_7_gram132_run0_eq

private def box17503_7_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram132_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram132_left : Option (Grid 11) := box17503_7_gram132_leftRows.map Grid.ofRows
private theorem box17503_7_gram132_left_eq : splitChild? row17503Orientation.signs box17503_7_gram132_run0 0 0 1 8 (136258057965871) false = box17503_7_gram132_left := by decide +kernel

private def box17503_7_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram132_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram132_right : Option (Grid 11) := box17503_7_gram132_rightRows.map Grid.ofRows
private theorem box17503_7_gram132_right_eq : splitChild? row17503Orientation.signs box17503_7_gram132_run0 0 0 1 8 (136258057965871) true = box17503_7_gram132_right := by decide +kernel

private def box17503_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram132_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031))).map Grid.toRows)
private def box17503_7_gram133_run0 : Option (Grid 11) := box17503_7_gram133_run0Rows.map Grid.ofRows
private theorem box17503_7_gram133_run0_eq : (box17503_7_gram132_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031)) = box17503_7_gram133_run0 := by decide +kernel

private def box17503_7_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram133_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a9802180))).map Grid.toRows)
private def box17503_7_gram133_run8 : Option (Grid 11) := box17503_7_gram133_run8Rows.map Grid.ofRows
private theorem box17503_7_gram133_run8_eq : (box17503_7_gram133_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a9802180)) = box17503_7_gram133_run8 := by decide +kernel

private theorem box17503_7_gram133_run : box17503_7_gram132_left.bind (run row17503Orientation.signs 15 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031) = box17503_7_gram133_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031 box17503_7_gram133_run0_eq (box17503_7_gram133_run8_eq)

def box17503_7_gram133 : Tree 11 := .close 15 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a0818031
private theorem box17503_7_gram133_checked : box17503_7_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram132_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram133_run (by decide +kernel)

private def box17503_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram132_right.bind (run row17503Orientation.signs 8 0x832121808230321021a9927682a597a172a1a25121a0a980512051a850a8718387a190a1a981a0818031))).map Grid.toRows)
private def box17503_7_gram134_run0 : Option (Grid 11) := box17503_7_gram134_run0Rows.map Grid.ofRows
private theorem box17503_7_gram134_run0_eq : (box17503_7_gram132_right.bind (run row17503Orientation.signs 8 0x832121808230321021a9927682a597a172a1a25121a0a980512051a850a8718387a190a1a981a0818031)) = box17503_7_gram134_run0 := by decide +kernel

private def box17503_7_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram134_run0.bind (run row17503Orientation.signs 8 0x832121808230321021a9927682a597a172a1a25121a0a9805120))).map Grid.toRows)
private def box17503_7_gram134_run8 : Option (Grid 11) := box17503_7_gram134_run8Rows.map Grid.ofRows
private theorem box17503_7_gram134_run8_eq : (box17503_7_gram134_run0.bind (run row17503Orientation.signs 8 0x832121808230321021a9927682a597a172a1a25121a0a9805120)) = box17503_7_gram134_run8 := by decide +kernel

private def box17503_7_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram134_run8.bind (run row17503Orientation.signs 5 0x832121808230321021a9))).map Grid.toRows)
private def box17503_7_gram134_run16 : Option (Grid 11) := box17503_7_gram134_run16Rows.map Grid.ofRows
private theorem box17503_7_gram134_run16_eq : (box17503_7_gram134_run8.bind (run row17503Orientation.signs 5 0x832121808230321021a9)) = box17503_7_gram134_run16 := by decide +kernel

private theorem box17503_7_gram134_run : box17503_7_gram132_right.bind (run row17503Orientation.signs 21 0x832121808230321021a9927682a597a172a1a25121a0a980512051a850a8718387a190a1a981a0818031) = box17503_7_gram134_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x832121808230321021a9927682a597a172a1a25121a0a980512051a850a8718387a190a1a981a0818031 box17503_7_gram134_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x832121808230321021a9927682a597a172a1a25121a0a9805120 box17503_7_gram134_run8_eq (box17503_7_gram134_run16_eq))

def box17503_7_gram134 : Tree 11 := .close 21 0x832121808230321021a9927682a597a172a1a25121a0a980512051a850a8718387a190a1a981a0818031
private theorem box17503_7_gram134_checked : box17503_7_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram132_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram134_run (by decide +kernel)

def box17503_7_gram132 : Tree 11 := .split 6 0xa041403153a84381918484a1 1 8 (136258057965871) box17503_7_gram133 box17503_7_gram134
private theorem box17503_7_gram132_checked : box17503_7_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram131_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram132_run box17503_7_gram132_left_eq box17503_7_gram132_right_eq box17503_7_gram133_checked box17503_7_gram134_checked

private def box17503_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram131_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381))).map Grid.toRows)
private def box17503_7_gram135_run0 : Option (Grid 11) := box17503_7_gram135_run0Rows.map Grid.ofRows
private theorem box17503_7_gram135_run0_eq : (box17503_7_gram131_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381)) = box17503_7_gram135_run0 := by decide +kernel

private def box17503_7_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram135_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a85183))).map Grid.toRows)
private def box17503_7_gram135_run8 : Option (Grid 11) := box17503_7_gram135_run8Rows.map Grid.ofRows
private theorem box17503_7_gram135_run8_eq : (box17503_7_gram135_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a85183)) = box17503_7_gram135_run8 := by decide +kernel

private def box17503_7_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram135_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0))).map Grid.toRows)
private def box17503_7_gram135_run16 : Option (Grid 11) := box17503_7_gram135_run16Rows.map Grid.ofRows
private theorem box17503_7_gram135_run16_eq : (box17503_7_gram135_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285725182a021a0)) = box17503_7_gram135_run16 := by decide +kernel

private def box17503_7_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram135_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_7_gram135_run24 : Option (Grid 11) := box17503_7_gram135_run24Rows.map Grid.ofRows
private theorem box17503_7_gram135_run24_eq : (box17503_7_gram135_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_7_gram135_run24 := by decide +kernel

private theorem box17503_7_gram135_run : box17503_7_gram131_right.bind (run row17503Orientation.signs 25 0x312021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381) = box17503_7_gram135_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381 box17503_7_gram135_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a85183 box17503_7_gram135_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a932a8927682a5a285725182a021a0 box17503_7_gram135_run16_eq (box17503_7_gram135_run24_eq)))

def box17503_7_gram135 : Tree 11 := .close 25 0x312021a932a8927682a5a285725182a021a0a25121a097a175a1a251a98051a8518390839381a081a03153a8918484a1a381
private theorem box17503_7_gram135_checked : box17503_7_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram131_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram135_run (by decide +kernel)

def box17503_7_gram131 : Tree 11 := .split 3 0xa38590839381 8 10 (-159642561373887) box17503_7_gram132 box17503_7_gram135
private theorem box17503_7_gram131_checked : box17503_7_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram130_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram131_run box17503_7_gram131_left_eq box17503_7_gram131_right_eq box17503_7_gram132_checked box17503_7_gram135_checked

private def box17503_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram130_right.bind (run row17503Orientation.signs 6 0x90839381438191a4918484a1))).map Grid.toRows)
private def box17503_7_gram136_run0 : Option (Grid 11) := box17503_7_gram136_run0Rows.map Grid.ofRows
private theorem box17503_7_gram136_run0_eq : (box17503_7_gram130_right.bind (run row17503Orientation.signs 6 0x90839381438191a4918484a1)) = box17503_7_gram136_run0 := by decide +kernel

private theorem box17503_7_gram136_run : box17503_7_gram130_right.bind (run row17503Orientation.signs 6 0x90839381438191a4918484a1) = box17503_7_gram136_run0 :=
  box17503_7_gram136_run0_eq

private def box17503_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram136_run0 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram136_left : Option (Grid 11) := box17503_7_gram136_leftRows.map Grid.ofRows
private theorem box17503_7_gram136_left_eq : splitChild? row17503Orientation.signs box17503_7_gram136_run0 0 0 8 10 (-159642561373887) false = box17503_7_gram136_left := by decide +kernel

private def box17503_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram136_run0 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram136_right : Option (Grid 11) := box17503_7_gram136_rightRows.map Grid.ofRows
private theorem box17503_7_gram136_right_eq : splitChild? row17503Orientation.signs box17503_7_gram136_run0 0 0 8 10 (-159642561373887) true = box17503_7_gram136_right := by decide +kernel

private def box17503_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram136_left.bind (run row17503Orientation.signs 8 0x54a1518353a8a38553a864a7a38574a1a37153a8a385718387a190a1a371a041403153a871a474a1438191a851a8748387a184a1a981a081))).map Grid.toRows)
private def box17503_7_gram137_run0 : Option (Grid 11) := box17503_7_gram137_run0Rows.map Grid.ofRows
private theorem box17503_7_gram137_run0_eq : (box17503_7_gram136_left.bind (run row17503Orientation.signs 8 0x54a1518353a8a38553a864a7a38574a1a37153a8a385718387a190a1a371a041403153a871a474a1438191a851a8748387a184a1a981a081)) = box17503_7_gram137_run0 := by decide +kernel

private def box17503_7_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram137_run0.bind (run row17503Orientation.signs 8 0x54a1518353a8a38553a864a7a38574a1a37153a8a385718387a190a1a371a041403153a871a474a1))).map Grid.toRows)
private def box17503_7_gram137_run8 : Option (Grid 11) := box17503_7_gram137_run8Rows.map Grid.ofRows
private theorem box17503_7_gram137_run8_eq : (box17503_7_gram137_run0.bind (run row17503Orientation.signs 8 0x54a1518353a8a38553a864a7a38574a1a37153a8a385718387a190a1a371a041403153a871a474a1)) = box17503_7_gram137_run8 := by decide +kernel

private def box17503_7_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram137_run8.bind (run row17503Orientation.signs 8 0x54a1518353a8a38553a864a7a38574a1a37153a8a3857183))).map Grid.toRows)
private def box17503_7_gram137_run16 : Option (Grid 11) := box17503_7_gram137_run16Rows.map Grid.ofRows
private theorem box17503_7_gram137_run16_eq : (box17503_7_gram137_run8.bind (run row17503Orientation.signs 8 0x54a1518353a8a38553a864a7a38574a1a37153a8a3857183)) = box17503_7_gram137_run16 := by decide +kernel

private def box17503_7_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram137_run16.bind (run row17503Orientation.signs 4 0x54a1518353a8a385))).map Grid.toRows)
private def box17503_7_gram137_run24 : Option (Grid 11) := box17503_7_gram137_run24Rows.map Grid.ofRows
private theorem box17503_7_gram137_run24_eq : (box17503_7_gram137_run16.bind (run row17503Orientation.signs 4 0x54a1518353a8a385)) = box17503_7_gram137_run24 := by decide +kernel

private theorem box17503_7_gram137_run : box17503_7_gram136_left.bind (run row17503Orientation.signs 28 0x54a1518353a8a38553a864a7a38574a1a37153a8a385718387a190a1a371a041403153a871a474a1438191a851a8748387a184a1a981a081) = box17503_7_gram137_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x54a1518353a8a38553a864a7a38574a1a37153a8a385718387a190a1a371a041403153a871a474a1438191a851a8748387a184a1a981a081 box17503_7_gram137_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x54a1518353a8a38553a864a7a38574a1a37153a8a385718387a190a1a371a041403153a871a474a1 box17503_7_gram137_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x54a1518353a8a38553a864a7a38574a1a37153a8a3857183 box17503_7_gram137_run16_eq (box17503_7_gram137_run24_eq)))

private def box17503_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram137_run24 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram137_left : Option (Grid 11) := box17503_7_gram137_leftRows.map Grid.ofRows
private theorem box17503_7_gram137_left_eq : splitChild? row17503Orientation.signs box17503_7_gram137_run24 0 0 1 8 (136258057965871) false = box17503_7_gram137_left := by decide +kernel

private def box17503_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram137_run24 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram137_right : Option (Grid 11) := box17503_7_gram137_rightRows.map Grid.ofRows
private theorem box17503_7_gram137_right_eq : splitChild? row17503Orientation.signs box17503_7_gram137_run24 0 0 1 8 (136258057965871) true = box17503_7_gram137_right := by decide +kernel

private def box17503_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram137_left.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a0814081a251425121a0a98053a851a871835183a08387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_7_gram138_run0 : Option (Grid 11) := box17503_7_gram138_run0Rows.map Grid.ofRows
private theorem box17503_7_gram138_run0_eq : (box17503_7_gram137_left.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a0814081a251425121a0a98053a851a871835183a08387a184a1a381a08190818031)) = box17503_7_gram138_run0 := by decide +kernel

private def box17503_7_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram138_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a0814081a251425121a0a98053a851a87183))).map Grid.toRows)
private def box17503_7_gram138_run8 : Option (Grid 11) := box17503_7_gram138_run8Rows.map Grid.ofRows
private theorem box17503_7_gram138_run8_eq : (box17503_7_gram138_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a0814081a251425121a0a98053a851a87183)) = box17503_7_gram138_run8 := by decide +kernel

private def box17503_7_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram138_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a081))).map Grid.toRows)
private def box17503_7_gram138_run16 : Option (Grid 11) := box17503_7_gram138_run16Rows.map Grid.ofRows
private theorem box17503_7_gram138_run16_eq : (box17503_7_gram138_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a081)) = box17503_7_gram138_run16 := by decide +kernel

private def box17503_7_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram138_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a1))).map Grid.toRows)
private def box17503_7_gram138_run24 : Option (Grid 11) := box17503_7_gram138_run24Rows.map Grid.ofRows
private theorem box17503_7_gram138_run24_eq : (box17503_7_gram138_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a1)) = box17503_7_gram138_run24 := by decide +kernel

private def box17503_7_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram138_run24.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a980))).map Grid.toRows)
private def box17503_7_gram138_run32 : Option (Grid 11) := box17503_7_gram138_run32Rows.map Grid.ofRows
private theorem box17503_7_gram138_run32_eq : (box17503_7_gram138_run24.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637292a13281a271a25172518721a980)) = box17503_7_gram138_run32 := by decide +kernel

private def box17503_7_gram138_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram138_run32.bind (run row17503Orientation.signs 6 0x217661947183645391a26592))).map Grid.toRows)
private def box17503_7_gram138_run40 : Option (Grid 11) := box17503_7_gram138_run40Rows.map Grid.ofRows
private theorem box17503_7_gram138_run40_eq : (box17503_7_gram138_run32.bind (run row17503Orientation.signs 6 0x217661947183645391a26592)) = box17503_7_gram138_run40 := by decide +kernel

private theorem box17503_7_gram138_run : box17503_7_gram137_left.bind (run row17503Orientation.signs 46 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a0814081a251425121a0a98053a851a871835183a08387a184a1a381a08190818031) = box17503_7_gram138_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a0814081a251425121a0a98053a851a871835183a08387a184a1a381a08190818031 box17503_7_gram138_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a0814081a251425121a0a98053a851a87183 box17503_7_gram138_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a081 box17503_7_gram138_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a1 box17503_7_gram138_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x217661947183645391a26592637292a13281a271a25172518721a980 box17503_7_gram138_run32_eq (box17503_7_gram138_run40_eq)))))

def box17503_7_gram138 : Tree 11 := .close 46 0x217661947183645391a26592637292a13281a271a25172518721a98021808240321072964296927682a597a195a175a154a192a172a140a14381a0814081a251425121a0a98053a851a871835183a08387a184a1a381a08190818031
private theorem box17503_7_gram138_checked : box17503_7_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram137_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram138_run (by decide +kernel)

private def box17503_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram137_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321097a121a091a8718387a1a981a0818031))).map Grid.toRows)
private def box17503_7_gram139_run0 : Option (Grid 11) := box17503_7_gram139_run0Rows.map Grid.ofRows
private theorem box17503_7_gram139_run0_eq : (box17503_7_gram137_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321097a121a091a8718387a1a981a0818031)) = box17503_7_gram139_run0 := by decide +kernel

private def box17503_7_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram139_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1823121803210))).map Grid.toRows)
private def box17503_7_gram139_run8 : Option (Grid 11) := box17503_7_gram139_run8Rows.map Grid.ofRows
private theorem box17503_7_gram139_run8_eq : (box17503_7_gram139_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1823121803210)) = box17503_7_gram139_run8 := by decide +kernel

private theorem box17503_7_gram139_run : box17503_7_gram137_right.bind (run row17503Orientation.signs 15 0x21a77296a28592a182312180321097a121a091a8718387a1a981a0818031) = box17503_7_gram139_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a182312180321097a121a091a8718387a1a981a0818031 box17503_7_gram139_run0_eq (box17503_7_gram139_run8_eq)

def box17503_7_gram139 : Tree 11 := .close 15 0x21a77296a28592a182312180321097a121a091a8718387a1a981a0818031
private theorem box17503_7_gram139_checked : box17503_7_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram137_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram139_run (by decide +kernel)

def box17503_7_gram137 : Tree 11 := .split 28 0x54a1518353a8a38553a864a7a38574a1a37153a8a385718387a190a1a371a041403153a871a474a1438191a851a8748387a184a1a981a081 1 8 (136258057965871) box17503_7_gram138 box17503_7_gram139
private theorem box17503_7_gram137_checked : box17503_7_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram136_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram137_run box17503_7_gram137_left_eq box17503_7_gram137_right_eq box17503_7_gram138_checked box17503_7_gram139_checked

private def box17503_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram136_right.bind (run row17503Orientation.signs 4 0xa04153a8408184a1))).map Grid.toRows)
private def box17503_7_gram140_run0 : Option (Grid 11) := box17503_7_gram140_run0Rows.map Grid.ofRows
private theorem box17503_7_gram140_run0_eq : (box17503_7_gram136_right.bind (run row17503Orientation.signs 4 0xa04153a8408184a1)) = box17503_7_gram140_run0 := by decide +kernel

private theorem box17503_7_gram140_run : box17503_7_gram136_right.bind (run row17503Orientation.signs 4 0xa04153a8408184a1) = box17503_7_gram140_run0 :=
  box17503_7_gram140_run0_eq

private def box17503_7_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram140_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram140_left : Option (Grid 11) := box17503_7_gram140_leftRows.map Grid.ofRows
private theorem box17503_7_gram140_left_eq : splitChild? row17503Orientation.signs box17503_7_gram140_run0 0 0 1 8 (136258057965871) false = box17503_7_gram140_left := by decide +kernel

private def box17503_7_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram140_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram140_right : Option (Grid 11) := box17503_7_gram140_rightRows.map Grid.ofRows
private theorem box17503_7_gram140_right_eq : splitChild? row17503Orientation.signs box17503_7_gram140_run0 0 0 1 8 (136258057965871) true = box17503_7_gram140_right := by decide +kernel

private def box17503_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram140_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184518384a1a0818031))).map Grid.toRows)
private def box17503_7_gram141_run0 : Option (Grid 11) := box17503_7_gram141_run0Rows.map Grid.ofRows
private theorem box17503_7_gram141_run0_eq : (box17503_7_gram140_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184518384a1a0818031)) = box17503_7_gram141_run0 := by decide +kernel

private def box17503_7_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram141_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180))).map Grid.toRows)
private def box17503_7_gram141_run8 : Option (Grid 11) := box17503_7_gram141_run8Rows.map Grid.ofRows
private theorem box17503_7_gram141_run8_eq : (box17503_7_gram141_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180)) = box17503_7_gram141_run8 := by decide +kernel

private def box17503_7_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram141_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_7_gram141_run16 : Option (Grid 11) := box17503_7_gram141_run16Rows.map Grid.ofRows
private theorem box17503_7_gram141_run16_eq : (box17503_7_gram141_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_7_gram141_run16 := by decide +kernel

private theorem box17503_7_gram141_run : box17503_7_gram140_left.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184518384a1a0818031) = box17503_7_gram141_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184518384a1a0818031 box17503_7_gram141_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a1a25182a0a9802180 box17503_7_gram141_run8_eq (box17503_7_gram141_run16_eq))

def box17503_7_gram141 : Tree 11 := .close 17 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184518384a1a0818031
private theorem box17503_7_gram141_checked : box17503_7_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram140_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram141_run (by decide +kernel)

private def box17503_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram140_right.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a021a0a980512053a891a851a850a887a3718387a184a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram142_run0 : Option (Grid 11) := box17503_7_gram142_run0Rows.map Grid.ofRows
private theorem box17503_7_gram142_run0_eq : (box17503_7_gram140_right.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a021a0a980512053a891a851a850a887a3718387a184a190a1a981a381a0818031)) = box17503_7_gram142_run0 := by decide +kernel

private def box17503_7_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram142_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a021a0a980512053a891a851a850a887a3))).map Grid.toRows)
private def box17503_7_gram142_run8 : Option (Grid 11) := box17503_7_gram142_run8Rows.map Grid.ofRows
private theorem box17503_7_gram142_run8_eq : (box17503_7_gram142_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a021a0a980512053a891a851a850a887a3)) = box17503_7_gram142_run8 := by decide +kernel

private def box17503_7_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram142_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a0))).map Grid.toRows)
private def box17503_7_gram142_run16 : Option (Grid 11) := box17503_7_gram142_run16Rows.map Grid.ofRows
private theorem box17503_7_gram142_run16_eq : (box17503_7_gram142_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a0)) = box17503_7_gram142_run16 := by decide +kernel

private def box17503_7_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram142_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183))).map Grid.toRows)
private def box17503_7_gram142_run24 : Option (Grid 11) := box17503_7_gram142_run24Rows.map Grid.ofRows
private theorem box17503_7_gram142_run24_eq : (box17503_7_gram142_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183)) = box17503_7_gram142_run24 := by decide +kernel

private def box17503_7_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram142_run24.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a187212130))).map Grid.toRows)
private def box17503_7_gram142_run32 : Option (Grid 11) := box17503_7_gram142_run32Rows.map Grid.ofRows
private theorem box17503_7_gram142_run32_eq : (box17503_7_gram142_run24.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a154a192a172a187212130)) = box17503_7_gram142_run32 := by decide +kernel

private def box17503_7_gram142_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram142_run32.bind (run row17503Orientation.signs 5 0x217661947183645391a2))).map Grid.toRows)
private def box17503_7_gram142_run40 : Option (Grid 11) := box17503_7_gram142_run40Rows.map Grid.ofRows
private theorem box17503_7_gram142_run40_eq : (box17503_7_gram142_run32.bind (run row17503Orientation.signs 5 0x217661947183645391a2)) = box17503_7_gram142_run40 := by decide +kernel

private theorem box17503_7_gram142_run : box17503_7_gram140_right.bind (run row17503Orientation.signs 45 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a021a0a980512053a891a851a850a887a3718387a184a190a1a981a381a0818031) = box17503_7_gram142_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a021a0a980512053a891a851a850a887a3718387a184a190a1a981a381a0818031 box17503_7_gram142_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a021a0a980512053a891a851a850a887a3 box17503_7_gram142_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a0 box17503_7_gram142_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183 box17503_7_gram142_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x217661947183645391a26592637287a154a192a172a187212130 box17503_7_gram142_run32_eq (box17503_7_gram142_run40_eq)))))

def box17503_7_gram142 : Tree 11 := .close 45 0x217661947183645391a26592637287a154a192a172a1872121306120321032a851a8729682a5a2857183954397a154a192a193814381a25182a021a0a980512053a891a851a850a887a3718387a184a190a1a981a381a0818031
private theorem box17503_7_gram142_checked : box17503_7_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram140_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram142_run (by decide +kernel)

def box17503_7_gram140 : Tree 11 := .split 4 0xa04153a8408184a1 1 8 (136258057965871) box17503_7_gram141 box17503_7_gram142
private theorem box17503_7_gram140_checked : box17503_7_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram136_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram140_run box17503_7_gram140_left_eq box17503_7_gram140_right_eq box17503_7_gram141_checked box17503_7_gram142_checked

def box17503_7_gram136 : Tree 11 := .split 6 0x90839381438191a4918484a1 8 10 (-159642561373887) box17503_7_gram137 box17503_7_gram140
private theorem box17503_7_gram136_checked : box17503_7_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram130_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram136_run box17503_7_gram136_left_eq box17503_7_gram136_right_eq box17503_7_gram137_checked box17503_7_gram140_checked

def box17503_7_gram130 : Tree 11 := .split 1 0x8031 1 10 (83614375205027) box17503_7_gram131 box17503_7_gram136
private theorem box17503_7_gram130_checked : box17503_7_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram128_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram130_run box17503_7_gram130_left_eq box17503_7_gram130_right_eq box17503_7_gram131_checked box17503_7_gram136_checked

def box17503_7_gram128 : Tree 11 := .split 5 0xa28582a5a28582a5a285 1 8 (123978338667382) box17503_7_gram129 box17503_7_gram130
private theorem box17503_7_gram128_checked : box17503_7_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram118_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram128_run box17503_7_gram128_left_eq box17503_7_gram128_right_eq box17503_7_gram129_checked box17503_7_gram130_checked

def box17503_7_gram118 : Tree 11 := .split 1 0x84a1 8 10 (-172313925735363) box17503_7_gram119 box17503_7_gram128
private theorem box17503_7_gram118_checked : box17503_7_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram98_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram118_run box17503_7_gram118_left_eq box17503_7_gram118_right_eq box17503_7_gram119_checked box17503_7_gram128_checked

def box17503_7_gram98 : Tree 11 := .split 0 0x0 1 10 (70943010843551) box17503_7_gram99 box17503_7_gram118
theorem box17503_7_gram98_checked : box17503_7_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram97_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram98_run box17503_7_gram98_left_eq box17503_7_gram98_right_eq box17503_7_gram99_checked box17503_7_gram118_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
