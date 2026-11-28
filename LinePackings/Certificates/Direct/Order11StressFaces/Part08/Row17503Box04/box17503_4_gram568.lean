module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram568_run : box17503_4_gram540_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram540_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram540_right

private def box17503_4_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram540_right 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram568_left : Option (Grid 11) := box17503_4_gram568_leftRows.map Grid.ofRows
private theorem box17503_4_gram568_left_eq : splitChild? row17503Orientation.signs box17503_4_gram540_right 0 0 1 10 (119471492268051) false = box17503_4_gram568_left := by decide +kernel

private def box17503_4_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram540_right 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram568_right : Option (Grid 11) := box17503_4_gram568_rightRows.map Grid.ofRows
private theorem box17503_4_gram568_right_eq : splitChild? row17503Orientation.signs box17503_4_gram540_right 0 0 1 10 (119471492268051) true = box17503_4_gram568_right := by decide +kernel

private theorem box17503_4_gram569_run : box17503_4_gram568_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram568_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram568_left

private def box17503_4_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram568_left 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram569_left : Option (Grid 11) := box17503_4_gram569_leftRows.map Grid.ofRows
private theorem box17503_4_gram569_left_eq : splitChild? row17503Orientation.signs box17503_4_gram568_left 0 0 1 8 (171556306646228) false = box17503_4_gram569_left := by decide +kernel

private def box17503_4_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram568_left 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram569_right : Option (Grid 11) := box17503_4_gram569_rightRows.map Grid.ofRows
private theorem box17503_4_gram569_right_eq : splitChild? row17503Orientation.signs box17503_4_gram568_left 0 0 1 8 (171556306646228) true = box17503_4_gram569_right := by decide +kernel

private def box17503_4_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram569_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram570_run0 : Option (Grid 11) := box17503_4_gram570_run0Rows.map Grid.ofRows
private theorem box17503_4_gram570_run0_eq : (box17503_4_gram569_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram570_run0 := by decide +kernel

private theorem box17503_4_gram570_run : box17503_4_gram569_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram570_run0 :=
  box17503_4_gram570_run0_eq

private def box17503_4_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram570_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram570_left : Option (Grid 11) := box17503_4_gram570_leftRows.map Grid.ofRows
private theorem box17503_4_gram570_left_eq : splitChild? row17503Orientation.signs box17503_4_gram570_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram570_left := by decide +kernel

private def box17503_4_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram570_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram570_right : Option (Grid 11) := box17503_4_gram570_rightRows.map Grid.ofRows
private theorem box17503_4_gram570_right_eq : splitChild? row17503Orientation.signs box17503_4_gram570_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram570_right := by decide +kernel

private def box17503_4_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram570_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_4_gram571_run0 : Option (Grid 11) := box17503_4_gram571_run0Rows.map Grid.ofRows
private theorem box17503_4_gram571_run0_eq : (box17503_4_gram570_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_4_gram571_run0 := by decide +kernel

private theorem box17503_4_gram571_run : box17503_4_gram570_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_4_gram571_run0 :=
  box17503_4_gram571_run0_eq

private def box17503_4_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram571_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram571_left : Option (Grid 11) := box17503_4_gram571_leftRows.map Grid.ofRows
private theorem box17503_4_gram571_left_eq : splitChild? row17503Orientation.signs box17503_4_gram571_run0 0 0 1 10 (106655564436005) false = box17503_4_gram571_left := by decide +kernel

private def box17503_4_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram571_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram571_right : Option (Grid 11) := box17503_4_gram571_rightRows.map Grid.ofRows
private theorem box17503_4_gram571_right_eq : splitChild? row17503Orientation.signs box17503_4_gram571_run0 0 0 1 10 (106655564436005) true = box17503_4_gram571_right := by decide +kernel

private def box17503_4_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram571_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_4_gram572_run0 : Option (Grid 11) := box17503_4_gram572_run0Rows.map Grid.ofRows
private theorem box17503_4_gram572_run0_eq : (box17503_4_gram571_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_4_gram572_run0 := by decide +kernel

private theorem box17503_4_gram572_run : box17503_4_gram571_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_4_gram572_run0 :=
  box17503_4_gram572_run0_eq

private def box17503_4_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram572_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram572_left : Option (Grid 11) := box17503_4_gram572_leftRows.map Grid.ofRows
private theorem box17503_4_gram572_left_eq : splitChild? row17503Orientation.signs box17503_4_gram572_run0 0 0 1 8 (159150930339178) false = box17503_4_gram572_left := by decide +kernel

private def box17503_4_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram572_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram572_right : Option (Grid 11) := box17503_4_gram572_rightRows.map Grid.ofRows
private theorem box17503_4_gram572_right_eq : splitChild? row17503Orientation.signs box17503_4_gram572_run0 0 0 1 8 (159150930339178) true = box17503_4_gram572_right := by decide +kernel

private def box17503_4_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram572_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a597a192a172a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_4_gram573_run0 : Option (Grid 11) := box17503_4_gram573_run0Rows.map Grid.ofRows
private theorem box17503_4_gram573_run0_eq : (box17503_4_gram572_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a597a192a172a1a981a251215051a850a8918484a1a0818031)) = box17503_4_gram573_run0 := by decide +kernel

private def box17503_4_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram573_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a597a192a172a1a981))).map Grid.toRows)
private def box17503_4_gram573_run8 : Option (Grid 11) := box17503_4_gram573_run8Rows.map Grid.ofRows
private theorem box17503_4_gram573_run8_eq : (box17503_4_gram573_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a597a192a172a1a981)) = box17503_4_gram573_run8 := by decide +kernel

private def box17503_4_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram573_run8.bind (run row17503Orientation.signs 2 0x219882a7))).map Grid.toRows)
private def box17503_4_gram573_run16 : Option (Grid 11) := box17503_4_gram573_run16Rows.map Grid.ofRows
private theorem box17503_4_gram573_run16_eq : (box17503_4_gram573_run8.bind (run row17503Orientation.signs 2 0x219882a7)) = box17503_4_gram573_run16 := by decide +kernel

private theorem box17503_4_gram573_run : box17503_4_gram572_left.bind (run row17503Orientation.signs 18 0x219882a721a77296927682a597a192a172a1a981a251215051a850a8918484a1a0818031) = box17503_4_gram573_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x219882a721a77296927682a597a192a172a1a981a251215051a850a8918484a1a0818031 box17503_4_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x219882a721a77296927682a597a192a172a1a981 box17503_4_gram573_run8_eq (box17503_4_gram573_run16_eq))

def box17503_4_gram573 : Tree 11 := .close 18 0x219882a721a77296927682a597a192a172a1a981a251215051a850a8918484a1a0818031
private theorem box17503_4_gram573_checked : box17503_4_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram572_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram573_run (by decide +kernel)

private def box17503_4_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram572_right.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251a941215075a853a891a851a850a890a4918487a387a184a140a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram574_run0 : Option (Grid 11) := box17503_4_gram574_run0Rows.map Grid.ofRows
private theorem box17503_4_gram574_run0_eq : (box17503_4_gram572_right.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251a941215075a853a891a851a850a890a4918487a387a184a140a1a381a0818031)) = box17503_4_gram574_run0 := by decide +kernel

private def box17503_4_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram574_run0.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251a941215075a853a891a851a850a890a4))).map Grid.toRows)
private def box17503_4_gram574_run8 : Option (Grid 11) := box17503_4_gram574_run8Rows.map Grid.ofRows
private theorem box17503_4_gram574_run8_eq : (box17503_4_gram574_run0.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251a941215075a853a891a851a850a890a4)) = box17503_4_gram574_run8 := by decide +kernel

private def box17503_4_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram574_run8.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251))).map Grid.toRows)
private def box17503_4_gram574_run16 : Option (Grid 11) := box17503_4_gram574_run16Rows.map Grid.ofRows
private theorem box17503_4_gram574_run16_eq : (box17503_4_gram574_run8.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251)) = box17503_4_gram574_run16 := by decide +kernel

private def box17503_4_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram574_run16.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a1))).map Grid.toRows)
private def box17503_4_gram574_run24 : Option (Grid 11) := box17503_4_gram574_run24Rows.map Grid.ofRows
private theorem box17503_4_gram574_run24_eq : (box17503_4_gram574_run16.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a1)) = box17503_4_gram574_run24 := by decide +kernel

private def box17503_4_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram574_run24.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a87296))).map Grid.toRows)
private def box17503_4_gram574_run32 : Option (Grid 11) := box17503_4_gram574_run32Rows.map Grid.ofRows
private theorem box17503_4_gram574_run32_eq : (box17503_4_gram574_run24.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1978193817081a2517251873121a091a87296)) = box17503_4_gram574_run32 := by decide +kernel

private def box17503_4_gram574_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram574_run32.bind (run row17503Orientation.signs 7 0x709390a270929762905292a19781))).map Grid.toRows)
private def box17503_4_gram574_run40 : Option (Grid 11) := box17503_4_gram574_run40Rows.map Grid.ofRows
private theorem box17503_4_gram574_run40_eq : (box17503_4_gram574_run32.bind (run row17503Orientation.signs 7 0x709390a270929762905292a19781)) = box17503_4_gram574_run40 := by decide +kernel

private theorem box17503_4_gram574_run : box17503_4_gram572_right.bind (run row17503Orientation.signs 47 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251a941215075a853a891a851a850a890a4918487a387a184a140a1a381a0818031) = box17503_4_gram574_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251a941215075a853a891a851a850a890a4918487a387a184a140a1a381a0818031 box17503_4_gram574_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251a941215075a853a891a851a850a890a4 box17503_4_gram574_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251 box17503_4_gram574_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a1 box17503_4_gram574_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x709390a270929762905292a1978193817081a2517251873121a091a87296 box17503_4_gram574_run32_eq (box17503_4_gram574_run40_eq)))))

def box17503_4_gram574 : Tree 11 := .close 47 0x709390a270929762905292a1978193817081a2517251873121a091a872969276a98571a49084954397a187a175a154a192a190a1748193814381a2517251a941215075a853a891a851a850a890a4918487a387a184a140a1a381a0818031
private theorem box17503_4_gram574_checked : box17503_4_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram572_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram574_run (by decide +kernel)

def box17503_4_gram572 : Tree 11 := .split 2 0xa083a381 1 8 (159150930339178) box17503_4_gram573 box17503_4_gram574
private theorem box17503_4_gram572_checked : box17503_4_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram571_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram572_run box17503_4_gram572_left_eq box17503_4_gram572_right_eq box17503_4_gram573_checked box17503_4_gram574_checked

private def box17503_4_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram571_right.bind (run row17503Orientation.signs 6 0x90319381a94191a891a451a4))).map Grid.toRows)
private def box17503_4_gram575_run0 : Option (Grid 11) := box17503_4_gram575_run0Rows.map Grid.ofRows
private theorem box17503_4_gram575_run0_eq : (box17503_4_gram571_right.bind (run row17503Orientation.signs 6 0x90319381a94191a891a451a4)) = box17503_4_gram575_run0 := by decide +kernel

private theorem box17503_4_gram575_run : box17503_4_gram571_right.bind (run row17503Orientation.signs 6 0x90319381a94191a891a451a4) = box17503_4_gram575_run0 :=
  box17503_4_gram575_run0_eq

private def box17503_4_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram575_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram575_left : Option (Grid 11) := box17503_4_gram575_leftRows.map Grid.ofRows
private theorem box17503_4_gram575_left_eq : splitChild? row17503Orientation.signs box17503_4_gram575_run0 0 0 1 8 (159150930339178) false = box17503_4_gram575_left := by decide +kernel

private def box17503_4_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram575_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram575_right : Option (Grid 11) := box17503_4_gram575_rightRows.map Grid.ofRows
private theorem box17503_4_gram575_right_eq : splitChild? row17503Orientation.signs box17503_4_gram575_run0 0 0 1 8 (159150930339178) true = box17503_4_gram575_right := by decide +kernel

private def box17503_4_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram575_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a09276a285a943954397a154a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram576_run0 : Option (Grid 11) := box17503_4_gram576_run0Rows.map Grid.ofRows
private theorem box17503_4_gram576_run0_eq : (box17503_4_gram575_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a09276a285a943954397a154a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a381a0818031)) = box17503_4_gram576_run0 := by decide +kernel

private def box17503_4_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram576_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a09276a285a943954397a154a193814381725182a0a980215075a851a850a891849084))).map Grid.toRows)
private def box17503_4_gram576_run8 : Option (Grid 11) := box17503_4_gram576_run8Rows.map Grid.ofRows
private theorem box17503_4_gram576_run8_eq : (box17503_4_gram576_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a09276a285a943954397a154a193814381725182a0a980215075a851a850a891849084)) = box17503_4_gram576_run8 := by decide +kernel

private def box17503_4_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram576_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a09276a285a943954397a154a1938143817251))).map Grid.toRows)
private def box17503_4_gram576_run16 : Option (Grid 11) := box17503_4_gram576_run16Rows.map Grid.ofRows
private theorem box17503_4_gram576_run16_eq : (box17503_4_gram576_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a09276a285a943954397a154a1938143817251)) = box17503_4_gram576_run16 := by decide +kernel

private def box17503_4_gram576_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram576_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25121a09276))).map Grid.toRows)
private def box17503_4_gram576_run24 : Option (Grid 11) := box17503_4_gram576_run24Rows.map Grid.ofRows
private theorem box17503_4_gram576_run24_eq : (box17503_4_gram576_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25121a09276)) = box17503_4_gram576_run24 := by decide +kernel

private theorem box17503_4_gram576_run : box17503_4_gram575_left.bind (run row17503Orientation.signs 31 0x809490a2905292a1a25121a09276a285a943954397a154a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a381a0818031) = box17503_4_gram576_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809490a2905292a1a25121a09276a285a943954397a154a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a381a0818031 box17503_4_gram576_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a25121a09276a285a943954397a154a193814381725182a0a980215075a851a850a891849084 box17503_4_gram576_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a25121a09276a285a943954397a154a1938143817251 box17503_4_gram576_run16_eq (box17503_4_gram576_run24_eq)))

def box17503_4_gram576 : Tree 11 := .close 31 0x809490a2905292a1a25121a09276a285a943954397a154a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a381a0818031
private theorem box17503_4_gram576_checked : box17503_4_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram575_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram576_run (by decide +kernel)

private def box17503_4_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram575_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a9412150519891a49543504375a154a191a851a85198a985954354a193814381408153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_4_gram577_run0 : Option (Grid 11) := box17503_4_gram577_run0Rows.map Grid.ofRows
private theorem box17503_4_gram577_run0_eq : (box17503_4_gram575_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a9412150519891a49543504375a154a191a851a85198a985954354a193814381408153a891a851a884a1a3818031)) = box17503_4_gram577_run0 := by decide +kernel

private def box17503_4_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram577_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a9412150519891a49543504375a154a191a851a85198a985954354a19381))).map Grid.toRows)
private def box17503_4_gram577_run8 : Option (Grid 11) := box17503_4_gram577_run8Rows.map Grid.ofRows
private theorem box17503_4_gram577_run8_eq : (box17503_4_gram577_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a9412150519891a49543504375a154a191a851a85198a985954354a19381)) = box17503_4_gram577_run8 := by decide +kernel

private def box17503_4_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram577_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a9412150519891a49543504375a1))).map Grid.toRows)
private def box17503_4_gram577_run16 : Option (Grid 11) := box17503_4_gram577_run16Rows.map Grid.ofRows
private theorem box17503_4_gram577_run16_eq : (box17503_4_gram577_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a9412150519891a49543504375a1)) = box17503_4_gram577_run16 := by decide +kernel

private def box17503_4_gram577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram577_run16.bind (run row17503Orientation.signs 4 0x927697a192a1a251))).map Grid.toRows)
private def box17503_4_gram577_run24 : Option (Grid 11) := box17503_4_gram577_run24Rows.map Grid.ofRows
private theorem box17503_4_gram577_run24_eq : (box17503_4_gram577_run16.bind (run row17503Orientation.signs 4 0x927697a192a1a251)) = box17503_4_gram577_run24 := by decide +kernel

private theorem box17503_4_gram577_run : box17503_4_gram575_right.bind (run row17503Orientation.signs 28 0x927697a192a1a2517251a9412150519891a49543504375a154a191a851a85198a985954354a193814381408153a891a851a884a1a3818031) = box17503_4_gram577_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x927697a192a1a2517251a9412150519891a49543504375a154a191a851a85198a985954354a193814381408153a891a851a884a1a3818031 box17503_4_gram577_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x927697a192a1a2517251a9412150519891a49543504375a154a191a851a85198a985954354a19381 box17503_4_gram577_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a2517251a9412150519891a49543504375a1 box17503_4_gram577_run16_eq (box17503_4_gram577_run24_eq)))

def box17503_4_gram577 : Tree 11 := .close 28 0x927697a192a1a2517251a9412150519891a49543504375a154a191a851a85198a985954354a193814381408153a891a851a884a1a3818031
private theorem box17503_4_gram577_checked : box17503_4_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram575_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram577_run (by decide +kernel)

def box17503_4_gram575 : Tree 11 := .split 6 0x90319381a94191a891a451a4 1 8 (159150930339178) box17503_4_gram576 box17503_4_gram577
private theorem box17503_4_gram575_checked : box17503_4_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram571_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram575_run box17503_4_gram575_left_eq box17503_4_gram575_right_eq box17503_4_gram576_checked box17503_4_gram577_checked

def box17503_4_gram571 : Tree 11 := .split 1 0xa285 1 10 (106655564436005) box17503_4_gram572 box17503_4_gram575
private theorem box17503_4_gram571_checked : box17503_4_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram570_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram571_run box17503_4_gram571_left_eq box17503_4_gram571_right_eq box17503_4_gram572_checked box17503_4_gram575_checked

private def box17503_4_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram570_right.bind (run row17503Orientation.signs 3 0x75a891a851a8))).map Grid.toRows)
private def box17503_4_gram578_run0 : Option (Grid 11) := box17503_4_gram578_run0Rows.map Grid.ofRows
private theorem box17503_4_gram578_run0_eq : (box17503_4_gram570_right.bind (run row17503Orientation.signs 3 0x75a891a851a8)) = box17503_4_gram578_run0 := by decide +kernel

private theorem box17503_4_gram578_run : box17503_4_gram570_right.bind (run row17503Orientation.signs 3 0x75a891a851a8) = box17503_4_gram578_run0 :=
  box17503_4_gram578_run0_eq

private def box17503_4_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram578_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram578_left : Option (Grid 11) := box17503_4_gram578_leftRows.map Grid.ofRows
private theorem box17503_4_gram578_left_eq : splitChild? row17503Orientation.signs box17503_4_gram578_run0 0 0 1 10 (106655564436005) false = box17503_4_gram578_left := by decide +kernel

private def box17503_4_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram578_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram578_right : Option (Grid 11) := box17503_4_gram578_rightRows.map Grid.ofRows
private theorem box17503_4_gram578_right_eq : splitChild? row17503Orientation.signs box17503_4_gram578_run0 0 0 1 10 (106655564436005) true = box17503_4_gram578_right := by decide +kernel

private def box17503_4_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram578_left.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1a37182a071a4938474a154a14381a0817451a25151a8a08375a184a154a1a381))).map Grid.toRows)
private def box17503_4_gram579_run0 : Option (Grid 11) := box17503_4_gram579_run0Rows.map Grid.ofRows
private theorem box17503_4_gram579_run0_eq : (box17503_4_gram578_left.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1a37182a071a4938474a154a14381a0817451a25151a8a08375a184a154a1a381)) = box17503_4_gram579_run0 := by decide +kernel

private def box17503_4_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram579_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1a37182a071a4938474a154a14381a081))).map Grid.toRows)
private def box17503_4_gram579_run8 : Option (Grid 11) := box17503_4_gram579_run8Rows.map Grid.ofRows
private theorem box17503_4_gram579_run8_eq : (box17503_4_gram579_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1a37182a071a4938474a154a14381a081)) = box17503_4_gram579_run8 := by decide +kernel

private def box17503_4_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram579_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1))).map Grid.toRows)
private def box17503_4_gram579_run16 : Option (Grid 11) := box17503_4_gram579_run16Rows.map Grid.ofRows
private theorem box17503_4_gram579_run16_eq : (box17503_4_gram579_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1)) = box17503_4_gram579_run16 := by decide +kernel

private def box17503_4_gram579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram579_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251))).map Grid.toRows)
private def box17503_4_gram579_run24 : Option (Grid 11) := box17503_4_gram579_run24Rows.map Grid.ofRows
private theorem box17503_4_gram579_run24_eq : (box17503_4_gram579_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251)) = box17503_4_gram579_run24 := by decide +kernel

private def box17503_4_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram579_run24.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0))).map Grid.toRows)
private def box17503_4_gram579_run32 : Option (Grid 11) := box17503_4_gram579_run32Rows.map Grid.ofRows
private theorem box17503_4_gram579_run32_eq : (box17503_4_gram579_run24.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839243934292a142a121a0)) = box17503_4_gram579_run32 := by decide +kernel

private def box17503_4_gram579_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram579_run32.bind (run row17503Orientation.signs 4 0x21a77296a2859285))).map Grid.toRows)
private def box17503_4_gram579_run40 : Option (Grid 11) := box17503_4_gram579_run40Rows.map Grid.ofRows
private theorem box17503_4_gram579_run40_eq : (box17503_4_gram579_run32.bind (run row17503Orientation.signs 4 0x21a77296a2859285)) = box17503_4_gram579_run40 := by decide +kernel

private theorem box17503_4_gram579_run : box17503_4_gram578_left.bind (run row17503Orientation.signs 44 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1a37182a071a4938474a154a14381a0817451a25151a8a08375a184a154a1a381) = box17503_4_gram579_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1a37182a071a4938474a154a14381a0817451a25151a8a08375a184a154a1a381 box17503_4_gram579_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1a37182a071a4938474a154a14381a081 box17503_4_gram579_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1 box17503_4_gram579_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251 box17503_4_gram579_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592858294219491839243934292a142a121a0 box17503_4_gram579_run32_eq (box17503_4_gram579_run40_eq)))))

def box17503_4_gram579 : Tree 11 := .close 44 0x21a77296a28592858294219491839243934292a142a121a0321042989276a2859285a97495437251425182a021a053a8a28597a475a174a1a37182a071a4938474a154a14381a0817451a25151a8a08375a184a154a1a381
private theorem box17503_4_gram579_checked : box17503_4_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram578_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram579_run (by decide +kernel)

private def box17503_4_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram578_right.bind (run row17503Orientation.signs 8 0x74a1745187a575a154a1a25153a891a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_4_gram580_run0 : Option (Grid 11) := box17503_4_gram580_run0Rows.map Grid.ofRows
private theorem box17503_4_gram580_run0_eq : (box17503_4_gram578_right.bind (run row17503Orientation.signs 8 0x74a1745187a575a154a1a25153a891a851a891a451a484a1a371)) = box17503_4_gram580_run0 := by decide +kernel

private def box17503_4_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram580_run0.bind (run row17503Orientation.signs 5 0x74a1745187a575a154a1))).map Grid.toRows)
private def box17503_4_gram580_run8 : Option (Grid 11) := box17503_4_gram580_run8Rows.map Grid.ofRows
private theorem box17503_4_gram580_run8_eq : (box17503_4_gram580_run0.bind (run row17503Orientation.signs 5 0x74a1745187a575a154a1)) = box17503_4_gram580_run8 := by decide +kernel

private theorem box17503_4_gram580_run : box17503_4_gram578_right.bind (run row17503Orientation.signs 13 0x74a1745187a575a154a1a25153a891a851a891a451a484a1a371) = box17503_4_gram580_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x74a1745187a575a154a1a25153a891a851a891a451a484a1a371 box17503_4_gram580_run0_eq (box17503_4_gram580_run8_eq)

private def box17503_4_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram580_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram580_left : Option (Grid 11) := box17503_4_gram580_leftRows.map Grid.ofRows
private theorem box17503_4_gram580_left_eq : splitChild? row17503Orientation.signs box17503_4_gram580_run8 0 0 1 8 (159150930339178) false = box17503_4_gram580_left := by decide +kernel

private def box17503_4_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram580_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram580_right : Option (Grid 11) := box17503_4_gram580_rightRows.map Grid.ofRows
private theorem box17503_4_gram580_right_eq : splitChild? row17503Orientation.signs box17503_4_gram580_run8 0 0 1 8 (159150930339178) true = box17503_4_gram580_right := by decide +kernel

private def box17503_4_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram580_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a98197819381725182a0215091a851a850a8a9859184954387a184a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram581_run0 : Option (Grid 11) := box17503_4_gram581_run0Rows.map Grid.ofRows
private theorem box17503_4_gram581_run0_eq : (box17503_4_gram580_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a98197819381725182a0215091a851a850a8a9859184954387a184a193814381a0818031)) = box17503_4_gram581_run0 := by decide +kernel

private def box17503_4_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram581_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a98197819381725182a0215091a851a850a8a985))).map Grid.toRows)
private def box17503_4_gram581_run8 : Option (Grid 11) := box17503_4_gram581_run8Rows.map Grid.ofRows
private theorem box17503_4_gram581_run8_eq : (box17503_4_gram581_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a98197819381725182a0215091a851a850a8a985)) = box17503_4_gram581_run8 := by decide +kernel

private def box17503_4_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram581_run8.bind (run row17503Orientation.signs 7 0x92769285954397a154a1a9819781))).map Grid.toRows)
private def box17503_4_gram581_run16 : Option (Grid 11) := box17503_4_gram581_run16Rows.map Grid.ofRows
private theorem box17503_4_gram581_run16_eq : (box17503_4_gram581_run8.bind (run row17503Orientation.signs 7 0x92769285954397a154a1a9819781)) = box17503_4_gram581_run16 := by decide +kernel

private theorem box17503_4_gram581_run : box17503_4_gram580_left.bind (run row17503Orientation.signs 23 0x92769285954397a154a1a98197819381725182a0215091a851a850a8a9859184954387a184a193814381a0818031) = box17503_4_gram581_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x92769285954397a154a1a98197819381725182a0215091a851a850a8a9859184954387a184a193814381a0818031 box17503_4_gram581_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x92769285954397a154a1a98197819381725182a0215091a851a850a8a985 box17503_4_gram581_run8_eq (box17503_4_gram581_run16_eq))

def box17503_4_gram581 : Tree 11 := .close 23 0x92769285954397a154a1a98197819381725182a0215091a851a850a8a9859184954387a184a193814381a0818031
private theorem box17503_4_gram581_checked : box17503_4_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram580_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram581_run (by decide +kernel)

private def box17503_4_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram580_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1938143817251425182a021a053a891a851a8a985954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram582_run0 : Option (Grid 11) := box17503_4_gram582_run0Rows.map Grid.ofRows
private theorem box17503_4_gram582_run0_eq : (box17503_4_gram580_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1938143817251425182a021a053a891a851a8a985954387a184a1a38193814381a0818031)) = box17503_4_gram582_run0 := by decide +kernel

private def box17503_4_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram582_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1938143817251425182a021a053a891a851a8a985))).map Grid.toRows)
private def box17503_4_gram582_run8 : Option (Grid 11) := box17503_4_gram582_run8Rows.map Grid.ofRows
private theorem box17503_4_gram582_run8_eq : (box17503_4_gram582_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1938143817251425182a021a053a891a851a8a985)) = box17503_4_gram582_run8 := by decide +kernel

private def box17503_4_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram582_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a193814381))).map Grid.toRows)
private def box17503_4_gram582_run16 : Option (Grid 11) := box17503_4_gram582_run16Rows.map Grid.ofRows
private theorem box17503_4_gram582_run16_eq : (box17503_4_gram582_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a193814381)) = box17503_4_gram582_run16 := by decide +kernel

private def box17503_4_gram582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram582_run16.bind (run row17503Orientation.signs 4 0x429882a742a77296))).map Grid.toRows)
private def box17503_4_gram582_run24 : Option (Grid 11) := box17503_4_gram582_run24Rows.map Grid.ofRows
private theorem box17503_4_gram582_run24_eq : (box17503_4_gram582_run16.bind (run row17503Orientation.signs 4 0x429882a742a77296)) = box17503_4_gram582_run24 := by decide +kernel

private theorem box17503_4_gram582_run : box17503_4_gram580_right.bind (run row17503Orientation.signs 28 0x429882a742a772969276a285928597a4954354a1938143817251425182a021a053a891a851a8a985954387a184a1a38193814381a0818031) = box17503_4_gram582_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x429882a742a772969276a285928597a4954354a1938143817251425182a021a053a891a851a8a985954387a184a1a38193814381a0818031 box17503_4_gram582_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x429882a742a772969276a285928597a4954354a1938143817251425182a021a053a891a851a8a985 box17503_4_gram582_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x429882a742a772969276a285928597a4954354a193814381 box17503_4_gram582_run16_eq (box17503_4_gram582_run24_eq)))

def box17503_4_gram582 : Tree 11 := .close 28 0x429882a742a772969276a285928597a4954354a1938143817251425182a021a053a891a851a8a985954387a184a1a38193814381a0818031
private theorem box17503_4_gram582_checked : box17503_4_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram580_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram582_run (by decide +kernel)

def box17503_4_gram580 : Tree 11 := .split 13 0x74a1745187a575a154a1a25153a891a851a891a451a484a1a371 1 8 (159150930339178) box17503_4_gram581 box17503_4_gram582
private theorem box17503_4_gram580_checked : box17503_4_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram578_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram580_run box17503_4_gram580_left_eq box17503_4_gram580_right_eq box17503_4_gram581_checked box17503_4_gram582_checked

def box17503_4_gram578 : Tree 11 := .split 3 0x75a891a851a8 1 10 (106655564436005) box17503_4_gram579 box17503_4_gram580
private theorem box17503_4_gram578_checked : box17503_4_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram570_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram578_run box17503_4_gram578_left_eq box17503_4_gram578_right_eq box17503_4_gram579_checked box17503_4_gram580_checked

def box17503_4_gram570 : Tree 11 := .split 1 0x8031 8 10 (-106655564436006) box17503_4_gram571 box17503_4_gram578
private theorem box17503_4_gram570_checked : box17503_4_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram569_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram570_run box17503_4_gram570_left_eq box17503_4_gram570_right_eq box17503_4_gram571_checked box17503_4_gram578_checked

private def box17503_4_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram569_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_4_gram583_run0 : Option (Grid 11) := box17503_4_gram583_run0Rows.map Grid.ofRows
private theorem box17503_4_gram583_run0_eq : (box17503_4_gram569_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram583_run0 := by decide +kernel

private theorem box17503_4_gram583_run : box17503_4_gram569_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram583_run0 :=
  box17503_4_gram583_run0_eq

private def box17503_4_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram583_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram583_left : Option (Grid 11) := box17503_4_gram583_leftRows.map Grid.ofRows
private theorem box17503_4_gram583_left_eq : splitChild? row17503Orientation.signs box17503_4_gram583_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram583_left := by decide +kernel

private def box17503_4_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram583_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram583_right : Option (Grid 11) := box17503_4_gram583_rightRows.map Grid.ofRows
private theorem box17503_4_gram583_right_eq : splitChild? row17503Orientation.signs box17503_4_gram583_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram583_right := by decide +kernel

private def box17503_4_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram583_left.bind (run row17503Orientation.signs 4 0x75a891a851a8a285))).map Grid.toRows)
private def box17503_4_gram584_run0 : Option (Grid 11) := box17503_4_gram584_run0Rows.map Grid.ofRows
private theorem box17503_4_gram584_run0_eq : (box17503_4_gram583_left.bind (run row17503Orientation.signs 4 0x75a891a851a8a285)) = box17503_4_gram584_run0 := by decide +kernel

private theorem box17503_4_gram584_run : box17503_4_gram583_left.bind (run row17503Orientation.signs 4 0x75a891a851a8a285) = box17503_4_gram584_run0 :=
  box17503_4_gram584_run0_eq

private def box17503_4_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram584_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram584_left : Option (Grid 11) := box17503_4_gram584_leftRows.map Grid.ofRows
private theorem box17503_4_gram584_left_eq : splitChild? row17503Orientation.signs box17503_4_gram584_run0 0 0 1 10 (106655564436005) false = box17503_4_gram584_left := by decide +kernel

private def box17503_4_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram584_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram584_right : Option (Grid 11) := box17503_4_gram584_rightRows.map Grid.ofRows
private theorem box17503_4_gram584_right_eq : splitChild? row17503Orientation.signs box17503_4_gram584_run0 0 0 1 10 (106655564436005) true = box17503_4_gram584_right := by decide +kernel

private def box17503_4_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram584_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a1745175a184a154a1))).map Grid.toRows)
private def box17503_4_gram585_run0 : Option (Grid 11) := box17503_4_gram585_run0Rows.map Grid.ofRows
private theorem box17503_4_gram585_run0_eq : (box17503_4_gram584_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a1745175a184a154a1)) = box17503_4_gram585_run0 := by decide +kernel

private def box17503_4_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram585_run0.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_4_gram585_run8 : Option (Grid 11) := box17503_4_gram585_run8Rows.map Grid.ofRows
private theorem box17503_4_gram585_run8_eq : (box17503_4_gram585_run0.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_4_gram585_run8 := by decide +kernel

private theorem box17503_4_gram585_run : box17503_4_gram584_left.bind (run row17503Orientation.signs 9 0x53a874a1a37171a474a1745175a184a154a1) = box17503_4_gram585_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x53a874a1a37171a474a1745175a184a154a1 box17503_4_gram585_run0_eq (box17503_4_gram585_run8_eq)

private def box17503_4_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram585_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram585_left : Option (Grid 11) := box17503_4_gram585_leftRows.map Grid.ofRows
private theorem box17503_4_gram585_left_eq : splitChild? row17503Orientation.signs box17503_4_gram585_run8 0 0 1 8 (183961682953278) false = box17503_4_gram585_left := by decide +kernel

private def box17503_4_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram585_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram585_right : Option (Grid 11) := box17503_4_gram585_rightRows.map Grid.ofRows
private theorem box17503_4_gram585_right_eq : splitChild? row17503Orientation.signs box17503_4_gram585_run8 0 0 1 8 (183961682953278) true = box17503_4_gram585_right := by decide +kernel

private def box17503_4_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram585_left.bind (run row17503Orientation.signs 8 0x512021a9927697a491a450437251a9414031a985954375a154a1a25151a85198954393814381))).map Grid.toRows)
private def box17503_4_gram586_run0 : Option (Grid 11) := box17503_4_gram586_run0Rows.map Grid.ofRows
private theorem box17503_4_gram586_run0_eq : (box17503_4_gram585_left.bind (run row17503Orientation.signs 8 0x512021a9927697a491a450437251a9414031a985954375a154a1a25151a85198954393814381)) = box17503_4_gram586_run0 := by decide +kernel

private def box17503_4_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram586_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a450437251a9414031a9859543))).map Grid.toRows)
private def box17503_4_gram586_run8 : Option (Grid 11) := box17503_4_gram586_run8Rows.map Grid.ofRows
private theorem box17503_4_gram586_run8_eq : (box17503_4_gram586_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a450437251a9414031a9859543)) = box17503_4_gram586_run8 := by decide +kernel

private def box17503_4_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram586_run8.bind (run row17503Orientation.signs 3 0x512021a99276))).map Grid.toRows)
private def box17503_4_gram586_run16 : Option (Grid 11) := box17503_4_gram586_run16Rows.map Grid.ofRows
private theorem box17503_4_gram586_run16_eq : (box17503_4_gram586_run8.bind (run row17503Orientation.signs 3 0x512021a99276)) = box17503_4_gram586_run16 := by decide +kernel

private theorem box17503_4_gram586_run : box17503_4_gram585_left.bind (run row17503Orientation.signs 19 0x512021a9927697a491a450437251a9414031a985954375a154a1a25151a85198954393814381) = box17503_4_gram586_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x512021a9927697a491a450437251a9414031a985954375a154a1a25151a85198954393814381 box17503_4_gram586_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a9927697a491a450437251a9414031a9859543 box17503_4_gram586_run8_eq (box17503_4_gram586_run16_eq))

def box17503_4_gram586 : Tree 11 := .close 19 0x512021a9927697a491a450437251a9414031a985954375a154a1a25151a85198954393814381
private theorem box17503_4_gram586_checked : box17503_4_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram585_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram586_run (by decide +kernel)

private def box17503_4_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram585_right.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a891a85198a985954354a1a341a041403191a851a840a1a38193814381a0818431))).map Grid.toRows)
private def box17503_4_gram587_run0 : Option (Grid 11) := box17503_4_gram587_run0Rows.map Grid.ofRows
private theorem box17503_4_gram587_run0_eq : (box17503_4_gram585_right.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a891a85198a985954354a1a341a041403191a851a840a1a38193814381a0818431)) = box17503_4_gram587_run0 := by decide +kernel

private def box17503_4_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram587_run0.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a891a85198a985954354a1a341a0414031))).map Grid.toRows)
private def box17503_4_gram587_run8 : Option (Grid 11) := box17503_4_gram587_run8Rows.map Grid.ofRows
private theorem box17503_4_gram587_run8_eq : (box17503_4_gram587_run0.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a891a85198a985954354a1a341a0414031)) = box17503_4_gram587_run8 := by decide +kernel

private def box17503_4_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram587_run8.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a8))).map Grid.toRows)
private def box17503_4_gram587_run16 : Option (Grid 11) := box17503_4_gram587_run16Rows.map Grid.ofRows
private theorem box17503_4_gram587_run16_eq : (box17503_4_gram587_run8.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a8)) = box17503_4_gram587_run16 := by decide +kernel

private def box17503_4_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram587_run16.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a95198927697a4))).map Grid.toRows)
private def box17503_4_gram587_run24 : Option (Grid 11) := box17503_4_gram587_run24Rows.map Grid.ofRows
private theorem box17503_4_gram587_run24_eq : (box17503_4_gram587_run16.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a95198927697a4)) = box17503_4_gram587_run24 := by decide +kernel

private def box17503_4_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram587_run24.bind (run row17503Orientation.signs 1 0x5031))).map Grid.toRows)
private def box17503_4_gram587_run32 : Option (Grid 11) := box17503_4_gram587_run32Rows.map Grid.ofRows
private theorem box17503_4_gram587_run32_eq : (box17503_4_gram587_run24.bind (run row17503Orientation.signs 1 0x5031)) = box17503_4_gram587_run32 := by decide +kernel

private theorem box17503_4_gram587_run : box17503_4_gram585_right.bind (run row17503Orientation.signs 33 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a891a85198a985954354a1a341a041403191a851a840a1a38193814381a0818431) = box17503_4_gram587_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a891a85198a985954354a1a341a041403191a851a840a1a38193814381a0818431 box17503_4_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a891a85198a985954354a1a341a0414031 box17503_4_gram587_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a8 box17503_4_gram587_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x5031502121a05120a21021a95198927697a4 box17503_4_gram587_run24_eq (box17503_4_gram587_run32_eq))))

def box17503_4_gram587 : Tree 11 := .close 33 0x5031502121a05120a21021a95198927697a491a4504354a1a2517251a94121a053a891a85198a985954354a1a341a041403191a851a840a1a38193814381a0818431
private theorem box17503_4_gram587_checked : box17503_4_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram585_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram587_run (by decide +kernel)

def box17503_4_gram585 : Tree 11 := .split 9 0x53a874a1a37171a474a1745175a184a154a1 1 8 (183961682953278) box17503_4_gram586 box17503_4_gram587
private theorem box17503_4_gram585_checked : box17503_4_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram584_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram585_run box17503_4_gram585_left_eq box17503_4_gram585_right_eq box17503_4_gram586_checked box17503_4_gram587_checked

private def box17503_4_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram584_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198a98591a495a8a985954354a193814381a94153a891a851a891a451a484a1a381))).map Grid.toRows)
private def box17503_4_gram588_run0 : Option (Grid 11) := box17503_4_gram588_run0Rows.map Grid.ofRows
private theorem box17503_4_gram588_run0_eq : (box17503_4_gram584_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198a98591a495a8a985954354a193814381a94153a891a851a891a451a484a1a381)) = box17503_4_gram588_run0 := by decide +kernel

private def box17503_4_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram588_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198a98591a495a8a985954354a193814381))).map Grid.toRows)
private def box17503_4_gram588_run8 : Option (Grid 11) := box17503_4_gram588_run8Rows.map Grid.ofRows
private theorem box17503_4_gram588_run8_eq : (box17503_4_gram588_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198a98591a495a8a985954354a193814381)) = box17503_4_gram588_run8 := by decide +kernel

private def box17503_4_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram588_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198))).map Grid.toRows)
private def box17503_4_gram588_run16 : Option (Grid 11) := box17503_4_gram588_run16Rows.map Grid.ofRows
private theorem box17503_4_gram588_run16_eq : (box17503_4_gram588_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198)) = box17503_4_gram588_run16 := by decide +kernel

private def box17503_4_gram588_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram588_run16.bind (run row17503Orientation.signs 7 0x321032a921a9927697a1a3919381))).map Grid.toRows)
private def box17503_4_gram588_run24 : Option (Grid 11) := box17503_4_gram588_run24Rows.map Grid.ofRows
private theorem box17503_4_gram588_run24_eq : (box17503_4_gram588_run16.bind (run row17503Orientation.signs 7 0x321032a921a9927697a1a3919381)) = box17503_4_gram588_run24 := by decide +kernel

private theorem box17503_4_gram588_run : box17503_4_gram584_right.bind (run row17503Orientation.signs 31 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198a98591a495a8a985954354a193814381a94153a891a851a891a451a484a1a381) = box17503_4_gram588_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198a98591a495a8a985954354a193814381a94153a891a851a891a451a484a1a381 box17503_4_gram588_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198a98591a495a8a985954354a193814381 box17503_4_gram588_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198 box17503_4_gram588_run16_eq (box17503_4_gram588_run24_eq)))

def box17503_4_gram588 : Tree 11 := .close 31 0x321032a921a9927697a1a3919381a2517251a941519891a475a191a85198a98591a495a8a985954354a193814381a94153a891a851a891a451a484a1a381
private theorem box17503_4_gram588_checked : box17503_4_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram584_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram588_run (by decide +kernel)

def box17503_4_gram584 : Tree 11 := .split 4 0x75a891a851a8a285 1 10 (106655564436005) box17503_4_gram585 box17503_4_gram588
private theorem box17503_4_gram584_checked : box17503_4_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram583_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram584_run box17503_4_gram584_left_eq box17503_4_gram584_right_eq box17503_4_gram585_checked box17503_4_gram588_checked

private def box17503_4_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram583_right.bind (run row17503Orientation.signs 2 0x75a851a8))).map Grid.toRows)
private def box17503_4_gram589_run0 : Option (Grid 11) := box17503_4_gram589_run0Rows.map Grid.ofRows
private theorem box17503_4_gram589_run0_eq : (box17503_4_gram583_right.bind (run row17503Orientation.signs 2 0x75a851a8)) = box17503_4_gram589_run0 := by decide +kernel

private theorem box17503_4_gram589_run : box17503_4_gram583_right.bind (run row17503Orientation.signs 2 0x75a851a8) = box17503_4_gram589_run0 :=
  box17503_4_gram589_run0_eq

private def box17503_4_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram589_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram589_left : Option (Grid 11) := box17503_4_gram589_leftRows.map Grid.ofRows
private theorem box17503_4_gram589_left_eq : splitChild? row17503Orientation.signs box17503_4_gram589_run0 0 0 1 10 (106655564436005) false = box17503_4_gram589_left := by decide +kernel

private def box17503_4_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram589_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram589_right : Option (Grid 11) := box17503_4_gram589_rightRows.map Grid.ofRows
private theorem box17503_4_gram589_right_eq : splitChild? row17503Orientation.signs box17503_4_gram589_run0 0 0 1 10 (106655564436005) true = box17503_4_gram589_right := by decide +kernel

private def box17503_4_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram589_left.bind (run row17503Orientation.signs 5 0x74a1745151a875a154a1))).map Grid.toRows)
private def box17503_4_gram590_run0 : Option (Grid 11) := box17503_4_gram590_run0Rows.map Grid.ofRows
private theorem box17503_4_gram590_run0_eq : (box17503_4_gram589_left.bind (run row17503Orientation.signs 5 0x74a1745151a875a154a1)) = box17503_4_gram590_run0 := by decide +kernel

private theorem box17503_4_gram590_run : box17503_4_gram589_left.bind (run row17503Orientation.signs 5 0x74a1745151a875a154a1) = box17503_4_gram590_run0 :=
  box17503_4_gram590_run0_eq

private def box17503_4_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram590_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram590_left : Option (Grid 11) := box17503_4_gram590_leftRows.map Grid.ofRows
private theorem box17503_4_gram590_left_eq : splitChild? row17503Orientation.signs box17503_4_gram590_run0 0 0 1 8 (183961682953278) false = box17503_4_gram590_left := by decide +kernel

private def box17503_4_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram590_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram590_right : Option (Grid 11) := box17503_4_gram590_rightRows.map Grid.ofRows
private theorem box17503_4_gram590_right_eq : splitChild? row17503Orientation.signs box17503_4_gram590_run0 0 0 1 8 (183961682953278) true = box17503_4_gram590_right := by decide +kernel

private def box17503_4_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram590_left.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a081a25153a851a89184a08384a1a3818031))).map Grid.toRows)
private def box17503_4_gram591_run0 : Option (Grid 11) := box17503_4_gram591_run0Rows.map Grid.ofRows
private theorem box17503_4_gram591_run0_eq : (box17503_4_gram590_left.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a081a25153a851a89184a08384a1a3818031)) = box17503_4_gram591_run0 := by decide +kernel

private def box17503_4_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram591_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a081))).map Grid.toRows)
private def box17503_4_gram591_run8 : Option (Grid 11) := box17503_4_gram591_run8Rows.map Grid.ofRows
private theorem box17503_4_gram591_run8_eq : (box17503_4_gram591_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a081)) = box17503_4_gram591_run8 := by decide +kernel

private def box17503_4_gram591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram591_run8.bind (run row17503Orientation.signs 7 0x927697a492a1a2517251a94121a0))).map Grid.toRows)
private def box17503_4_gram591_run16 : Option (Grid 11) := box17503_4_gram591_run16Rows.map Grid.ofRows
private theorem box17503_4_gram591_run16_eq : (box17503_4_gram591_run8.bind (run row17503Orientation.signs 7 0x927697a492a1a2517251a94121a0)) = box17503_4_gram591_run16 := by decide +kernel

private theorem box17503_4_gram591_run : box17503_4_gram590_left.bind (run row17503Orientation.signs 23 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a081a25153a851a89184a08384a1a3818031) = box17503_4_gram591_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a081a25153a851a89184a08384a1a3818031 box17503_4_gram591_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a081 box17503_4_gram591_run8_eq (box17503_4_gram591_run16_eq))

def box17503_4_gram591 : Tree 11 := .close 23 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a081a25153a851a89184a08384a1a3818031
private theorem box17503_4_gram591_checked : box17503_4_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram590_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram591_run (by decide +kernel)

private def box17503_4_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram590_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a381))).map Grid.toRows)
private def box17503_4_gram592_run0 : Option (Grid 11) := box17503_4_gram592_run0Rows.map Grid.ofRows
private theorem box17503_4_gram592_run0_eq : (box17503_4_gram590_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a381)) = box17503_4_gram592_run0 := by decide +kernel

private def box17503_4_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram592_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a1))).map Grid.toRows)
private def box17503_4_gram592_run8 : Option (Grid 11) := box17503_4_gram592_run8Rows.map Grid.ofRows
private theorem box17503_4_gram592_run8_eq : (box17503_4_gram592_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a1)) = box17503_4_gram592_run8 := by decide +kernel

private def box17503_4_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram592_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a4))).map Grid.toRows)
private def box17503_4_gram592_run16 : Option (Grid 11) := box17503_4_gram592_run16Rows.map Grid.ofRows
private theorem box17503_4_gram592_run16_eq : (box17503_4_gram592_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a4)) = box17503_4_gram592_run16 := by decide +kernel

private def box17503_4_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram592_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_4_gram592_run24 : Option (Grid 11) := box17503_4_gram592_run24Rows.map Grid.ofRows
private theorem box17503_4_gram592_run24_eq : (box17503_4_gram592_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_4_gram592_run24 := by decide +kernel

private theorem box17503_4_gram592_run : box17503_4_gram590_right.bind (run row17503Orientation.signs 27 0x321032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a381) = box17503_4_gram592_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a381 box17503_4_gram592_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a1 box17503_4_gram592_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9927697a19381a2517251a941519891a4 box17503_4_gram592_run16_eq (box17503_4_gram592_run24_eq)))

def box17503_4_gram592 : Tree 11 := .close 27 0x321032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a381
private theorem box17503_4_gram592_checked : box17503_4_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram590_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram592_run (by decide +kernel)

def box17503_4_gram590 : Tree 11 := .split 5 0x74a1745151a875a154a1 1 8 (183961682953278) box17503_4_gram591 box17503_4_gram592
private theorem box17503_4_gram590_checked : box17503_4_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram589_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram590_run box17503_4_gram590_left_eq box17503_4_gram590_right_eq box17503_4_gram591_checked box17503_4_gram592_checked

private def box17503_4_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram589_right.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745154a191a851a891a451a484a1))).map Grid.toRows)
private def box17503_4_gram593_run0 : Option (Grid 11) := box17503_4_gram593_run0Rows.map Grid.ofRows
private theorem box17503_4_gram593_run0_eq : (box17503_4_gram589_right.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745154a191a851a891a451a484a1)) = box17503_4_gram593_run0 := by decide +kernel

private def box17503_4_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram593_run0.bind (run row17503Orientation.signs 3 0x53a8a37171a4))).map Grid.toRows)
private def box17503_4_gram593_run8 : Option (Grid 11) := box17503_4_gram593_run8Rows.map Grid.ofRows
private theorem box17503_4_gram593_run8_eq : (box17503_4_gram593_run0.bind (run row17503Orientation.signs 3 0x53a8a37171a4)) = box17503_4_gram593_run8 := by decide +kernel

private theorem box17503_4_gram593_run : box17503_4_gram589_right.bind (run row17503Orientation.signs 11 0x53a8a37171a474a1745154a191a851a891a451a484a1) = box17503_4_gram593_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a8a37171a474a1745154a191a851a891a451a484a1 box17503_4_gram593_run0_eq (box17503_4_gram593_run8_eq)

private def box17503_4_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram593_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram593_left : Option (Grid 11) := box17503_4_gram593_leftRows.map Grid.ofRows
private theorem box17503_4_gram593_left_eq : splitChild? row17503Orientation.signs box17503_4_gram593_run8 0 0 1 8 (183961682953278) false = box17503_4_gram593_left := by decide +kernel

private def box17503_4_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram593_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram593_right : Option (Grid 11) := box17503_4_gram593_rightRows.map Grid.ofRows
private theorem box17503_4_gram593_right_eq : splitChild? row17503Orientation.signs box17503_4_gram593_run8 0 0 1 8 (183961682953278) true = box17503_4_gram593_right := by decide +kernel

private def box17503_4_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram593_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a8a98591a4954375a154a151a85198a9859543a38193814381))).map Grid.toRows)
private def box17503_4_gram594_run0 : Option (Grid 11) := box17503_4_gram594_run0Rows.map Grid.ofRows
private theorem box17503_4_gram594_run0_eq : (box17503_4_gram593_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a8a98591a4954375a154a151a85198a9859543a38193814381)) = box17503_4_gram594_run0 := by decide +kernel

private def box17503_4_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram594_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a8a98591a4954375a1))).map Grid.toRows)
private def box17503_4_gram594_run8 : Option (Grid 11) := box17503_4_gram594_run8Rows.map Grid.ofRows
private theorem box17503_4_gram594_run8_eq : (box17503_4_gram594_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a8a98591a4954375a1)) = box17503_4_gram594_run8 := by decide +kernel

private def box17503_4_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram594_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381))).map Grid.toRows)
private def box17503_4_gram594_run16 : Option (Grid 11) := box17503_4_gram594_run16Rows.map Grid.ofRows
private theorem box17503_4_gram594_run16_eq : (box17503_4_gram594_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381)) = box17503_4_gram594_run16 := by decide +kernel

private theorem box17503_4_gram594_run : box17503_4_gram593_left.bind (run row17503Orientation.signs 22 0x321032a921a9927697a19381a2517251a94191a8a98591a4954375a154a151a85198a9859543a38193814381) = box17503_4_gram594_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a9927697a19381a2517251a94191a8a98591a4954375a154a151a85198a9859543a38193814381 box17503_4_gram594_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9927697a19381a2517251a94191a8a98591a4954375a1 box17503_4_gram594_run8_eq (box17503_4_gram594_run16_eq))

def box17503_4_gram594 : Tree 11 := .close 22 0x321032a921a9927697a19381a2517251a94191a8a98591a4954375a154a151a85198a9859543a38193814381
private theorem box17503_4_gram594_checked : box17503_4_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram593_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram594_run (by decide +kernel)

private def box17503_4_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram593_right.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a49543504375a154a1403153a891a851a8a985954340a1a38193814381a0818431))).map Grid.toRows)
private def box17503_4_gram595_run0 : Option (Grid 11) := box17503_4_gram595_run0Rows.map Grid.ofRows
private theorem box17503_4_gram595_run0_eq : (box17503_4_gram593_right.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a49543504375a154a1403153a891a851a8a985954340a1a38193814381a0818431)) = box17503_4_gram595_run0 := by decide +kernel

private def box17503_4_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram595_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a49543504375a154a1403153a891a851a8))).map Grid.toRows)
private def box17503_4_gram595_run8 : Option (Grid 11) := box17503_4_gram595_run8Rows.map Grid.ofRows
private theorem box17503_4_gram595_run8_eq : (box17503_4_gram595_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a49543504375a154a1403153a891a851a8)) = box17503_4_gram595_run8 := by decide +kernel

private def box17503_4_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram595_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a4))).map Grid.toRows)
private def box17503_4_gram595_run16 : Option (Grid 11) := box17503_4_gram595_run16Rows.map Grid.ofRows
private theorem box17503_4_gram595_run16_eq : (box17503_4_gram595_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a4)) = box17503_4_gram595_run16 := by decide +kernel

private def box17503_4_gram595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram595_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a29397a19381))).map Grid.toRows)
private def box17503_4_gram595_run24 : Option (Grid 11) := box17503_4_gram595_run24Rows.map Grid.ofRows
private theorem box17503_4_gram595_run24_eq : (box17503_4_gram595_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a29397a19381)) = box17503_4_gram595_run24 := by decide +kernel

private theorem box17503_4_gram595_run : box17503_4_gram593_right.bind (run row17503Orientation.signs 32 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a49543504375a154a1403153a891a851a8a985954340a1a38193814381a0818431) = box17503_4_gram595_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a49543504375a154a1403153a891a851a8a985954340a1a38193814381a0818431 box17503_4_gram595_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a49543504375a154a1403153a891a851a8 box17503_4_gram595_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a4 box17503_4_gram595_run16_eq (box17503_4_gram595_run24_eq)))

def box17503_4_gram595 : Tree 11 := .close 32 0x321032a921a9927691a4a29397a19381a2517251a941215091a85198a98591a49543504375a154a1403153a891a851a8a985954340a1a38193814381a0818431
private theorem box17503_4_gram595_checked : box17503_4_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram593_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram595_run (by decide +kernel)

def box17503_4_gram593 : Tree 11 := .split 11 0x53a8a37171a474a1745154a191a851a891a451a484a1 1 8 (183961682953278) box17503_4_gram594 box17503_4_gram595
private theorem box17503_4_gram593_checked : box17503_4_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram589_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram593_run box17503_4_gram593_left_eq box17503_4_gram593_right_eq box17503_4_gram594_checked box17503_4_gram595_checked

def box17503_4_gram589 : Tree 11 := .split 2 0x75a851a8 1 10 (106655564436005) box17503_4_gram590 box17503_4_gram593
private theorem box17503_4_gram589_checked : box17503_4_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram583_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram589_run box17503_4_gram589_left_eq box17503_4_gram589_right_eq box17503_4_gram590_checked box17503_4_gram593_checked

def box17503_4_gram583 : Tree 11 := .split 1 0x8431 8 10 (-106655564436006) box17503_4_gram584 box17503_4_gram589
private theorem box17503_4_gram583_checked : box17503_4_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram569_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram583_run box17503_4_gram583_left_eq box17503_4_gram583_right_eq box17503_4_gram584_checked box17503_4_gram589_checked

def box17503_4_gram569 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram570 box17503_4_gram583
private theorem box17503_4_gram569_checked : box17503_4_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram568_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram569_run box17503_4_gram569_left_eq box17503_4_gram569_right_eq box17503_4_gram570_checked box17503_4_gram583_checked

private def box17503_4_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram568_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_4_gram596_run0 : Option (Grid 11) := box17503_4_gram596_run0Rows.map Grid.ofRows
private theorem box17503_4_gram596_run0_eq : (box17503_4_gram568_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_4_gram596_run0 := by decide +kernel

private theorem box17503_4_gram596_run : box17503_4_gram568_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_4_gram596_run0 :=
  box17503_4_gram596_run0_eq

private def box17503_4_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram596_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram596_left : Option (Grid 11) := box17503_4_gram596_leftRows.map Grid.ofRows
private theorem box17503_4_gram596_left_eq : splitChild? row17503Orientation.signs box17503_4_gram596_run0 0 0 1 8 (171556306646228) false = box17503_4_gram596_left := by decide +kernel

private def box17503_4_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram596_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram596_right : Option (Grid 11) := box17503_4_gram596_rightRows.map Grid.ofRows
private theorem box17503_4_gram596_right_eq : splitChild? row17503Orientation.signs box17503_4_gram596_run0 0 0 1 8 (171556306646228) true = box17503_4_gram596_right := by decide +kernel

private def box17503_4_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram596_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram597_run0 : Option (Grid 11) := box17503_4_gram597_run0Rows.map Grid.ofRows
private theorem box17503_4_gram597_run0_eq : (box17503_4_gram596_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram597_run0 := by decide +kernel

private theorem box17503_4_gram597_run : box17503_4_gram596_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram597_run0 :=
  box17503_4_gram597_run0_eq

private def box17503_4_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram597_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram597_left : Option (Grid 11) := box17503_4_gram597_leftRows.map Grid.ofRows
private theorem box17503_4_gram597_left_eq : splitChild? row17503Orientation.signs box17503_4_gram597_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram597_left := by decide +kernel

private def box17503_4_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram597_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram597_right : Option (Grid 11) := box17503_4_gram597_rightRows.map Grid.ofRows
private theorem box17503_4_gram597_right_eq : splitChild? row17503Orientation.signs box17503_4_gram597_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram597_right := by decide +kernel

private def box17503_4_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram597_left.bind (run row17503Orientation.signs 7 0x4031438175a853a891a851a884a1))).map Grid.toRows)
private def box17503_4_gram598_run0 : Option (Grid 11) := box17503_4_gram598_run0Rows.map Grid.ofRows
private theorem box17503_4_gram598_run0_eq : (box17503_4_gram597_left.bind (run row17503Orientation.signs 7 0x4031438175a853a891a851a884a1)) = box17503_4_gram598_run0 := by decide +kernel

private theorem box17503_4_gram598_run : box17503_4_gram597_left.bind (run row17503Orientation.signs 7 0x4031438175a853a891a851a884a1) = box17503_4_gram598_run0 :=
  box17503_4_gram598_run0_eq

private def box17503_4_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram598_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram598_left : Option (Grid 11) := box17503_4_gram598_leftRows.map Grid.ofRows
private theorem box17503_4_gram598_left_eq : splitChild? row17503Orientation.signs box17503_4_gram598_run0 0 0 1 10 (132287420100097) false = box17503_4_gram598_left := by decide +kernel

private def box17503_4_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram598_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram598_right : Option (Grid 11) := box17503_4_gram598_rightRows.map Grid.ofRows
private theorem box17503_4_gram598_right_eq : splitChild? row17503Orientation.signs box17503_4_gram598_run0 0 0 1 10 (132287420100097) true = box17503_4_gram598_right := by decide +kernel

private def box17503_4_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram598_left.bind (run row17503Orientation.signs 6 0x54a151a8504375a184a154a1))).map Grid.toRows)
private def box17503_4_gram599_run0 : Option (Grid 11) := box17503_4_gram599_run0Rows.map Grid.ofRows
private theorem box17503_4_gram599_run0_eq : (box17503_4_gram598_left.bind (run row17503Orientation.signs 6 0x54a151a8504375a184a154a1)) = box17503_4_gram599_run0 := by decide +kernel

private theorem box17503_4_gram599_run : box17503_4_gram598_left.bind (run row17503Orientation.signs 6 0x54a151a8504375a184a154a1) = box17503_4_gram599_run0 :=
  box17503_4_gram599_run0_eq

private def box17503_4_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram599_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram599_left : Option (Grid 11) := box17503_4_gram599_leftRows.map Grid.ofRows
private theorem box17503_4_gram599_left_eq : splitChild? row17503Orientation.signs box17503_4_gram599_run0 0 0 1 8 (159150930339178) false = box17503_4_gram599_left := by decide +kernel

private def box17503_4_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram599_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram599_right : Option (Grid 11) := box17503_4_gram599_rightRows.map Grid.ofRows
private theorem box17503_4_gram599_right_eq : splitChild? row17503Orientation.signs box17503_4_gram599_run0 0 0 1 8 (159150930339178) true = box17503_4_gram599_right := by decide +kernel

private def box17503_4_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram599_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4a943725182a021a0a985954375a174a154a14381a0817451a251a03151a884a1a38193818031))).map Grid.toRows)
private def box17503_4_gram600_run0 : Option (Grid 11) := box17503_4_gram600_run0Rows.map Grid.ofRows
private theorem box17503_4_gram600_run0_eq : (box17503_4_gram599_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4a943725182a021a0a985954375a174a154a14381a0817451a251a03151a884a1a38193818031)) = box17503_4_gram600_run0 := by decide +kernel

private def box17503_4_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram600_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4a943725182a021a0a985954375a174a154a14381a081))).map Grid.toRows)
private def box17503_4_gram600_run8 : Option (Grid 11) := box17503_4_gram600_run8Rows.map Grid.ofRows
private theorem box17503_4_gram600_run8_eq : (box17503_4_gram600_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4a943725182a021a0a985954375a174a154a14381a081)) = box17503_4_gram600_run8 := by decide +kernel

private def box17503_4_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram600_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4a943725182a0))).map Grid.toRows)
private def box17503_4_gram600_run16 : Option (Grid 11) := box17503_4_gram600_run16Rows.map Grid.ofRows
private theorem box17503_4_gram600_run16_eq : (box17503_4_gram600_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4a943725182a0)) = box17503_4_gram600_run16 := by decide +kernel

private def box17503_4_gram600_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram600_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_4_gram600_run24 : Option (Grid 11) := box17503_4_gram600_run24Rows.map Grid.ofRows
private theorem box17503_4_gram600_run24_eq : (box17503_4_gram600_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_4_gram600_run24 := by decide +kernel

private theorem box17503_4_gram600_run : box17503_4_gram599_left.bind (run row17503Orientation.signs 26 0x321032a921a99276a28597a491a4a943725182a021a0a985954375a174a154a14381a0817451a251a03151a884a1a38193818031) = box17503_4_gram600_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a99276a28597a491a4a943725182a021a0a985954375a174a154a14381a0817451a251a03151a884a1a38193818031 box17503_4_gram600_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a99276a28597a491a4a943725182a021a0a985954375a174a154a14381a081 box17503_4_gram600_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a99276a28597a491a4a943725182a0 box17503_4_gram600_run16_eq (box17503_4_gram600_run24_eq)))

def box17503_4_gram600 : Tree 11 := .close 26 0x321032a921a99276a28597a491a4a943725182a021a0a985954375a174a154a14381a0817451a251a03151a884a1a38193818031
private theorem box17503_4_gram600_checked : box17503_4_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram599_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram600_run (by decide +kernel)

private def box17503_4_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram599_right.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a19381745191a851a850a85198a9857183954387a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_4_gram601_run0 : Option (Grid 11) := box17503_4_gram601_run0Rows.map Grid.ofRows
private theorem box17503_4_gram601_run0_eq : (box17503_4_gram599_right.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a19381745191a851a850a85198a9857183954387a1a38193814381a08184318031)) = box17503_4_gram601_run0 := by decide +kernel

private def box17503_4_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram601_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a19381745191a851a850a85198a9857183))).map Grid.toRows)
private def box17503_4_gram601_run8 : Option (Grid 11) := box17503_4_gram601_run8Rows.map Grid.ofRows
private theorem box17503_4_gram601_run8_eq : (box17503_4_gram601_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a19381745191a851a850a85198a9857183)) = box17503_4_gram601_run8 := by decide +kernel

private def box17503_4_gram601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram601_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a1))).map Grid.toRows)
private def box17503_4_gram601_run16 : Option (Grid 11) := box17503_4_gram601_run16Rows.map Grid.ofRows
private theorem box17503_4_gram601_run16_eq : (box17503_4_gram601_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a1)) = box17503_4_gram601_run16 := by decide +kernel

private def box17503_4_gram601_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram601_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a19381a2517251a941215091a8))).map Grid.toRows)
private def box17503_4_gram601_run24 : Option (Grid 11) := box17503_4_gram601_run24Rows.map Grid.ofRows
private theorem box17503_4_gram601_run24_eq : (box17503_4_gram601_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a19381a2517251a941215091a8)) = box17503_4_gram601_run24 := by decide +kernel

private def box17503_4_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram601_run24.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_4_gram601_run32 : Option (Grid 11) := box17503_4_gram601_run32Rows.map Grid.ofRows
private theorem box17503_4_gram601_run32_eq : (box17503_4_gram601_run24.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_4_gram601_run32 := by decide +kernel

private theorem box17503_4_gram601_run : box17503_4_gram599_right.bind (run row17503Orientation.signs 36 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a19381745191a851a850a85198a9857183954387a1a38193814381a08184318031) = box17503_4_gram601_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a19381745191a851a850a85198a9857183954387a1a38193814381a08184318031 box17503_4_gram601_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a19381745191a851a850a85198a9857183 box17503_4_gram601_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a1 box17503_4_gram601_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927691a497a19381a2517251a941215091a8 box17503_4_gram601_run24_eq (box17503_4_gram601_run32_eq))))

def box17503_4_gram601 : Tree 11 := .close 36 0x321032a921a9927691a497a19381a2517251a941215091a85198a98591a471a4954375a174a154a19381745191a851a850a85198a9857183954387a1a38193814381a08184318031
private theorem box17503_4_gram601_checked : box17503_4_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram599_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram601_run (by decide +kernel)

def box17503_4_gram599 : Tree 11 := .split 6 0x54a151a8504375a184a154a1 1 8 (159150930339178) box17503_4_gram600 box17503_4_gram601
private theorem box17503_4_gram599_checked : box17503_4_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram598_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram599_run box17503_4_gram599_left_eq box17503_4_gram599_right_eq box17503_4_gram600_checked box17503_4_gram601_checked

private def box17503_4_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram598_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a85198a985954354a193814381a94153a891a851a891a451a4718387a184a1a381))).map Grid.toRows)
private def box17503_4_gram602_run0 : Option (Grid 11) := box17503_4_gram602_run0Rows.map Grid.ofRows
private theorem box17503_4_gram602_run0_eq : (box17503_4_gram598_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a85198a985954354a193814381a94153a891a851a891a451a4718387a184a1a381)) = box17503_4_gram602_run0 := by decide +kernel

private def box17503_4_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram602_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a85198a985954354a193814381a94153a8))).map Grid.toRows)
private def box17503_4_gram602_run8 : Option (Grid 11) := box17503_4_gram602_run8Rows.map Grid.ofRows
private theorem box17503_4_gram602_run8_eq : (box17503_4_gram602_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a85198a985954354a193814381a94153a8)) = box17503_4_gram602_run8 := by decide +kernel

private def box17503_4_gram602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram602_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a8))).map Grid.toRows)
private def box17503_4_gram602_run16 : Option (Grid 11) := box17503_4_gram602_run16Rows.map Grid.ofRows
private theorem box17503_4_gram602_run16_eq : (box17503_4_gram602_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a8)) = box17503_4_gram602_run16 := by decide +kernel

private def box17503_4_gram602_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram602_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a29397a1a3919381))).map Grid.toRows)
private def box17503_4_gram602_run24 : Option (Grid 11) := box17503_4_gram602_run24Rows.map Grid.ofRows
private theorem box17503_4_gram602_run24_eq : (box17503_4_gram602_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a29397a1a3919381)) = box17503_4_gram602_run24 := by decide +kernel

private def box17503_4_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram602_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_4_gram602_run32 : Option (Grid 11) := box17503_4_gram602_run32Rows.map Grid.ofRows
private theorem box17503_4_gram602_run32_eq : (box17503_4_gram602_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_4_gram602_run32 := by decide +kernel

private theorem box17503_4_gram602_run : box17503_4_gram598_right.bind (run row17503Orientation.signs 33 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a85198a985954354a193814381a94153a891a851a891a451a4718387a184a1a381) = box17503_4_gram602_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a85198a985954354a193814381a94153a891a851a891a451a4718387a184a1a381 box17503_4_gram602_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a85198a985954354a193814381a94153a8 box17503_4_gram602_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a8 box17503_4_gram602_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a932a8927682a5a29397a1a3919381 box17503_4_gram602_run24_eq (box17503_4_gram602_run32_eq))))

def box17503_4_gram602 : Tree 11 := .close 33 0x321021a932a8927682a5a29397a1a3919381a2517251a941519891a475a195a891a85198a985954354a193814381a94153a891a851a891a451a4718387a184a1a381
private theorem box17503_4_gram602_checked : box17503_4_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram598_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram602_run (by decide +kernel)

def box17503_4_gram598 : Tree 11 := .split 7 0x4031438175a853a891a851a884a1 1 10 (132287420100097) box17503_4_gram599 box17503_4_gram602
private theorem box17503_4_gram598_checked : box17503_4_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram597_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram598_run box17503_4_gram598_left_eq box17503_4_gram598_right_eq box17503_4_gram599_checked box17503_4_gram602_checked

private def box17503_4_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram597_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_4_gram603_run0 : Option (Grid 11) := box17503_4_gram603_run0Rows.map Grid.ofRows
private theorem box17503_4_gram603_run0_eq : (box17503_4_gram597_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_4_gram603_run0 := by decide +kernel

private theorem box17503_4_gram603_run : box17503_4_gram597_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_4_gram603_run0 :=
  box17503_4_gram603_run0_eq

private def box17503_4_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram603_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram603_left : Option (Grid 11) := box17503_4_gram603_leftRows.map Grid.ofRows
private theorem box17503_4_gram603_left_eq : splitChild? row17503Orientation.signs box17503_4_gram603_run0 0 0 1 10 (132287420100097) false = box17503_4_gram603_left := by decide +kernel

private def box17503_4_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram603_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram603_right : Option (Grid 11) := box17503_4_gram603_rightRows.map Grid.ofRows
private theorem box17503_4_gram603_right_eq : splitChild? row17503Orientation.signs box17503_4_gram603_run0 0 0 1 10 (132287420100097) true = box17503_4_gram603_right := by decide +kernel

private def box17503_4_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram603_left.bind (run row17503Orientation.signs 2 0x54a151a8))).map Grid.toRows)
private def box17503_4_gram604_run0 : Option (Grid 11) := box17503_4_gram604_run0Rows.map Grid.ofRows
private theorem box17503_4_gram604_run0_eq : (box17503_4_gram603_left.bind (run row17503Orientation.signs 2 0x54a151a8)) = box17503_4_gram604_run0 := by decide +kernel

private theorem box17503_4_gram604_run : box17503_4_gram603_left.bind (run row17503Orientation.signs 2 0x54a151a8) = box17503_4_gram604_run0 :=
  box17503_4_gram604_run0_eq

private def box17503_4_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram604_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram604_left : Option (Grid 11) := box17503_4_gram604_leftRows.map Grid.ofRows
private theorem box17503_4_gram604_left_eq : splitChild? row17503Orientation.signs box17503_4_gram604_run0 0 0 1 8 (159150930339178) false = box17503_4_gram604_left := by decide +kernel

private def box17503_4_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram604_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram604_right : Option (Grid 11) := box17503_4_gram604_rightRows.map Grid.ofRows
private theorem box17503_4_gram604_right_eq : splitChild? row17503Orientation.signs box17503_4_gram604_run0 0 0 1 8 (159150930339178) true = box17503_4_gram604_right := by decide +kernel

private def box17503_4_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram604_left.bind (run row17503Orientation.signs 8 0x9276928597a4954374a19381725182a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram605_run0 : Option (Grid 11) := box17503_4_gram605_run0Rows.map Grid.ofRows
private theorem box17503_4_gram605_run0_eq : (box17503_4_gram604_left.bind (run row17503Orientation.signs 8 0x9276928597a4954374a19381725182a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031)) = box17503_4_gram605_run0 := by decide +kernel

private def box17503_4_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram605_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954374a19381725182a091a8a98571a4954375a174a154a143817451a251215075a853a8))).map Grid.toRows)
private def box17503_4_gram605_run8 : Option (Grid 11) := box17503_4_gram605_run8Rows.map Grid.ofRows
private theorem box17503_4_gram605_run8_eq : (box17503_4_gram605_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954374a19381725182a091a8a98571a4954375a174a154a143817451a251215075a853a8)) = box17503_4_gram605_run8 := by decide +kernel

private def box17503_4_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram605_run8.bind (run row17503Orientation.signs 8 0x9276928597a4954374a19381725182a091a8a98571a4954375a1))).map Grid.toRows)
private def box17503_4_gram605_run16 : Option (Grid 11) := box17503_4_gram605_run16Rows.map Grid.ofRows
private theorem box17503_4_gram605_run16_eq : (box17503_4_gram605_run8.bind (run row17503Orientation.signs 8 0x9276928597a4954374a19381725182a091a8a98571a4954375a1)) = box17503_4_gram605_run16 := by decide +kernel

private def box17503_4_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram605_run16.bind (run row17503Orientation.signs 5 0x9276928597a4954374a1))).map Grid.toRows)
private def box17503_4_gram605_run24 : Option (Grid 11) := box17503_4_gram605_run24Rows.map Grid.ofRows
private theorem box17503_4_gram605_run24_eq : (box17503_4_gram605_run16.bind (run row17503Orientation.signs 5 0x9276928597a4954374a1)) = box17503_4_gram605_run24 := by decide +kernel

private theorem box17503_4_gram605_run : box17503_4_gram604_left.bind (run row17503Orientation.signs 29 0x9276928597a4954374a19381725182a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031) = box17503_4_gram605_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276928597a4954374a19381725182a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031 box17503_4_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276928597a4954374a19381725182a091a8a98571a4954375a174a154a143817451a251215075a853a8 box17503_4_gram605_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276928597a4954374a19381725182a091a8a98571a4954375a1 box17503_4_gram605_run16_eq (box17503_4_gram605_run24_eq)))

def box17503_4_gram605 : Tree 11 := .close 29 0x9276928597a4954374a19381725182a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031
private theorem box17503_4_gram605_checked : box17503_4_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram604_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram605_run (by decide +kernel)

private def box17503_4_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram604_right.bind (run row17503Orientation.signs 8 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a174a154a192a19381438140817451a251a94153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_4_gram606_run0 : Option (Grid 11) := box17503_4_gram606_run0Rows.map Grid.ofRows
private theorem box17503_4_gram606_run0_eq : (box17503_4_gram604_right.bind (run row17503Orientation.signs 8 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a174a154a192a19381438140817451a251a94153a891a851a884a1a38184318031)) = box17503_4_gram606_run0 := by decide +kernel

private def box17503_4_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram606_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a174a154a192a19381438140817451a251))).map Grid.toRows)
private def box17503_4_gram606_run8 : Option (Grid 11) := box17503_4_gram606_run8Rows.map Grid.ofRows
private theorem box17503_4_gram606_run8_eq : (box17503_4_gram606_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a174a154a192a19381438140817451a251)) = box17503_4_gram606_run8 := by decide +kernel

private def box17503_4_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram606_run8.bind (run row17503Orientation.signs 8 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a1))).map Grid.toRows)
private def box17503_4_gram606_run16 : Option (Grid 11) := box17503_4_gram606_run16Rows.map Grid.ofRows
private theorem box17503_4_gram606_run16_eq : (box17503_4_gram606_run8.bind (run row17503Orientation.signs 8 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a1)) = box17503_4_gram606_run16 := by decide +kernel

private def box17503_4_gram606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram606_run16.bind (run row17503Orientation.signs 8 0x8051512021a9927697a491a4a2517251))).map Grid.toRows)
private def box17503_4_gram606_run24 : Option (Grid 11) := box17503_4_gram606_run24Rows.map Grid.ofRows
private theorem box17503_4_gram606_run24_eq : (box17503_4_gram606_run16.bind (run row17503Orientation.signs 8 0x8051512021a9927697a491a4a2517251)) = box17503_4_gram606_run24 := by decide +kernel

private theorem box17503_4_gram606_run : box17503_4_gram604_right.bind (run row17503Orientation.signs 32 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a174a154a192a19381438140817451a251a94153a891a851a884a1a38184318031) = box17503_4_gram606_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a174a154a192a19381438140817451a251a94153a891a851a884a1a38184318031 box17503_4_gram606_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a174a154a192a19381438140817451a251 box17503_4_gram606_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a1 box17503_4_gram606_run16_eq (box17503_4_gram606_run24_eq)))

def box17503_4_gram606 : Tree 11 := .close 32 0x8051512021a9927697a491a4a2517251a941215091a8a98571a49543504375a174a154a192a19381438140817451a251a94153a891a851a884a1a38184318031
private theorem box17503_4_gram606_checked : box17503_4_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram604_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram606_run (by decide +kernel)

def box17503_4_gram604 : Tree 11 := .split 2 0x54a151a8 1 8 (159150930339178) box17503_4_gram605 box17503_4_gram606
private theorem box17503_4_gram604_checked : box17503_4_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram603_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram604_run box17503_4_gram604_left_eq box17503_4_gram604_right_eq box17503_4_gram605_checked box17503_4_gram606_checked

private def box17503_4_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram603_right.bind (run row17503Orientation.signs 8 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a98595a850a8954354a193814381a941503153a891a851a891a451a484a1a081a371))).map Grid.toRows)
private def box17503_4_gram607_run0 : Option (Grid 11) := box17503_4_gram607_run0Rows.map Grid.ofRows
private theorem box17503_4_gram607_run0_eq : (box17503_4_gram603_right.bind (run row17503Orientation.signs 8 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a98595a850a8954354a193814381a941503153a891a851a891a451a484a1a081a371)) = box17503_4_gram607_run0 := by decide +kernel

private def box17503_4_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram607_run0.bind (run row17503Orientation.signs 8 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a98595a850a8954354a193814381a9415031))).map Grid.toRows)
private def box17503_4_gram607_run8 : Option (Grid 11) := box17503_4_gram607_run8Rows.map Grid.ofRows
private theorem box17503_4_gram607_run8_eq : (box17503_4_gram607_run0.bind (run row17503Orientation.signs 8 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a98595a850a8954354a193814381a9415031)) = box17503_4_gram607_run8 := by decide +kernel

private def box17503_4_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram607_run8.bind (run row17503Orientation.signs 8 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a985))).map Grid.toRows)
private def box17503_4_gram607_run16 : Option (Grid 11) := box17503_4_gram607_run16Rows.map Grid.ofRows
private theorem box17503_4_gram607_run16_eq : (box17503_4_gram607_run8.bind (run row17503Orientation.signs 8 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a985)) = box17503_4_gram607_run16 := by decide +kernel

private def box17503_4_gram607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram607_run16.bind (run row17503Orientation.signs 8 0x931090529031918095a8905292a19381a251))).map Grid.toRows)
private def box17503_4_gram607_run24 : Option (Grid 11) := box17503_4_gram607_run24Rows.map Grid.ofRows
private theorem box17503_4_gram607_run24_eq : (box17503_4_gram607_run16.bind (run row17503Orientation.signs 8 0x931090529031918095a8905292a19381a251)) = box17503_4_gram607_run24 := by decide +kernel

private def box17503_4_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram607_run24.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_4_gram607_run32 : Option (Grid 11) := box17503_4_gram607_run32Rows.map Grid.ofRows
private theorem box17503_4_gram607_run32_eq : (box17503_4_gram607_run24.bind (run row17503Orientation.signs 1 0x9310)) = box17503_4_gram607_run32 := by decide +kernel

private theorem box17503_4_gram607_run : box17503_4_gram603_right.bind (run row17503Orientation.signs 33 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a98595a850a8954354a193814381a941503153a891a851a891a451a484a1a081a371) = box17503_4_gram607_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a98595a850a8954354a193814381a941503153a891a851a891a451a484a1a081a371 box17503_4_gram607_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a98595a850a8954354a193814381a9415031 box17503_4_gram607_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a985 box17503_4_gram607_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x931090529031918095a8905292a19381a251 box17503_4_gram607_run24_eq (box17503_4_gram607_run32_eq))))

def box17503_4_gram607 : Tree 11 := .close 33 0x931090529031918095a8905292a19381a251a941903195a8519891a4a94191a8a98595a850a8954354a193814381a941503153a891a851a891a451a484a1a081a371
private theorem box17503_4_gram607_checked : box17503_4_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram603_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram607_run (by decide +kernel)

def box17503_4_gram603 : Tree 11 := .split 1 0x75a8 1 10 (132287420100097) box17503_4_gram604 box17503_4_gram607
private theorem box17503_4_gram603_checked : box17503_4_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram597_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram603_run box17503_4_gram603_left_eq box17503_4_gram603_right_eq box17503_4_gram604_checked box17503_4_gram607_checked

def box17503_4_gram597 : Tree 11 := .split 1 0x8031 8 10 (-106655564436006) box17503_4_gram598 box17503_4_gram603
private theorem box17503_4_gram597_checked : box17503_4_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram596_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram597_run box17503_4_gram597_left_eq box17503_4_gram597_right_eq box17503_4_gram598_checked box17503_4_gram603_checked

private def box17503_4_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram596_right.bind (run row17503Orientation.signs 8 0x954354a1503153a8519893814381a941a31091a884a1a08184318031))).map Grid.toRows)
private def box17503_4_gram608_run0 : Option (Grid 11) := box17503_4_gram608_run0Rows.map Grid.ofRows
private theorem box17503_4_gram608_run0_eq : (box17503_4_gram596_right.bind (run row17503Orientation.signs 8 0x954354a1503153a8519893814381a941a31091a884a1a08184318031)) = box17503_4_gram608_run0 := by decide +kernel

private def box17503_4_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram608_run0.bind (run row17503Orientation.signs 6 0x954354a1503153a851989381))).map Grid.toRows)
private def box17503_4_gram608_run8 : Option (Grid 11) := box17503_4_gram608_run8Rows.map Grid.ofRows
private theorem box17503_4_gram608_run8_eq : (box17503_4_gram608_run0.bind (run row17503Orientation.signs 6 0x954354a1503153a851989381)) = box17503_4_gram608_run8 := by decide +kernel

private theorem box17503_4_gram608_run : box17503_4_gram596_right.bind (run row17503Orientation.signs 14 0x954354a1503153a8519893814381a941a31091a884a1a08184318031) = box17503_4_gram608_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x954354a1503153a8519893814381a941a31091a884a1a08184318031 box17503_4_gram608_run0_eq (box17503_4_gram608_run8_eq)

private def box17503_4_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram608_run8 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram608_left : Option (Grid 11) := box17503_4_gram608_leftRows.map Grid.ofRows
private theorem box17503_4_gram608_left_eq : splitChild? row17503Orientation.signs box17503_4_gram608_run8 0 0 8 10 (-106655564436006) false = box17503_4_gram608_left := by decide +kernel

private def box17503_4_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram608_run8 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram608_right : Option (Grid 11) := box17503_4_gram608_rightRows.map Grid.ofRows
private theorem box17503_4_gram608_right_eq : splitChild? row17503Orientation.signs box17503_4_gram608_run8 0 0 8 10 (-106655564436006) true = box17503_4_gram608_right := by decide +kernel

private def box17503_4_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram608_left.bind (run row17503Orientation.signs 8 0x90767093605297a170a19381a081903150316598a198519891a495a853a891a8a985a94195a891a8))).map Grid.toRows)
private def box17503_4_gram609_run0 : Option (Grid 11) := box17503_4_gram609_run0Rows.map Grid.ofRows
private theorem box17503_4_gram609_run0_eq : (box17503_4_gram608_left.bind (run row17503Orientation.signs 8 0x90767093605297a170a19381a081903150316598a198519891a495a853a891a8a985a94195a891a8)) = box17503_4_gram609_run0 := by decide +kernel

private def box17503_4_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram609_run0.bind (run row17503Orientation.signs 8 0x90767093605297a170a19381a081903150316598a1985198))).map Grid.toRows)
private def box17503_4_gram609_run8 : Option (Grid 11) := box17503_4_gram609_run8Rows.map Grid.ofRows
private theorem box17503_4_gram609_run8_eq : (box17503_4_gram609_run0.bind (run row17503Orientation.signs 8 0x90767093605297a170a19381a081903150316598a1985198)) = box17503_4_gram609_run8 := by decide +kernel

private def box17503_4_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram609_run8.bind (run row17503Orientation.signs 4 0x90767093605297a1))).map Grid.toRows)
private def box17503_4_gram609_run16 : Option (Grid 11) := box17503_4_gram609_run16Rows.map Grid.ofRows
private theorem box17503_4_gram609_run16_eq : (box17503_4_gram609_run8.bind (run row17503Orientation.signs 4 0x90767093605297a1)) = box17503_4_gram609_run16 := by decide +kernel

private theorem box17503_4_gram609_run : box17503_4_gram608_left.bind (run row17503Orientation.signs 20 0x90767093605297a170a19381a081903150316598a198519891a495a853a891a8a985a94195a891a8) = box17503_4_gram609_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90767093605297a170a19381a081903150316598a198519891a495a853a891a8a985a94195a891a8 box17503_4_gram609_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90767093605297a170a19381a081903150316598a1985198 box17503_4_gram609_run8_eq (box17503_4_gram609_run16_eq))

def box17503_4_gram609 : Tree 11 := .close 20 0x90767093605297a170a19381a081903150316598a198519891a495a853a891a8a985a94195a891a8
private theorem box17503_4_gram609_checked : box17503_4_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram608_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram609_run (by decide +kernel)

private def box17503_4_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram608_right.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a251a941903195a8a198519891a4a94191a8a98595a850a8))).map Grid.toRows)
private def box17503_4_gram610_run0 : Option (Grid 11) := box17503_4_gram610_run0Rows.map Grid.ofRows
private theorem box17503_4_gram610_run0_eq : (box17503_4_gram608_right.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a251a941903195a8a198519891a4a94191a8a98595a850a8)) = box17503_4_gram610_run0 := by decide +kernel

private def box17503_4_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram610_run0.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a251a941903195a8))).map Grid.toRows)
private def box17503_4_gram610_run8 : Option (Grid 11) := box17503_4_gram610_run8Rows.map Grid.ofRows
private theorem box17503_4_gram610_run8_eq : (box17503_4_gram610_run0.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a251a941903195a8)) = box17503_4_gram610_run8 := by decide +kernel

private def box17503_4_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram610_run8.bind (run row17503Orientation.signs 3 0x319091309310))).map Grid.toRows)
private def box17503_4_gram610_run16 : Option (Grid 11) := box17503_4_gram610_run16Rows.map Grid.ofRows
private theorem box17503_4_gram610_run16_eq : (box17503_4_gram610_run8.bind (run row17503Orientation.signs 3 0x319091309310)) = box17503_4_gram610_run16 := by decide +kernel

private theorem box17503_4_gram610_run : box17503_4_gram608_right.bind (run row17503Orientation.signs 19 0x31909130931093a8905292a1a391a251a941903195a8a198519891a4a94191a8a98595a850a8) = box17503_4_gram610_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x31909130931093a8905292a1a391a251a941903195a8a198519891a4a94191a8a98595a850a8 box17503_4_gram610_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x31909130931093a8905292a1a391a251a941903195a8 box17503_4_gram610_run8_eq (box17503_4_gram610_run16_eq))

def box17503_4_gram610 : Tree 11 := .close 19 0x31909130931093a8905292a1a391a251a941903195a8a198519891a4a94191a8a98595a850a8
private theorem box17503_4_gram610_checked : box17503_4_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram608_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram610_run (by decide +kernel)

def box17503_4_gram608 : Tree 11 := .split 14 0x954354a1503153a8519893814381a941a31091a884a1a08184318031 8 10 (-106655564436006) box17503_4_gram609 box17503_4_gram610
private theorem box17503_4_gram608_checked : box17503_4_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram596_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram608_run box17503_4_gram608_left_eq box17503_4_gram608_right_eq box17503_4_gram609_checked box17503_4_gram610_checked

def box17503_4_gram596 : Tree 11 := .split 3 0x91a451a4a371 1 8 (171556306646228) box17503_4_gram597 box17503_4_gram608
private theorem box17503_4_gram596_checked : box17503_4_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram568_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram596_run box17503_4_gram596_left_eq box17503_4_gram596_right_eq box17503_4_gram597_checked box17503_4_gram608_checked

def box17503_4_gram568 : Tree 11 := .split 0 0x0 1 10 (119471492268051) box17503_4_gram569 box17503_4_gram596
theorem box17503_4_gram568_checked : box17503_4_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram540_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram568_run box17503_4_gram568_left_eq box17503_4_gram568_right_eq box17503_4_gram569_checked box17503_4_gram596_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
