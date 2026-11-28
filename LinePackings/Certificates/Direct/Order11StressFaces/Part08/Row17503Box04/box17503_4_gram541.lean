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
private def box17503_4_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram540_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_4_gram541_run0 : Option (Grid 11) := box17503_4_gram541_run0Rows.map Grid.ofRows
private theorem box17503_4_gram541_run0_eq : (box17503_4_gram540_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_4_gram541_run0 := by decide +kernel

private theorem box17503_4_gram541_run : box17503_4_gram540_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_4_gram541_run0 :=
  box17503_4_gram541_run0_eq

private def box17503_4_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram541_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram541_left : Option (Grid 11) := box17503_4_gram541_leftRows.map Grid.ofRows
private theorem box17503_4_gram541_left_eq : splitChild? row17503Orientation.signs box17503_4_gram541_run0 0 0 1 10 (119471492268051) false = box17503_4_gram541_left := by decide +kernel

private def box17503_4_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram541_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram541_right : Option (Grid 11) := box17503_4_gram541_rightRows.map Grid.ofRows
private theorem box17503_4_gram541_right_eq : splitChild? row17503Orientation.signs box17503_4_gram541_run0 0 0 1 10 (119471492268051) true = box17503_4_gram541_right := by decide +kernel

private theorem box17503_4_gram542_run : box17503_4_gram541_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram541_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram541_left

private def box17503_4_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram541_left 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram542_left : Option (Grid 11) := box17503_4_gram542_leftRows.map Grid.ofRows
private theorem box17503_4_gram542_left_eq : splitChild? row17503Orientation.signs box17503_4_gram541_left 0 0 1 8 (171556306646228) false = box17503_4_gram542_left := by decide +kernel

private def box17503_4_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram541_left 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram542_right : Option (Grid 11) := box17503_4_gram542_rightRows.map Grid.ofRows
private theorem box17503_4_gram542_right_eq : splitChild? row17503Orientation.signs box17503_4_gram541_left 0 0 1 8 (171556306646228) true = box17503_4_gram542_right := by decide +kernel

private def box17503_4_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram542_left.bind (run row17503Orientation.signs 3 0x75a851a88031))).map Grid.toRows)
private def box17503_4_gram543_run0 : Option (Grid 11) := box17503_4_gram543_run0Rows.map Grid.ofRows
private theorem box17503_4_gram543_run0_eq : (box17503_4_gram542_left.bind (run row17503Orientation.signs 3 0x75a851a88031)) = box17503_4_gram543_run0 := by decide +kernel

private theorem box17503_4_gram543_run : box17503_4_gram542_left.bind (run row17503Orientation.signs 3 0x75a851a88031) = box17503_4_gram543_run0 :=
  box17503_4_gram543_run0_eq

private def box17503_4_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram543_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram543_left : Option (Grid 11) := box17503_4_gram543_leftRows.map Grid.ofRows
private theorem box17503_4_gram543_left_eq : splitChild? row17503Orientation.signs box17503_4_gram543_run0 0 0 1 10 (106655564436005) false = box17503_4_gram543_left := by decide +kernel

private def box17503_4_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram543_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram543_right : Option (Grid 11) := box17503_4_gram543_rightRows.map Grid.ofRows
private theorem box17503_4_gram543_right_eq : splitChild? row17503Orientation.signs box17503_4_gram543_run0 0 0 1 10 (106655564436005) true = box17503_4_gram543_right := by decide +kernel

private def box17503_4_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram543_left.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_4_gram544_run0 : Option (Grid 11) := box17503_4_gram544_run0Rows.map Grid.ofRows
private theorem box17503_4_gram544_run0_eq : (box17503_4_gram543_left.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_4_gram544_run0 := by decide +kernel

private theorem box17503_4_gram544_run : box17503_4_gram543_left.bind (run row17503Orientation.signs 1 0x75a1) = box17503_4_gram544_run0 :=
  box17503_4_gram544_run0_eq

private def box17503_4_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram544_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram544_left : Option (Grid 11) := box17503_4_gram544_leftRows.map Grid.ofRows
private theorem box17503_4_gram544_left_eq : splitChild? row17503Orientation.signs box17503_4_gram544_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram544_left := by decide +kernel

private def box17503_4_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram544_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram544_right : Option (Grid 11) := box17503_4_gram544_rightRows.map Grid.ofRows
private theorem box17503_4_gram544_right_eq : splitChild? row17503Orientation.signs box17503_4_gram544_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram544_right := by decide +kernel

private def box17503_4_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram544_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a8a28584a1a381))).map Grid.toRows)
private def box17503_4_gram545_run0 : Option (Grid 11) := box17503_4_gram545_run0Rows.map Grid.ofRows
private theorem box17503_4_gram545_run0_eq : (box17503_4_gram544_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a8a28584a1a381)) = box17503_4_gram545_run0 := by decide +kernel

private def box17503_4_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram545_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_4_gram545_run8 : Option (Grid 11) := box17503_4_gram545_run8Rows.map Grid.ofRows
private theorem box17503_4_gram545_run8_eq : (box17503_4_gram545_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_4_gram545_run8 := by decide +kernel

private theorem box17503_4_gram545_run : box17503_4_gram544_left.bind (run row17503Orientation.signs 9 0x97a154a1a94153a891a851a8a28584a1a381) = box17503_4_gram545_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a154a1a94153a891a851a8a28584a1a381 box17503_4_gram545_run0_eq (box17503_4_gram545_run8_eq)

private def box17503_4_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram545_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram545_left : Option (Grid 11) := box17503_4_gram545_leftRows.map Grid.ofRows
private theorem box17503_4_gram545_left_eq : splitChild? row17503Orientation.signs box17503_4_gram545_run8 0 0 1 8 (159150930339178) false = box17503_4_gram545_left := by decide +kernel

private def box17503_4_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram545_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram545_right : Option (Grid 11) := box17503_4_gram545_rightRows.map Grid.ofRows
private theorem box17503_4_gram545_right_eq : splitChild? row17503Orientation.signs box17503_4_gram545_run8 0 0 1 8 (159150930339178) true = box17503_4_gram545_right := by decide +kernel

private def box17503_4_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram545_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a075a1a081a251a03151a851989543a381938143818031))).map Grid.toRows)
private def box17503_4_gram546_run0 : Option (Grid 11) := box17503_4_gram546_run0Rows.map Grid.ofRows
private theorem box17503_4_gram546_run0_eq : (box17503_4_gram545_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a075a1a081a251a03151a851989543a381938143818031)) = box17503_4_gram546_run0 := by decide +kernel

private def box17503_4_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram546_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a075a1a081a251))).map Grid.toRows)
private def box17503_4_gram546_run8 : Option (Grid 11) := box17503_4_gram546_run8Rows.map Grid.ofRows
private theorem box17503_4_gram546_run8_eq : (box17503_4_gram546_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a075a1a081a251)) = box17503_4_gram546_run8 := by decide +kernel

private def box17503_4_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram546_run8.bind (run row17503Orientation.signs 5 0x21a921a772969276a285))).map Grid.toRows)
private def box17503_4_gram546_run16 : Option (Grid 11) := box17503_4_gram546_run16Rows.map Grid.ofRows
private theorem box17503_4_gram546_run16_eq : (box17503_4_gram546_run8.bind (run row17503Orientation.signs 5 0x21a921a772969276a285)) = box17503_4_gram546_run16 := by decide +kernel

private theorem box17503_4_gram546_run : box17503_4_gram545_left.bind (run row17503Orientation.signs 21 0x21a921a772969276a28592a1a251725182a021a075a1a081a251a03151a851989543a381938143818031) = box17503_4_gram546_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a921a772969276a28592a1a251725182a021a075a1a081a251a03151a851989543a381938143818031 box17503_4_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a772969276a28592a1a251725182a021a075a1a081a251 box17503_4_gram546_run8_eq (box17503_4_gram546_run16_eq))

def box17503_4_gram546 : Tree 11 := .close 21 0x21a921a772969276a28592a1a251725182a021a075a1a081a251a03151a851989543a381938143818031
private theorem box17503_4_gram546_checked : box17503_4_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram545_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram546_run (by decide +kernel)

private def box17503_4_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram545_right.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_4_gram547_run0 : Option (Grid 11) := box17503_4_gram547_run0Rows.map Grid.ofRows
private theorem box17503_4_gram547_run0_eq : (box17503_4_gram545_right.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031)) = box17503_4_gram547_run0 := by decide +kernel

private def box17503_4_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram547_run0.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a041403191a851a8519871a49184748371839543))).map Grid.toRows)
private def box17503_4_gram547_run8 : Option (Grid 11) := box17503_4_gram547_run8Rows.map Grid.ofRows
private theorem box17503_4_gram547_run8_eq : (box17503_4_gram547_run0.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a041403191a851a8519871a49184748371839543)) = box17503_4_gram547_run8 := by decide +kernel

private def box17503_4_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram547_run8.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a0414031))).map Grid.toRows)
private def box17503_4_gram547_run16 : Option (Grid 11) := box17503_4_gram547_run16Rows.map Grid.ofRows
private theorem box17503_4_gram547_run16_eq : (box17503_4_gram547_run8.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a0414031)) = box17503_4_gram547_run16 := by decide +kernel

private def box17503_4_gram547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram547_run16.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a1))).map Grid.toRows)
private def box17503_4_gram547_run24 : Option (Grid 11) := box17503_4_gram547_run24Rows.map Grid.ofRows
private theorem box17503_4_gram547_run24_eq : (box17503_4_gram547_run16.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a1)) = box17503_4_gram547_run24 := by decide +kernel

private def box17503_4_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram547_run24.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a341))).map Grid.toRows)
private def box17503_4_gram547_run32 : Option (Grid 11) := box17503_4_gram547_run32Rows.map Grid.ofRows
private theorem box17503_4_gram547_run32_eq : (box17503_4_gram547_run24.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a341)) = box17503_4_gram547_run32 := by decide +kernel

private def box17503_4_gram547_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram547_run32.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a9))).map Grid.toRows)
private def box17503_4_gram547_run40 : Option (Grid 11) := box17503_4_gram547_run40Rows.map Grid.ofRows
private theorem box17503_4_gram547_run40_eq : (box17503_4_gram547_run32.bind (run row17503Orientation.signs 8 0x42934253924354a142a1a210321021a9)) = box17503_4_gram547_run40 := by decide +kernel

private theorem box17503_4_gram547_run : box17503_4_gram545_right.bind (run row17503Orientation.signs 48 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031) = box17503_4_gram547_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031 box17503_4_gram547_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a041403191a851a8519871a49184748371839543 box17503_4_gram547_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a0414031 box17503_4_gram547_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a1 box17503_4_gram547_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a341 box17503_4_gram547_run32_eq (box17503_4_gram547_run40_eq)))))

def box17503_4_gram547 : Tree 11 := .close 48 0x42934253924354a142a1a210321021a953a84296927697a1a25172514251a34121a0519864a771a47183954387a175a174a154a192a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031
private theorem box17503_4_gram547_checked : box17503_4_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram545_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram547_run (by decide +kernel)

def box17503_4_gram545 : Tree 11 := .split 9 0x97a154a1a94153a891a851a8a28584a1a381 1 8 (159150930339178) box17503_4_gram546 box17503_4_gram547
private theorem box17503_4_gram545_checked : box17503_4_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram544_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram545_run box17503_4_gram545_left_eq box17503_4_gram545_right_eq box17503_4_gram546_checked box17503_4_gram547_checked

private def box17503_4_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram544_right.bind (run row17503Orientation.signs 8 0xa0419031403193814381a94191a884a1))).map Grid.toRows)
private def box17503_4_gram548_run0 : Option (Grid 11) := box17503_4_gram548_run0Rows.map Grid.ofRows
private theorem box17503_4_gram548_run0_eq : (box17503_4_gram544_right.bind (run row17503Orientation.signs 8 0xa0419031403193814381a94191a884a1)) = box17503_4_gram548_run0 := by decide +kernel

private theorem box17503_4_gram548_run : box17503_4_gram544_right.bind (run row17503Orientation.signs 8 0xa0419031403193814381a94191a884a1) = box17503_4_gram548_run0 :=
  box17503_4_gram548_run0_eq

private def box17503_4_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram548_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram548_left : Option (Grid 11) := box17503_4_gram548_leftRows.map Grid.ofRows
private theorem box17503_4_gram548_left_eq : splitChild? row17503Orientation.signs box17503_4_gram548_run0 0 0 1 8 (159150930339178) false = box17503_4_gram548_left := by decide +kernel

private def box17503_4_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram548_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram548_right : Option (Grid 11) := box17503_4_gram548_rightRows.map Grid.ofRows
private theorem box17503_4_gram548_right_eq : splitChild? row17503Orientation.signs box17503_4_gram548_run0 0 0 1 8 (159150930339178) true = box17503_4_gram548_right := by decide +kernel

private def box17503_4_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram548_left.bind (run row17503Orientation.signs 8 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381a25182a0a980215053a851a850a89184908487a384a190a1a381a08140818031))).map Grid.toRows)
private def box17503_4_gram549_run0 : Option (Grid 11) := box17503_4_gram549_run0Rows.map Grid.ofRows
private theorem box17503_4_gram549_run0_eq : (box17503_4_gram548_left.bind (run row17503Orientation.signs 8 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381a25182a0a980215053a851a850a89184908487a384a190a1a381a08140818031)) = box17503_4_gram549_run0 := by decide +kernel

private def box17503_4_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram549_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381a25182a0a980215053a851a850a89184))).map Grid.toRows)
private def box17503_4_gram549_run8 : Option (Grid 11) := box17503_4_gram549_run8Rows.map Grid.ofRows
private theorem box17503_4_gram549_run8_eq : (box17503_4_gram549_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381a25182a0a980215053a851a850a89184)) = box17503_4_gram549_run8 := by decide +kernel

private def box17503_4_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram549_run8.bind (run row17503Orientation.signs 8 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381))).map Grid.toRows)
private def box17503_4_gram549_run16 : Option (Grid 11) := box17503_4_gram549_run16Rows.map Grid.ofRows
private theorem box17503_4_gram549_run16_eq : (box17503_4_gram549_run8.bind (run row17503Orientation.signs 8 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381)) = box17503_4_gram549_run16 := by decide +kernel

private def box17503_4_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram549_run16.bind (run row17503Orientation.signs 8 0x321021a932a882a721a772969276a985a285))).map Grid.toRows)
private def box17503_4_gram549_run24 : Option (Grid 11) := box17503_4_gram549_run24Rows.map Grid.ofRows
private theorem box17503_4_gram549_run24_eq : (box17503_4_gram549_run16.bind (run row17503Orientation.signs 8 0x321021a932a882a721a772969276a985a285)) = box17503_4_gram549_run24 := by decide +kernel

private def box17503_4_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram549_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_4_gram549_run32 : Option (Grid 11) := box17503_4_gram549_run32Rows.map Grid.ofRows
private theorem box17503_4_gram549_run32_eq : (box17503_4_gram549_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_4_gram549_run32 := by decide +kernel

private theorem box17503_4_gram549_run : box17503_4_gram548_left.bind (run row17503Orientation.signs 33 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381a25182a0a980215053a851a850a89184908487a384a190a1a381a08140818031) = box17503_4_gram549_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381a25182a0a980215053a851a850a89184908487a384a190a1a381a08140818031 box17503_4_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381a25182a0a980215053a851a850a89184 box17503_4_gram549_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381 box17503_4_gram549_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a932a882a721a772969276a985a285 box17503_4_gram549_run24_eq (box17503_4_gram549_run32_eq))))

def box17503_4_gram549 : Tree 11 := .close 33 0x321021a932a882a721a772969276a985a285954397a187a154a192a172a193814381a25182a0a980215053a851a850a89184908487a384a190a1a381a08140818031
private theorem box17503_4_gram549_checked : box17503_4_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram548_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram549_run (by decide +kernel)

private def box17503_4_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram548_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a8a9859543504375a174a154a1403151a8519871a47453954354a19381438153a851a884a1a381))).map Grid.toRows)
private def box17503_4_gram550_run0 : Option (Grid 11) := box17503_4_gram550_run0Rows.map Grid.ofRows
private theorem box17503_4_gram550_run0_eq : (box17503_4_gram548_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a8a9859543504375a174a154a1403151a8519871a47453954354a19381438153a851a884a1a381)) = box17503_4_gram550_run0 := by decide +kernel

private def box17503_4_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram550_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a8a9859543504375a174a154a1403151a8519871a47453))).map Grid.toRows)
private def box17503_4_gram550_run8 : Option (Grid 11) := box17503_4_gram550_run8Rows.map Grid.ofRows
private theorem box17503_4_gram550_run8_eq : (box17503_4_gram550_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a8a9859543504375a174a154a1403151a8519871a47453)) = box17503_4_gram550_run8 := by decide +kernel

private def box17503_4_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram550_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a8a98595435043))).map Grid.toRows)
private def box17503_4_gram550_run16 : Option (Grid 11) := box17503_4_gram550_run16Rows.map Grid.ofRows
private theorem box17503_4_gram550_run16_eq : (box17503_4_gram550_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a8a98595435043)) = box17503_4_gram550_run16 := by decide +kernel

private def box17503_4_gram550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram550_run16.bind (run row17503Orientation.signs 4 0x512021a9927697a4))).map Grid.toRows)
private def box17503_4_gram550_run24 : Option (Grid 11) := box17503_4_gram550_run24Rows.map Grid.ofRows
private theorem box17503_4_gram550_run24_eq : (box17503_4_gram550_run16.bind (run row17503Orientation.signs 4 0x512021a9927697a4)) = box17503_4_gram550_run24 := by decide +kernel

private theorem box17503_4_gram550_run : box17503_4_gram548_right.bind (run row17503Orientation.signs 28 0x512021a9927697a491a4a2517251a94191a8a9859543504375a174a154a1403151a8519871a47453954354a19381438153a851a884a1a381) = box17503_4_gram550_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x512021a9927697a491a4a2517251a94191a8a9859543504375a174a154a1403151a8519871a47453954354a19381438153a851a884a1a381 box17503_4_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x512021a9927697a491a4a2517251a94191a8a9859543504375a174a154a1403151a8519871a47453 box17503_4_gram550_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x512021a9927697a491a4a2517251a94191a8a98595435043 box17503_4_gram550_run16_eq (box17503_4_gram550_run24_eq)))

def box17503_4_gram550 : Tree 11 := .close 28 0x512021a9927697a491a4a2517251a94191a8a9859543504375a174a154a1403151a8519871a47453954354a19381438153a851a884a1a381
private theorem box17503_4_gram550_checked : box17503_4_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram548_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram550_run (by decide +kernel)

def box17503_4_gram548 : Tree 11 := .split 8 0xa0419031403193814381a94191a884a1 1 8 (159150930339178) box17503_4_gram549 box17503_4_gram550
private theorem box17503_4_gram548_checked : box17503_4_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram544_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram548_run box17503_4_gram548_left_eq box17503_4_gram548_right_eq box17503_4_gram549_checked box17503_4_gram550_checked

def box17503_4_gram544 : Tree 11 := .split 1 0x75a1 8 10 (-132287420100098) box17503_4_gram545 box17503_4_gram548
private theorem box17503_4_gram544_checked : box17503_4_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram543_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram544_run box17503_4_gram544_left_eq box17503_4_gram544_right_eq box17503_4_gram545_checked box17503_4_gram548_checked

private def box17503_4_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram543_right.bind (run row17503Orientation.signs 4 0x438191a451a484a1))).map Grid.toRows)
private def box17503_4_gram551_run0 : Option (Grid 11) := box17503_4_gram551_run0Rows.map Grid.ofRows
private theorem box17503_4_gram551_run0_eq : (box17503_4_gram543_right.bind (run row17503Orientation.signs 4 0x438191a451a484a1)) = box17503_4_gram551_run0 := by decide +kernel

private theorem box17503_4_gram551_run : box17503_4_gram543_right.bind (run row17503Orientation.signs 4 0x438191a451a484a1) = box17503_4_gram551_run0 :=
  box17503_4_gram551_run0_eq

private def box17503_4_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram551_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram551_left : Option (Grid 11) := box17503_4_gram551_leftRows.map Grid.ofRows
private theorem box17503_4_gram551_left_eq : splitChild? row17503Orientation.signs box17503_4_gram551_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram551_left := by decide +kernel

private def box17503_4_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram551_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram551_right : Option (Grid 11) := box17503_4_gram551_rightRows.map Grid.ofRows
private theorem box17503_4_gram551_right_eq : splitChild? row17503Orientation.signs box17503_4_gram551_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram551_right := by decide +kernel

private def box17503_4_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram551_left.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a190a193814381a941903153a891a851a8a2857483718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_4_gram552_run0 : Option (Grid 11) := box17503_4_gram552_run0Rows.map Grid.ofRows
private theorem box17503_4_gram552_run0_eq : (box17503_4_gram551_left.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a190a193814381a941903153a891a851a8a2857483718387a184a140a1a381a081)) = box17503_4_gram552_run0 := by decide +kernel

private def box17503_4_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram552_run0.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a190a193814381a941903153a891a851a8))).map Grid.toRows)
private def box17503_4_gram552_run8 : Option (Grid 11) := box17503_4_gram552_run8Rows.map Grid.ofRows
private theorem box17503_4_gram552_run8_eq : (box17503_4_gram552_run0.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a190a193814381a941903153a891a851a8)) = box17503_4_gram552_run8 := by decide +kernel

private def box17503_4_gram552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram552_run8.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a1))).map Grid.toRows)
private def box17503_4_gram552_run16 : Option (Grid 11) := box17503_4_gram552_run16Rows.map Grid.ofRows
private theorem box17503_4_gram552_run16_eq : (box17503_4_gram552_run8.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a1)) = box17503_4_gram552_run16 := by decide +kernel

private def box17503_4_gram552_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram552_run16.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a1))).map Grid.toRows)
private def box17503_4_gram552_run24 : Option (Grid 11) := box17503_4_gram552_run24Rows.map Grid.ofRows
private theorem box17503_4_gram552_run24_eq : (box17503_4_gram552_run16.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a1)) = box17503_4_gram552_run24 := by decide +kernel

private def box17503_4_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram552_run24.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a371))).map Grid.toRows)
private def box17503_4_gram552_run32 : Option (Grid 11) := box17503_4_gram552_run32Rows.map Grid.ofRows
private theorem box17503_4_gram552_run32_eq : (box17503_4_gram552_run24.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a371)) = box17503_4_gram552_run32 := by decide +kernel

private def box17503_4_gram552_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram552_run32.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a165717251))).map Grid.toRows)
private def box17503_4_gram552_run40 : Option (Grid 11) := box17503_4_gram552_run40Rows.map Grid.ofRows
private theorem box17503_4_gram552_run40_eq : (box17503_4_gram552_run32.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a165717251)) = box17503_4_gram552_run40 := by decide +kernel

private def box17503_4_gram552_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram552_run40.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a95098429692769062605265717251))).map Grid.toRows)
private def box17503_4_gram552_run48 : Option (Grid 11) := box17503_4_gram552_run48Rows.map Grid.ofRows
private theorem box17503_4_gram552_run48_eq : (box17503_4_gram552_run40.bind (run row17503Orientation.signs 8 0x42934253924354a142515120321021a95098429692769062605265717251)) = box17503_4_gram552_run48 := by decide +kernel

private def box17503_4_gram552_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram552_run48.bind (run row17503Orientation.signs 7 0x42934253924354a1425151203210))).map Grid.toRows)
private def box17503_4_gram552_run56 : Option (Grid 11) := box17503_4_gram552_run56Rows.map Grid.ofRows
private theorem box17503_4_gram552_run56_eq : (box17503_4_gram552_run48.bind (run row17503Orientation.signs 7 0x42934253924354a1425151203210)) = box17503_4_gram552_run56 := by decide +kernel

private theorem box17503_4_gram552_run : box17503_4_gram551_left.bind (run row17503Orientation.signs 63 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a190a193814381a941903153a891a851a8a2857483718387a184a140a1a381a081) = box17503_4_gram552_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a190a193814381a941903153a891a851a8a2857483718387a184a140a1a381a081 box17503_4_gram552_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a190a193814381a941903153a891a851a8 box17503_4_gram552_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a1 box17503_4_gram552_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a1 box17503_4_gram552_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a371 box17503_4_gram552_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a165717251 box17503_4_gram552_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x42934253924354a142515120321021a95098429692769062605265717251 box17503_4_gram552_run48_eq (box17503_4_gram552_run56_eq)))))))

def box17503_4_gram552 : Tree 11 := .close 63 0x42934253924354a142515120321021a950984296927690626052657172516120927661945043605275a16571725153a8519864a7619497a175a174a1a37195a8519864a77183954387a174a154a14031519871a49543504374a154a192a190a193814381a941903153a891a851a8a2857483718387a184a140a1a381a081
private theorem box17503_4_gram552_checked : box17503_4_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram551_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram552_run (by decide +kernel)

private def box17503_4_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram551_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381))).map Grid.toRows)
private def box17503_4_gram553_run0 : Option (Grid 11) := box17503_4_gram553_run0Rows.map Grid.ofRows
private theorem box17503_4_gram553_run0_eq : (box17503_4_gram551_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381)) = box17503_4_gram553_run0 := by decide +kernel

private theorem box17503_4_gram553_run : box17503_4_gram551_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381) = box17503_4_gram553_run0 :=
  box17503_4_gram553_run0_eq

private def box17503_4_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram553_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram553_left : Option (Grid 11) := box17503_4_gram553_leftRows.map Grid.ofRows
private theorem box17503_4_gram553_left_eq : splitChild? row17503Orientation.signs box17503_4_gram553_run0 0 0 1 8 (159150930339178) false = box17503_4_gram553_left := by decide +kernel

private def box17503_4_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram553_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram553_right : Option (Grid 11) := box17503_4_gram553_rightRows.map Grid.ofRows
private theorem box17503_4_gram553_right_eq : splitChild? row17503Orientation.signs box17503_4_gram553_run0 0 0 1 8 (159150930339178) true = box17503_4_gram553_right := by decide +kernel

private def box17503_4_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram553_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a497a17251a94182a021a091a8a985954375a154a1a081a251a03151a851989543a38193818031))).map Grid.toRows)
private def box17503_4_gram554_run0 : Option (Grid 11) := box17503_4_gram554_run0Rows.map Grid.ofRows
private theorem box17503_4_gram554_run0_eq : (box17503_4_gram553_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a497a17251a94182a021a091a8a985954375a154a1a081a251a03151a851989543a38193818031)) = box17503_4_gram554_run0 := by decide +kernel

private def box17503_4_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram554_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a497a17251a94182a021a091a8a985954375a154a1a081))).map Grid.toRows)
private def box17503_4_gram554_run8 : Option (Grid 11) := box17503_4_gram554_run8Rows.map Grid.ofRows
private theorem box17503_4_gram554_run8_eq : (box17503_4_gram554_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a497a17251a94182a021a091a8a985954375a154a1a081)) = box17503_4_gram554_run8 := by decide +kernel

private def box17503_4_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram554_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a497a17251a941))).map Grid.toRows)
private def box17503_4_gram554_run16 : Option (Grid 11) := box17503_4_gram554_run16Rows.map Grid.ofRows
private theorem box17503_4_gram554_run16_eq : (box17503_4_gram554_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a497a17251a941)) = box17503_4_gram554_run16 := by decide +kernel

private def box17503_4_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram554_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_4_gram554_run24 : Option (Grid 11) := box17503_4_gram554_run24Rows.map Grid.ofRows
private theorem box17503_4_gram554_run24_eq : (box17503_4_gram554_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_4_gram554_run24 := by decide +kernel

private theorem box17503_4_gram554_run : box17503_4_gram553_left.bind (run row17503Orientation.signs 25 0x321032a921a99276a28591a497a17251a94182a021a091a8a985954375a154a1a081a251a03151a851989543a38193818031) = box17503_4_gram554_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a99276a28591a497a17251a94182a021a091a8a985954375a154a1a081a251a03151a851989543a38193818031 box17503_4_gram554_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a99276a28591a497a17251a94182a021a091a8a985954375a154a1a081 box17503_4_gram554_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a99276a28591a497a17251a941 box17503_4_gram554_run16_eq (box17503_4_gram554_run24_eq)))

def box17503_4_gram554 : Tree 11 := .close 25 0x321032a921a99276a28591a497a17251a94182a021a091a8a985954375a154a1a081a251a03151a851989543a38193818031
private theorem box17503_4_gram554_checked : box17503_4_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram553_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram554_run (by decide +kernel)

private def box17503_4_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram553_right.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a154a192a153a891a851a8519874837183954387a184a1a981a381938143818431))).map Grid.toRows)
private def box17503_4_gram555_run0 : Option (Grid 11) := box17503_4_gram555_run0Rows.map Grid.ofRows
private theorem box17503_4_gram555_run0_eq : (box17503_4_gram553_right.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a154a192a153a891a851a8519874837183954387a184a1a981a381938143818431)) = box17503_4_gram555_run0 := by decide +kernel

private def box17503_4_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram555_run0.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a154a192a153a891a851a8519874837183))).map Grid.toRows)
private def box17503_4_gram555_run8 : Option (Grid 11) := box17503_4_gram555_run8Rows.map Grid.ofRows
private theorem box17503_4_gram555_run8_eq : (box17503_4_gram555_run0.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a154a192a153a891a851a8519874837183)) = box17503_4_gram555_run8 := by decide +kernel

private def box17503_4_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram555_run8.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a1))).map Grid.toRows)
private def box17503_4_gram555_run16 : Option (Grid 11) := box17503_4_gram555_run16Rows.map Grid.ofRows
private theorem box17503_4_gram555_run16_eq : (box17503_4_gram555_run8.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a1)) = box17503_4_gram555_run16 := by decide +kernel

private def box17503_4_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram555_run16.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a941))).map Grid.toRows)
private def box17503_4_gram555_run24 : Option (Grid 11) := box17503_4_gram555_run24Rows.map Grid.ofRows
private theorem box17503_4_gram555_run24_eq : (box17503_4_gram555_run16.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a941)) = box17503_4_gram555_run24 := by decide +kernel

private def box17503_4_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram555_run24.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296))).map Grid.toRows)
private def box17503_4_gram555_run32 : Option (Grid 11) := box17503_4_gram555_run32Rows.map Grid.ofRows
private theorem box17503_4_gram555_run32_eq : (box17503_4_gram555_run24.bind (run row17503Orientation.signs 8 0x42939253425354a192a193812130321021a995a84296)) = box17503_4_gram555_run32 := by decide +kernel

private def box17503_4_gram555_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram555_run32.bind (run row17503Orientation.signs 3 0x429392534253))).map Grid.toRows)
private def box17503_4_gram555_run40 : Option (Grid 11) := box17503_4_gram555_run40Rows.map Grid.ofRows
private theorem box17503_4_gram555_run40_eq : (box17503_4_gram555_run32.bind (run row17503Orientation.signs 3 0x429392534253)) = box17503_4_gram555_run40 := by decide +kernel

private theorem box17503_4_gram555_run : box17503_4_gram553_right.bind (run row17503Orientation.signs 43 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a154a192a153a891a851a8519874837183954387a184a1a981a381938143818431) = box17503_4_gram555_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a154a192a153a891a851a8519874837183954387a184a1a981a381938143818431 box17503_4_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a154a192a153a891a851a8519874837183 box17503_4_gram555_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a1 box17503_4_gram555_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a941 box17503_4_gram555_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x42939253425354a192a193812130321021a995a84296 box17503_4_gram555_run32_eq (box17503_4_gram555_run40_eq)))))

def box17503_4_gram555 : Tree 11 := .close 43 0x42939253425354a192a193812130321021a995a84296927697a491a474a1a25172514251a94191a8519864a7a98571a4954375a174a154a192a153a891a851a8519874837183954387a184a1a981a381938143818431
private theorem box17503_4_gram555_checked : box17503_4_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram553_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram555_run (by decide +kernel)

def box17503_4_gram553 : Tree 11 := .split 5 0x54a153a891a851a8a381 1 8 (159150930339178) box17503_4_gram554 box17503_4_gram555
private theorem box17503_4_gram553_checked : box17503_4_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram551_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram553_run box17503_4_gram553_left_eq box17503_4_gram553_right_eq box17503_4_gram554_checked box17503_4_gram555_checked

def box17503_4_gram551 : Tree 11 := .split 4 0x438191a451a484a1 8 10 (-132287420100098) box17503_4_gram552 box17503_4_gram553
private theorem box17503_4_gram551_checked : box17503_4_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram543_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram551_run box17503_4_gram551_left_eq box17503_4_gram551_right_eq box17503_4_gram552_checked box17503_4_gram553_checked

def box17503_4_gram543 : Tree 11 := .split 3 0x75a851a88031 1 10 (106655564436005) box17503_4_gram544 box17503_4_gram551
private theorem box17503_4_gram543_checked : box17503_4_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram542_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram543_run box17503_4_gram543_left_eq box17503_4_gram543_right_eq box17503_4_gram544_checked box17503_4_gram551_checked

private def box17503_4_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram542_right.bind (run row17503Orientation.signs 7 0x53a8a31075a851a8a08184318031))).map Grid.toRows)
private def box17503_4_gram556_run0 : Option (Grid 11) := box17503_4_gram556_run0Rows.map Grid.ofRows
private theorem box17503_4_gram556_run0_eq : (box17503_4_gram542_right.bind (run row17503Orientation.signs 7 0x53a8a31075a851a8a08184318031)) = box17503_4_gram556_run0 := by decide +kernel

private theorem box17503_4_gram556_run : box17503_4_gram542_right.bind (run row17503Orientation.signs 7 0x53a8a31075a851a8a08184318031) = box17503_4_gram556_run0 :=
  box17503_4_gram556_run0_eq

private def box17503_4_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram556_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram556_left : Option (Grid 11) := box17503_4_gram556_leftRows.map Grid.ofRows
private theorem box17503_4_gram556_left_eq : splitChild? row17503Orientation.signs box17503_4_gram556_run0 0 0 1 10 (106655564436005) false = box17503_4_gram556_left := by decide +kernel

private def box17503_4_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram556_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram556_right : Option (Grid 11) := box17503_4_gram556_rightRows.map Grid.ofRows
private theorem box17503_4_gram556_right_eq : splitChild? row17503Orientation.signs box17503_4_gram556_run0 0 0 1 10 (106655564436005) true = box17503_4_gram556_right := by decide +kernel

private def box17503_4_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram556_left.bind (run row17503Orientation.signs 8 0xa0414031504354a1438151a875a184a140a1))).map Grid.toRows)
private def box17503_4_gram557_run0 : Option (Grid 11) := box17503_4_gram557_run0Rows.map Grid.ofRows
private theorem box17503_4_gram557_run0_eq : (box17503_4_gram556_left.bind (run row17503Orientation.signs 8 0xa0414031504354a1438151a875a184a140a1)) = box17503_4_gram557_run0 := by decide +kernel

private def box17503_4_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram557_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_4_gram557_run8 : Option (Grid 11) := box17503_4_gram557_run8Rows.map Grid.ofRows
private theorem box17503_4_gram557_run8_eq : (box17503_4_gram557_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram557_run8 := by decide +kernel

private theorem box17503_4_gram557_run : box17503_4_gram556_left.bind (run row17503Orientation.signs 9 0xa0414031504354a1438151a875a184a140a1) = box17503_4_gram557_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0414031504354a1438151a875a184a140a1 box17503_4_gram557_run0_eq (box17503_4_gram557_run8_eq)

private def box17503_4_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram557_run8 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram557_left : Option (Grid 11) := box17503_4_gram557_leftRows.map Grid.ofRows
private theorem box17503_4_gram557_left_eq : splitChild? row17503Orientation.signs box17503_4_gram557_run8 0 0 8 10 (-132287420100098) false = box17503_4_gram557_left := by decide +kernel

private def box17503_4_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram557_run8 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram557_right : Option (Grid 11) := box17503_4_gram557_rightRows.map Grid.ofRows
private theorem box17503_4_gram557_right_eq : splitChild? row17503Orientation.signs box17503_4_gram557_run8 0 0 8 10 (-132287420100098) true = box17503_4_gram557_right := by decide +kernel

private def box17503_4_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram557_left.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a5954397a154a192a193814381a94121a0a310a21053a891a851a8a28584a1a381a081))).map Grid.toRows)
private def box17503_4_gram558_run0 : Option (Grid 11) := box17503_4_gram558_run0Rows.map Grid.ofRows
private theorem box17503_4_gram558_run0_eq : (box17503_4_gram557_left.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a5954397a154a192a193814381a94121a0a310a21053a891a851a8a28584a1a381a081)) = box17503_4_gram558_run0 := by decide +kernel

private def box17503_4_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram558_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a5954397a154a192a193814381a94121a0a310))).map Grid.toRows)
private def box17503_4_gram558_run8 : Option (Grid 11) := box17503_4_gram558_run8Rows.map Grid.ofRows
private theorem box17503_4_gram558_run8_eq : (box17503_4_gram558_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a5954397a154a192a193814381a94121a0a310)) = box17503_4_gram558_run8 := by decide +kernel

private def box17503_4_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram558_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a59543))).map Grid.toRows)
private def box17503_4_gram558_run16 : Option (Grid 11) := box17503_4_gram558_run16Rows.map Grid.ofRows
private theorem box17503_4_gram558_run16_eq : (box17503_4_gram558_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a59543)) = box17503_4_gram558_run16 := by decide +kernel

private def box17503_4_gram558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram558_run16.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a271a251))).map Grid.toRows)
private def box17503_4_gram558_run24 : Option (Grid 11) := box17503_4_gram558_run24Rows.map Grid.ofRows
private theorem box17503_4_gram558_run24_eq : (box17503_4_gram558_run16.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a271a251)) = box17503_4_gram558_run24 := by decide +kernel

private def box17503_4_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram558_run24.bind (run row17503Orientation.signs 1 0xa297))).map Grid.toRows)
private def box17503_4_gram558_run32 : Option (Grid 11) := box17503_4_gram558_run32Rows.map Grid.ofRows
private theorem box17503_4_gram558_run32_eq : (box17503_4_gram558_run24.bind (run row17503Orientation.signs 1 0xa297)) = box17503_4_gram558_run32 := by decide +kernel

private theorem box17503_4_gram558_run : box17503_4_gram557_left.bind (run row17503Orientation.signs 33 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a5954397a154a192a193814381a94121a0a310a21053a891a851a8a28584a1a381a081) = box17503_4_gram558_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a5954397a154a192a193814381a94121a0a310a21053a891a851a8a28584a1a381a081 box17503_4_gram558_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a5954397a154a192a193814381a94121a0a310 box17503_4_gram558_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a59543 box17503_4_gram558_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa29772969276a285976292a172a1a271a251 box17503_4_gram558_run24_eq (box17503_4_gram558_run32_eq))))

def box17503_4_gram558 : Tree 11 := .close 33 0xa29772969276a285976292a172a1a271a25182312130321032a85198729682a5954397a154a192a193814381a94121a0a310a21053a891a851a8a28584a1a381a081
private theorem box17503_4_gram558_checked : box17503_4_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram557_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram558_run (by decide +kernel)

private def box17503_4_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram557_right.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a1a2517251a941519891a475a191a85198a98595a871a4954374a154a193817451a94191a851a850a8))).map Grid.toRows)
private def box17503_4_gram559_run0 : Option (Grid 11) := box17503_4_gram559_run0Rows.map Grid.ofRows
private theorem box17503_4_gram559_run0_eq : (box17503_4_gram557_right.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a1a2517251a941519891a475a191a85198a98595a871a4954374a154a193817451a94191a851a850a8)) = box17503_4_gram559_run0 := by decide +kernel

private def box17503_4_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram559_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a1a2517251a941519891a475a191a85198a98595a871a49543))).map Grid.toRows)
private def box17503_4_gram559_run8 : Option (Grid 11) := box17503_4_gram559_run8Rows.map Grid.ofRows
private theorem box17503_4_gram559_run8_eq : (box17503_4_gram559_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a1a2517251a941519891a475a191a85198a98595a871a49543)) = box17503_4_gram559_run8 := by decide +kernel

private def box17503_4_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram559_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a1a2517251a9415198))).map Grid.toRows)
private def box17503_4_gram559_run16 : Option (Grid 11) := box17503_4_gram559_run16Rows.map Grid.ofRows
private theorem box17503_4_gram559_run16_eq : (box17503_4_gram559_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a1a2517251a9415198)) = box17503_4_gram559_run16 := by decide +kernel

private def box17503_4_gram559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram559_run16.bind (run row17503Orientation.signs 4 0xa25121305120a210))).map Grid.toRows)
private def box17503_4_gram559_run24 : Option (Grid 11) := box17503_4_gram559_run24Rows.map Grid.ofRows
private theorem box17503_4_gram559_run24_eq : (box17503_4_gram559_run16.bind (run row17503Orientation.signs 4 0xa25121305120a210)) = box17503_4_gram559_run24 := by decide +kernel

private theorem box17503_4_gram559_run : box17503_4_gram557_right.bind (run row17503Orientation.signs 28 0xa25121305120a210321021a9927697a1a2517251a941519891a475a191a85198a98595a871a4954374a154a193817451a94191a851a850a8) = box17503_4_gram559_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121305120a210321021a9927697a1a2517251a941519891a475a191a85198a98595a871a4954374a154a193817451a94191a851a850a8 box17503_4_gram559_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121305120a210321021a9927697a1a2517251a941519891a475a191a85198a98595a871a49543 box17503_4_gram559_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121305120a210321021a9927697a1a2517251a9415198 box17503_4_gram559_run16_eq (box17503_4_gram559_run24_eq)))

def box17503_4_gram559 : Tree 11 := .close 28 0xa25121305120a210321021a9927697a1a2517251a941519891a475a191a85198a98595a871a4954374a154a193817451a94191a851a850a8
private theorem box17503_4_gram559_checked : box17503_4_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram557_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram559_run (by decide +kernel)

def box17503_4_gram557 : Tree 11 := .split 9 0xa0414031504354a1438151a875a184a140a1 8 10 (-132287420100098) box17503_4_gram558 box17503_4_gram559
private theorem box17503_4_gram557_checked : box17503_4_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram556_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram557_run box17503_4_gram557_left_eq box17503_4_gram557_right_eq box17503_4_gram558_checked box17503_4_gram559_checked

private def box17503_4_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram556_right.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081))).map Grid.toRows)
private def box17503_4_gram560_run0 : Option (Grid 11) := box17503_4_gram560_run0Rows.map Grid.ofRows
private theorem box17503_4_gram560_run0_eq : (box17503_4_gram556_right.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081)) = box17503_4_gram560_run0 := by decide +kernel

private def box17503_4_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram560_run0.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041))).map Grid.toRows)
private def box17503_4_gram560_run8 : Option (Grid 11) := box17503_4_gram560_run8Rows.map Grid.ofRows
private theorem box17503_4_gram560_run8_eq : (box17503_4_gram560_run0.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041)) = box17503_4_gram560_run8 := by decide +kernel

private def box17503_4_gram560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram560_run8.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a8))).map Grid.toRows)
private def box17503_4_gram560_run16 : Option (Grid 11) := box17503_4_gram560_run16Rows.map Grid.ofRows
private theorem box17503_4_gram560_run16_eq : (box17503_4_gram560_run8.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a8)) = box17503_4_gram560_run16 := by decide +kernel

private def box17503_4_gram560_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram560_run16.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a1))).map Grid.toRows)
private def box17503_4_gram560_run24 : Option (Grid 11) := box17503_4_gram560_run24Rows.map Grid.ofRows
private theorem box17503_4_gram560_run24_eq : (box17503_4_gram560_run16.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a1)) = box17503_4_gram560_run24 := by decide +kernel

private def box17503_4_gram560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram560_run24.bind (run row17503Orientation.signs 6 0x806460526571869061205098))).map Grid.toRows)
private def box17503_4_gram560_run32 : Option (Grid 11) := box17503_4_gram560_run32Rows.map Grid.ofRows
private theorem box17503_4_gram560_run32_eq : (box17503_4_gram560_run24.bind (run row17503Orientation.signs 6 0x806460526571869061205098)) = box17503_4_gram560_run32 := by decide +kernel

private theorem box17503_4_gram560_run : box17503_4_gram556_right.bind (run row17503Orientation.signs 38 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081) = box17503_4_gram560_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081 box17503_4_gram560_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041 box17503_4_gram560_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a8 box17503_4_gram560_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x806460526571869061205098907660528671657151986194504397a1 box17503_4_gram560_run24_eq (box17503_4_gram560_run32_eq))))

def box17503_4_gram560 : Tree 11 := .close 38 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519895a390a193814381a9419041a31053a891a891a484a140a1a381a081
private theorem box17503_4_gram560_checked : box17503_4_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram556_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram560_run (by decide +kernel)

def box17503_4_gram556 : Tree 11 := .split 7 0x53a8a31075a851a8a08184318031 1 10 (106655564436005) box17503_4_gram557 box17503_4_gram560
private theorem box17503_4_gram556_checked : box17503_4_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram542_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram556_run box17503_4_gram556_left_eq box17503_4_gram556_right_eq box17503_4_gram557_checked box17503_4_gram560_checked

def box17503_4_gram542 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram543 box17503_4_gram556
private theorem box17503_4_gram542_checked : box17503_4_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram541_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram542_run box17503_4_gram542_left_eq box17503_4_gram542_right_eq box17503_4_gram543_checked box17503_4_gram556_checked

private def box17503_4_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram541_right.bind (run row17503Orientation.signs 3 0x91a891a451a4))).map Grid.toRows)
private def box17503_4_gram561_run0 : Option (Grid 11) := box17503_4_gram561_run0Rows.map Grid.ofRows
private theorem box17503_4_gram561_run0_eq : (box17503_4_gram541_right.bind (run row17503Orientation.signs 3 0x91a891a451a4)) = box17503_4_gram561_run0 := by decide +kernel

private theorem box17503_4_gram561_run : box17503_4_gram541_right.bind (run row17503Orientation.signs 3 0x91a891a451a4) = box17503_4_gram561_run0 :=
  box17503_4_gram561_run0_eq

private def box17503_4_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram561_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram561_left : Option (Grid 11) := box17503_4_gram561_leftRows.map Grid.ofRows
private theorem box17503_4_gram561_left_eq : splitChild? row17503Orientation.signs box17503_4_gram561_run0 0 0 1 8 (171556306646228) false = box17503_4_gram561_left := by decide +kernel

private def box17503_4_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram561_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram561_right : Option (Grid 11) := box17503_4_gram561_rightRows.map Grid.ofRows
private theorem box17503_4_gram561_right_eq : splitChild? row17503Orientation.signs box17503_4_gram561_run0 0 0 1 8 (171556306646228) true = box17503_4_gram561_right := by decide +kernel

private def box17503_4_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram561_left.bind (run row17503Orientation.signs 8 0x438175a853a851a884a1a38193818031))).map Grid.toRows)
private def box17503_4_gram562_run0 : Option (Grid 11) := box17503_4_gram562_run0Rows.map Grid.ofRows
private theorem box17503_4_gram562_run0_eq : (box17503_4_gram561_left.bind (run row17503Orientation.signs 8 0x438175a853a851a884a1a38193818031)) = box17503_4_gram562_run0 := by decide +kernel

private theorem box17503_4_gram562_run : box17503_4_gram561_left.bind (run row17503Orientation.signs 8 0x438175a853a851a884a1a38193818031) = box17503_4_gram562_run0 :=
  box17503_4_gram562_run0_eq

private def box17503_4_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram562_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram562_left : Option (Grid 11) := box17503_4_gram562_leftRows.map Grid.ofRows
private theorem box17503_4_gram562_left_eq : splitChild? row17503Orientation.signs box17503_4_gram562_run0 0 0 1 10 (132287420100097) false = box17503_4_gram562_left := by decide +kernel

private def box17503_4_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram562_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram562_right : Option (Grid 11) := box17503_4_gram562_rightRows.map Grid.ofRows
private theorem box17503_4_gram562_right_eq : splitChild? row17503Orientation.signs box17503_4_gram562_run0 0 0 1 10 (132287420100097) true = box17503_4_gram562_right := by decide +kernel

private def box17503_4_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram562_left.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a154a1745153a85198954375a154a14381a37151987183954387a184a154a1a941))).map Grid.toRows)
private def box17503_4_gram563_run0 : Option (Grid 11) := box17503_4_gram563_run0Rows.map Grid.ofRows
private theorem box17503_4_gram563_run0_eq : (box17503_4_gram562_left.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a154a1745153a85198954375a154a14381a37151987183954387a184a154a1a941)) = box17503_4_gram563_run0 := by decide +kernel

private def box17503_4_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram563_run0.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a154a1745153a85198954375a154a14381))).map Grid.toRows)
private def box17503_4_gram563_run8 : Option (Grid 11) := box17503_4_gram563_run8Rows.map Grid.ofRows
private theorem box17503_4_gram563_run8_eq : (box17503_4_gram563_run0.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a154a1745153a85198954375a154a14381)) = box17503_4_gram563_run8 := by decide +kernel

private def box17503_4_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram563_run8.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a1))).map Grid.toRows)
private def box17503_4_gram563_run16 : Option (Grid 11) := box17503_4_gram563_run16Rows.map Grid.ofRows
private theorem box17503_4_gram563_run16_eq : (box17503_4_gram563_run8.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a1)) = box17503_4_gram563_run16 := by decide +kernel

private def box17503_4_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram563_run16.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a3715198))).map Grid.toRows)
private def box17503_4_gram563_run24 : Option (Grid 11) := box17503_4_gram563_run24Rows.map Grid.ofRows
private theorem box17503_4_gram563_run24_eq : (box17503_4_gram563_run16.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a3715198)) = box17503_4_gram563_run24 := by decide +kernel

private def box17503_4_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram563_run24.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_4_gram563_run32 : Option (Grid 11) := box17503_4_gram563_run32Rows.map Grid.ofRows
private theorem box17503_4_gram563_run32_eq : (box17503_4_gram563_run24.bind (run row17503Orientation.signs 8 0x75a195a85198954354a15198954354a15198954354a15198954354a15198)) = box17503_4_gram563_run32 := by decide +kernel

private def box17503_4_gram563_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram563_run32.bind (run row17503Orientation.signs 7 0x75a195a85198954354a151989543))).map Grid.toRows)
private def box17503_4_gram563_run40 : Option (Grid 11) := box17503_4_gram563_run40Rows.map Grid.ofRows
private theorem box17503_4_gram563_run40_eq : (box17503_4_gram563_run32.bind (run row17503Orientation.signs 7 0x75a195a85198954354a151989543)) = box17503_4_gram563_run40 := by decide +kernel

private theorem box17503_4_gram563_run : box17503_4_gram562_left.bind (run row17503Orientation.signs 47 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a154a1745153a85198954375a154a14381a37151987183954387a184a154a1a941) = box17503_4_gram563_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a154a1745153a85198954375a154a14381a37151987183954387a184a154a1a941 box17503_4_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a154a1745153a85198954375a154a14381 box17503_4_gram563_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a1 box17503_4_gram563_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a3715198 box17503_4_gram563_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x75a195a85198954354a15198954354a15198954354a15198954354a15198 box17503_4_gram563_run32_eq (box17503_4_gram563_run40_eq)))))

private def box17503_4_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram563_run40 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram563_left : Option (Grid 11) := box17503_4_gram563_leftRows.map Grid.ofRows
private theorem box17503_4_gram563_left_eq : splitChild? row17503Orientation.signs box17503_4_gram563_run40 0 0 8 10 (-132287420100098) false = box17503_4_gram563_left := by decide +kernel

private def box17503_4_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram563_run40 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram563_right : Option (Grid 11) := box17503_4_gram563_rightRows.map Grid.ofRows
private theorem box17503_4_gram563_right_eq : splitChild? row17503Orientation.signs box17503_4_gram563_run40 0 0 8 10 (-132287420100098) true = box17503_4_gram563_right := by decide +kernel

private def box17503_4_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram563_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a851a8a285718387a1))).map Grid.toRows)
private def box17503_4_gram564_run0 : Option (Grid 11) := box17503_4_gram564_run0Rows.map Grid.ofRows
private theorem box17503_4_gram564_run0_eq : (box17503_4_gram563_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a851a8a285718387a1)) = box17503_4_gram564_run0 := by decide +kernel

private def box17503_4_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram564_run0.bind (run row17503Orientation.signs 6 0x312032a921a9927697a19381))).map Grid.toRows)
private def box17503_4_gram564_run8 : Option (Grid 11) := box17503_4_gram564_run8Rows.map Grid.ofRows
private theorem box17503_4_gram564_run8_eq : (box17503_4_gram564_run0.bind (run row17503Orientation.signs 6 0x312032a921a9927697a19381)) = box17503_4_gram564_run8 := by decide +kernel

private theorem box17503_4_gram564_run : box17503_4_gram563_left.bind (run row17503Orientation.signs 14 0x312032a921a9927697a19381a3717251a94191a851a8a285718387a1) = box17503_4_gram564_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312032a921a9927697a19381a3717251a94191a851a8a285718387a1 box17503_4_gram564_run0_eq (box17503_4_gram564_run8_eq)

def box17503_4_gram564 : Tree 11 := .close 14 0x312032a921a9927697a19381a3717251a94191a851a8a285718387a1
private theorem box17503_4_gram564_checked : box17503_4_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram563_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram564_run (by decide +kernel)

private def box17503_4_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram563_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a495a8a985))).map Grid.toRows)
private def box17503_4_gram565_run0 : Option (Grid 11) := box17503_4_gram565_run0Rows.map Grid.ofRows
private theorem box17503_4_gram565_run0_eq : (box17503_4_gram563_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a495a8a985)) = box17503_4_gram565_run0 := by decide +kernel

private def box17503_4_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram565_run0.bind (run row17503Orientation.signs 5 0x321032a921a9927697a1))).map Grid.toRows)
private def box17503_4_gram565_run8 : Option (Grid 11) := box17503_4_gram565_run8Rows.map Grid.ofRows
private theorem box17503_4_gram565_run8_eq : (box17503_4_gram565_run0.bind (run row17503Orientation.signs 5 0x321032a921a9927697a1)) = box17503_4_gram565_run8 := by decide +kernel

private theorem box17503_4_gram565_run : box17503_4_gram563_right.bind (run row17503Orientation.signs 13 0x321032a921a9927697a19381a2517251a941519891a495a8a985) = box17503_4_gram565_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321032a921a9927697a19381a2517251a941519891a495a8a985 box17503_4_gram565_run0_eq (box17503_4_gram565_run8_eq)

def box17503_4_gram565 : Tree 11 := .close 13 0x321032a921a9927697a19381a2517251a941519891a495a8a985
private theorem box17503_4_gram565_checked : box17503_4_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram563_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram565_run (by decide +kernel)

def box17503_4_gram563 : Tree 11 := .split 47 0x75a195a85198954354a15198954354a15198954354a15198954354a15198954354a153a85198954354a1a37151987183954387a154a1519871a4954374a154a1745153a85198954375a154a14381a37151987183954387a184a154a1a941 8 10 (-132287420100098) box17503_4_gram564 box17503_4_gram565
private theorem box17503_4_gram563_checked : box17503_4_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram562_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram563_run box17503_4_gram563_left_eq box17503_4_gram563_right_eq box17503_4_gram564_checked box17503_4_gram565_checked

private def box17503_4_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram562_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031503164a961a995a853a8519895a397a19381a941a31091a891a4718387a1a081))).map Grid.toRows)
private def box17503_4_gram566_run0 : Option (Grid 11) := box17503_4_gram566_run0Rows.map Grid.ofRows
private theorem box17503_4_gram566_run0_eq : (box17503_4_gram562_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031503164a961a995a853a8519895a397a19381a941a31091a891a4718387a1a081)) = box17503_4_gram566_run0 := by decide +kernel

private def box17503_4_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram566_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031503164a961a995a853a8519895a397a1))).map Grid.toRows)
private def box17503_4_gram566_run8 : Option (Grid 11) := box17503_4_gram566_run8Rows.map Grid.ofRows
private theorem box17503_4_gram566_run8_eq : (box17503_4_gram566_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031503164a961a995a853a8519895a397a1)) = box17503_4_gram566_run8 := by decide +kernel

private def box17503_4_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram566_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031))).map Grid.toRows)
private def box17503_4_gram566_run16 : Option (Grid 11) := box17503_4_gram566_run16Rows.map Grid.ofRows
private theorem box17503_4_gram566_run16_eq : (box17503_4_gram566_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031)) = box17503_4_gram566_run16 := by decide +kernel

private def box17503_4_gram566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram566_run16.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251))).map Grid.toRows)
private def box17503_4_gram566_run24 : Option (Grid 11) := box17503_4_gram566_run24Rows.map Grid.ofRows
private theorem box17503_4_gram566_run24_eq : (box17503_4_gram566_run16.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251)) = box17503_4_gram566_run24 := by decide +kernel

private theorem box17503_4_gram566_run : box17503_4_gram562_right.bind (run row17503Orientation.signs 32 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031503164a961a995a853a8519895a397a19381a941a31091a891a4718387a1a081) = box17503_4_gram566_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031503164a961a995a853a8519895a397a19381a941a31091a891a4718387a1a081 box17503_4_gram566_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031503164a961a995a853a8519895a397a1 box17503_4_gram566_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031 box17503_4_gram566_run16_eq (box17503_4_gram566_run24_eq)))

def box17503_4_gram566 : Tree 11 := .close 32 0x321032a99276217661526571a2517251215050986194905275a192a1a2519031503164a961a995a853a8519895a397a19381a941a31091a891a4718387a1a081
private theorem box17503_4_gram566_checked : box17503_4_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram562_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram566_run (by decide +kernel)

def box17503_4_gram562 : Tree 11 := .split 8 0x438175a853a851a884a1a38193818031 1 10 (132287420100097) box17503_4_gram563 box17503_4_gram566
private theorem box17503_4_gram562_checked : box17503_4_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram561_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram562_run box17503_4_gram562_left_eq box17503_4_gram562_right_eq box17503_4_gram563_checked box17503_4_gram566_checked

private def box17503_4_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram561_right.bind (run row17503Orientation.signs 8 0x72617251213061a932a8519882a5619495a3a310a21064a975a853a891a887a1a981a3819381a081))).map Grid.toRows)
private def box17503_4_gram567_run0 : Option (Grid 11) := box17503_4_gram567_run0Rows.map Grid.ofRows
private theorem box17503_4_gram567_run0_eq : (box17503_4_gram561_right.bind (run row17503Orientation.signs 8 0x72617251213061a932a8519882a5619495a3a310a21064a975a853a891a887a1a981a3819381a081)) = box17503_4_gram567_run0 := by decide +kernel

private def box17503_4_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram567_run0.bind (run row17503Orientation.signs 8 0x72617251213061a932a8519882a5619495a3a310a21064a9))).map Grid.toRows)
private def box17503_4_gram567_run8 : Option (Grid 11) := box17503_4_gram567_run8Rows.map Grid.ofRows
private theorem box17503_4_gram567_run8_eq : (box17503_4_gram567_run0.bind (run row17503Orientation.signs 8 0x72617251213061a932a8519882a5619495a3a310a21064a9)) = box17503_4_gram567_run8 := by decide +kernel

private def box17503_4_gram567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram567_run8.bind (run row17503Orientation.signs 4 0x72617251213061a9))).map Grid.toRows)
private def box17503_4_gram567_run16 : Option (Grid 11) := box17503_4_gram567_run16Rows.map Grid.ofRows
private theorem box17503_4_gram567_run16_eq : (box17503_4_gram567_run8.bind (run row17503Orientation.signs 4 0x72617251213061a9)) = box17503_4_gram567_run16 := by decide +kernel

private theorem box17503_4_gram567_run : box17503_4_gram561_right.bind (run row17503Orientation.signs 20 0x72617251213061a932a8519882a5619495a3a310a21064a975a853a891a887a1a981a3819381a081) = box17503_4_gram567_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x72617251213061a932a8519882a5619495a3a310a21064a975a853a891a887a1a981a3819381a081 box17503_4_gram567_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x72617251213061a932a8519882a5619495a3a310a21064a9 box17503_4_gram567_run8_eq (box17503_4_gram567_run16_eq))

def box17503_4_gram567 : Tree 11 := .close 20 0x72617251213061a932a8519882a5619495a3a310a21064a975a853a891a887a1a981a3819381a081
private theorem box17503_4_gram567_checked : box17503_4_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram561_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram567_run (by decide +kernel)

def box17503_4_gram561 : Tree 11 := .split 3 0x91a891a451a4 1 8 (171556306646228) box17503_4_gram562 box17503_4_gram567
private theorem box17503_4_gram561_checked : box17503_4_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram541_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram561_run box17503_4_gram561_left_eq box17503_4_gram561_right_eq box17503_4_gram562_checked box17503_4_gram567_checked

def box17503_4_gram541 : Tree 11 := .split 2 0x82a5a285 1 10 (119471492268051) box17503_4_gram542 box17503_4_gram561
theorem box17503_4_gram541_checked : box17503_4_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram540_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram541_run box17503_4_gram541_left_eq box17503_4_gram541_right_eq box17503_4_gram542_checked box17503_4_gram561_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
