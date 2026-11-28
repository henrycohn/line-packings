module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram49_right.bind (run row30328Orientation.signs 10 0x72a68073a6b753b7b3a787b5ba7575a665b765a7))).map Grid.toRows)
private def box30328_12_gram89_run0 : Option (Grid 12) := box30328_12_gram89_run0Rows.map Grid.ofRows
private theorem box30328_12_gram89_run0_eq : (box30328_12_gram49_right.bind (run row30328Orientation.signs 10 0x72a68073a6b753b7b3a787b5ba7575a665b765a7)) = box30328_12_gram89_run0 := by decide +kernel

private theorem box30328_12_gram89_run : box30328_12_gram49_right.bind (run row30328Orientation.signs 10 0x72a68073a6b753b7b3a787b5ba7575a665b765a7) = box30328_12_gram89_run0 :=
  box30328_12_gram89_run0_eq

private def box30328_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram89_run0 0 0 0 5 (66595385197877) false).map Grid.toRows)
private def box30328_12_gram89_left : Option (Grid 12) := box30328_12_gram89_leftRows.map Grid.ofRows
private theorem box30328_12_gram89_left_eq : splitChild? row30328Orientation.signs box30328_12_gram89_run0 0 0 0 5 (66595385197877) false = box30328_12_gram89_left := by decide +kernel

private def box30328_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram89_run0 0 0 0 5 (66595385197877) true).map Grid.toRows)
private def box30328_12_gram89_right : Option (Grid 12) := box30328_12_gram89_rightRows.map Grid.ofRows
private theorem box30328_12_gram89_right_eq : splitChild? row30328Orientation.signs box30328_12_gram89_run0 0 0 0 5 (66595385197877) true = box30328_12_gram89_right := by decide +kernel

private def box30328_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram89_left.bind (run row30328Orientation.signs 15 0x605250212150312032105021215031205021215050212150b05150212150))).map Grid.toRows)
private def box30328_12_gram90_run0 : Option (Grid 12) := box30328_12_gram90_run0Rows.map Grid.ofRows
private theorem box30328_12_gram90_run0_eq : (box30328_12_gram89_left.bind (run row30328Orientation.signs 15 0x605250212150312032105021215031205021215050212150b05150212150)) = box30328_12_gram90_run0 := by decide +kernel

private theorem box30328_12_gram90_run : box30328_12_gram89_left.bind (run row30328Orientation.signs 15 0x605250212150312032105021215031205021215050212150b05150212150) = box30328_12_gram90_run0 :=
  box30328_12_gram90_run0_eq

private def box30328_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram90_run0 0 0 0 7 (159657939421676) false).map Grid.toRows)
private def box30328_12_gram90_left : Option (Grid 12) := box30328_12_gram90_leftRows.map Grid.ofRows
private theorem box30328_12_gram90_left_eq : splitChild? row30328Orientation.signs box30328_12_gram90_run0 0 0 0 7 (159657939421676) false = box30328_12_gram90_left := by decide +kernel

private def box30328_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram90_run0 0 0 0 7 (159657939421676) true).map Grid.toRows)
private def box30328_12_gram90_right : Option (Grid 12) := box30328_12_gram90_rightRows.map Grid.ofRows
private theorem box30328_12_gram90_right_eq : splitChild? row30328Orientation.signs box30328_12_gram90_run0 0 0 0 7 (159657939421676) true = box30328_12_gram90_right := by decide +kernel

private def box30328_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram90_left.bind (run row30328Orientation.signs 10 0x50b7b087b0857085758370838073857087505310))).map Grid.toRows)
private def box30328_12_gram91_run0 : Option (Grid 12) := box30328_12_gram91_run0Rows.map Grid.ofRows
private theorem box30328_12_gram91_run0_eq : (box30328_12_gram90_left.bind (run row30328Orientation.signs 10 0x50b7b087b0857085758370838073857087505310)) = box30328_12_gram91_run0 := by decide +kernel

private theorem box30328_12_gram91_run : box30328_12_gram90_left.bind (run row30328Orientation.signs 10 0x50b7b087b0857085758370838073857087505310) = box30328_12_gram91_run0 :=
  box30328_12_gram91_run0_eq

def box30328_12_gram91 : Tree 12 := .close 10 0x50b7b087b0857085758370838073857087505310
private theorem box30328_12_gram91_checked : box30328_12_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram91_run (by decide +kernel)

private def box30328_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram90_right.bind (run row30328Orientation.signs 28 0x53b7b3a7b387ba758753532131803270815075307230a3205320312053a732a772a6a376a0738073a672a372637250213270215072306320))).map Grid.toRows)
private def box30328_12_gram92_run0 : Option (Grid 12) := box30328_12_gram92_run0Rows.map Grid.ofRows
private theorem box30328_12_gram92_run0_eq : (box30328_12_gram90_right.bind (run row30328Orientation.signs 28 0x53b7b3a7b387ba758753532131803270815075307230a3205320312053a732a772a6a376a0738073a672a372637250213270215072306320)) = box30328_12_gram92_run0 := by decide +kernel

private theorem box30328_12_gram92_run : box30328_12_gram90_right.bind (run row30328Orientation.signs 28 0x53b7b3a7b387ba758753532131803270815075307230a3205320312053a732a772a6a376a0738073a672a372637250213270215072306320) = box30328_12_gram92_run0 :=
  box30328_12_gram92_run0_eq

def box30328_12_gram92 : Tree 12 := .close 28 0x53b7b3a7b387ba758753532131803270815075307230a3205320312053a732a772a6a376a0738073a672a372637250213270215072306320
private theorem box30328_12_gram92_checked : box30328_12_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram90_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram92_run (by decide +kernel)

def box30328_12_gram90 : Tree 12 := .split 15 0x605250212150312032105021215031205021215050212150b05150212150 0 7 (159657939421676) box30328_12_gram91 box30328_12_gram92
private theorem box30328_12_gram90_checked : box30328_12_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram89_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram90_run box30328_12_gram90_left_eq box30328_12_gram90_right_eq box30328_12_gram91_checked box30328_12_gram92_checked

private def box30328_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram89_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_12_gram93_run0 : Option (Grid 12) := box30328_12_gram93_run0Rows.map Grid.ofRows
private theorem box30328_12_gram93_run0_eq : (box30328_12_gram89_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_12_gram93_run0 := by decide +kernel

private theorem box30328_12_gram93_run : box30328_12_gram89_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_12_gram93_run0 :=
  box30328_12_gram93_run0_eq

private def box30328_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram93_run0 0 0 0 7 (159657939421676) false).map Grid.toRows)
private def box30328_12_gram93_left : Option (Grid 12) := box30328_12_gram93_leftRows.map Grid.ofRows
private theorem box30328_12_gram93_left_eq : splitChild? row30328Orientation.signs box30328_12_gram93_run0 0 0 0 7 (159657939421676) false = box30328_12_gram93_left := by decide +kernel

private def box30328_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram93_run0 0 0 0 7 (159657939421676) true).map Grid.toRows)
private def box30328_12_gram93_right : Option (Grid 12) := box30328_12_gram93_rightRows.map Grid.ofRows
private theorem box30328_12_gram93_right_eq : splitChild? row30328Orientation.signs box30328_12_gram93_run0 0 0 0 7 (159657939421676) true = box30328_12_gram93_right := by decide +kernel

private def box30328_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram93_left.bind (run row30328Orientation.signs 11 0x87535380532032108073318087508150807387508073))).map Grid.toRows)
private def box30328_12_gram94_run0 : Option (Grid 12) := box30328_12_gram94_run0Rows.map Grid.ofRows
private theorem box30328_12_gram94_run0_eq : (box30328_12_gram93_left.bind (run row30328Orientation.signs 11 0x87535380532032108073318087508150807387508073)) = box30328_12_gram94_run0 := by decide +kernel

private theorem box30328_12_gram94_run : box30328_12_gram93_left.bind (run row30328Orientation.signs 11 0x87535380532032108073318087508150807387508073) = box30328_12_gram94_run0 :=
  box30328_12_gram94_run0_eq

def box30328_12_gram94 : Tree 12 := .close 11 0x87535380532032108073318087508150807387508073
private theorem box30328_12_gram94_checked : box30328_12_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram93_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram94_run (by decide +kernel)

private def box30328_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram93_right.bind (run row30328Orientation.signs 12 0xa23032a7a073a372a072a32072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_12_gram95_run0 : Option (Grid 12) := box30328_12_gram95_run0Rows.map Grid.ofRows
private theorem box30328_12_gram95_run0_eq : (box30328_12_gram93_right.bind (run row30328Orientation.signs 12 0xa23032a7a073a372a072a32072a6a073a672a37232707230)) = box30328_12_gram95_run0 := by decide +kernel

private theorem box30328_12_gram95_run : box30328_12_gram93_right.bind (run row30328Orientation.signs 12 0xa23032a7a073a372a072a32072a6a073a672a37232707230) = box30328_12_gram95_run0 :=
  box30328_12_gram95_run0_eq

def box30328_12_gram95 : Tree 12 := .close 12 0xa23032a7a073a372a072a32072a6a073a672a37232707230
private theorem box30328_12_gram95_checked : box30328_12_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram95_run (by decide +kernel)

def box30328_12_gram93 : Tree 12 := .split 2 0x31202150 0 7 (159657939421676) box30328_12_gram94 box30328_12_gram95
private theorem box30328_12_gram93_checked : box30328_12_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram89_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram93_run box30328_12_gram93_left_eq box30328_12_gram93_right_eq box30328_12_gram94_checked box30328_12_gram95_checked

def box30328_12_gram89 : Tree 12 := .split 10 0x72a68073a6b753b7b3a787b5ba7575a665b765a7 0 5 (66595385197877) box30328_12_gram90 box30328_12_gram93
theorem box30328_12_gram89_checked : box30328_12_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram89_run box30328_12_gram89_left_eq box30328_12_gram89_right_eq box30328_12_gram90_checked box30328_12_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
