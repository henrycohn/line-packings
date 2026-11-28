module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box11.Bounds

/-! # Gram checks for row 27141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27141_11_gram47_run : box27141_11_gram25_right.bind (run row27141Orientation.signs 0 0x0) = box27141_11_gram25_right :=
  run_from_zero row27141Orientation.signs 0 box27141_11_gram25_right

private def box27141_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram25_right 0 0 1 6 (141247229609602) false).map Grid.toRows)
private def box27141_11_gram47_left : Option (Grid 12) := box27141_11_gram47_leftRows.map Grid.ofRows
private theorem box27141_11_gram47_left_eq : splitChild? row27141Orientation.signs box27141_11_gram25_right 0 0 1 6 (141247229609602) false = box27141_11_gram47_left := by decide +kernel

private def box27141_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram25_right 0 0 1 6 (141247229609602) true).map Grid.toRows)
private def box27141_11_gram47_right : Option (Grid 12) := box27141_11_gram47_rightRows.map Grid.ofRows
private theorem box27141_11_gram47_right_eq : splitChild? row27141Orientation.signs box27141_11_gram25_right 0 0 1 6 (141247229609602) true = box27141_11_gram47_right := by decide +kernel

private theorem box27141_11_gram48_run : box27141_11_gram47_left.bind (run row27141Orientation.signs 0 0x0) = box27141_11_gram47_left :=
  run_from_zero row27141Orientation.signs 0 box27141_11_gram47_left

private def box27141_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram47_left 0 0 4 6 (-39297130377495) false).map Grid.toRows)
private def box27141_11_gram48_left : Option (Grid 12) := box27141_11_gram48_leftRows.map Grid.ofRows
private theorem box27141_11_gram48_left_eq : splitChild? row27141Orientation.signs box27141_11_gram47_left 0 0 4 6 (-39297130377495) false = box27141_11_gram48_left := by decide +kernel

private def box27141_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram47_left 0 0 4 6 (-39297130377495) true).map Grid.toRows)
private def box27141_11_gram48_right : Option (Grid 12) := box27141_11_gram48_rightRows.map Grid.ofRows
private theorem box27141_11_gram48_right_eq : splitChild? row27141Orientation.signs box27141_11_gram47_left 0 0 4 6 (-39297130377495) true = box27141_11_gram48_right := by decide +kernel

private def box27141_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram48_left.bind (run row27141Orientation.signs 6 0x6394504193a463a4a9645461))).map Grid.toRows)
private def box27141_11_gram49_run0 : Option (Grid 12) := box27141_11_gram49_run0Rows.map Grid.ofRows
private theorem box27141_11_gram49_run0_eq : (box27141_11_gram48_left.bind (run row27141Orientation.signs 6 0x6394504193a463a4a9645461)) = box27141_11_gram49_run0 := by decide +kernel

private theorem box27141_11_gram49_run : box27141_11_gram48_left.bind (run row27141Orientation.signs 6 0x6394504193a463a4a9645461) = box27141_11_gram49_run0 :=
  box27141_11_gram49_run0_eq

private def box27141_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram49_run0 0 0 1 6 (130084915540918) false).map Grid.toRows)
private def box27141_11_gram49_left : Option (Grid 12) := box27141_11_gram49_leftRows.map Grid.ofRows
private theorem box27141_11_gram49_left_eq : splitChild? row27141Orientation.signs box27141_11_gram49_run0 0 0 1 6 (130084915540918) false = box27141_11_gram49_left := by decide +kernel

private def box27141_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram49_run0 0 0 1 6 (130084915540918) true).map Grid.toRows)
private def box27141_11_gram49_right : Option (Grid 12) := box27141_11_gram49_rightRows.map Grid.ofRows
private theorem box27141_11_gram49_right_eq : splitChild? row27141Orientation.signs box27141_11_gram49_run0 0 0 1 6 (130084915540918) true = box27141_11_gram49_right := by decide +kernel

private def box27141_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram49_left.bind (run row27141Orientation.signs 22 0x61b881b6b186b16586b4b6848164846386b18641b6408640b410b0658694b654846354638653506163416041))).map Grid.toRows)
private def box27141_11_gram50_run0 : Option (Grid 12) := box27141_11_gram50_run0Rows.map Grid.ofRows
private theorem box27141_11_gram50_run0_eq : (box27141_11_gram49_left.bind (run row27141Orientation.signs 22 0x61b881b6b186b16586b4b6848164846386b18641b6408640b410b0658694b654846354638653506163416041)) = box27141_11_gram50_run0 := by decide +kernel

private theorem box27141_11_gram50_run : box27141_11_gram49_left.bind (run row27141Orientation.signs 22 0x61b881b6b186b16586b4b6848164846386b18641b6408640b410b0658694b654846354638653506163416041) = box27141_11_gram50_run0 :=
  box27141_11_gram50_run0_eq

def box27141_11_gram50 : Tree 12 := .close 22 0x61b881b6b186b16586b4b6848164846386b18641b6408640b410b0658694b654846354638653506163416041
private theorem box27141_11_gram50_checked : box27141_11_gram50.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram50_run (by decide +kernel)

private def box27141_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram49_right.bind (run row27141Orientation.signs 32 0x216552a3a273738621868694763298b1325082a77386b16586945263a253763298b1b68152613250213073a6b16586949184a864a3645263a65376a298b186b1b6815261864153415041325086402130b16591848463a263a25386b1b681546152615341325086402130541086948064846398b1526163415041863121603250634086b9b165b6915461526150616041))).map Grid.toRows)
private def box27141_11_gram51_run0 : Option (Grid 12) := box27141_11_gram51_run0Rows.map Grid.ofRows
private theorem box27141_11_gram51_run0_eq : (box27141_11_gram49_right.bind (run row27141Orientation.signs 32 0x216552a3a273738621868694763298b1325082a77386b16586945263a253763298b1b68152613250213073a6b16586949184a864a3645263a65376a298b186b1b6815261864153415041325086402130b16591848463a263a25386b1b681546152615341325086402130541086948064846398b1526163415041863121603250634086b9b165b6915461526150616041)) = box27141_11_gram51_run0 := by decide +kernel

private def box27141_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram51_run0.bind (run row27141Orientation.signs 32 0x216552a3a273738621868694763298b1325082a77386b16586945263a253763298b1b68152613250213073a6b16586949184a864a3645263a65376a298b186b1b6815261864153415041325086402130))).map Grid.toRows)
private def box27141_11_gram51_run32 : Option (Grid 12) := box27141_11_gram51_run32Rows.map Grid.ofRows
private theorem box27141_11_gram51_run32_eq : (box27141_11_gram51_run0.bind (run row27141Orientation.signs 32 0x216552a3a273738621868694763298b1325082a77386b16586945263a253763298b1b68152613250213073a6b16586949184a864a3645263a65376a298b186b1b6815261864153415041325086402130)) = box27141_11_gram51_run32 := by decide +kernel

private def box27141_11_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram51_run32.bind (run row27141Orientation.signs 8 0x216552a3a273738621868694763298b1))).map Grid.toRows)
private def box27141_11_gram51_run64 : Option (Grid 12) := box27141_11_gram51_run64Rows.map Grid.ofRows
private theorem box27141_11_gram51_run64_eq : (box27141_11_gram51_run32.bind (run row27141Orientation.signs 8 0x216552a3a273738621868694763298b1)) = box27141_11_gram51_run64 := by decide +kernel

private theorem box27141_11_gram51_run : box27141_11_gram49_right.bind (run row27141Orientation.signs 72 0x216552a3a273738621868694763298b1325082a77386b16586945263a253763298b1b68152613250213073a6b16586949184a864a3645263a65376a298b186b1b6815261864153415041325086402130b16591848463a263a25386b1b681546152615341325086402130541086948064846398b1526163415041863121603250634086b9b165b6915461526150616041) = box27141_11_gram51_run64 :=
  run_from_eq row27141Orientation.signs 32 40 0x216552a3a273738621868694763298b1325082a77386b16586945263a253763298b1b68152613250213073a6b16586949184a864a3645263a65376a298b186b1b6815261864153415041325086402130b16591848463a263a25386b1b681546152615341325086402130541086948064846398b1526163415041863121603250634086b9b165b6915461526150616041 box27141_11_gram51_run0_eq (run_from_eq row27141Orientation.signs 32 8 0x216552a3a273738621868694763298b1325082a77386b16586945263a253763298b1b68152613250213073a6b16586949184a864a3645263a65376a298b186b1b6815261864153415041325086402130 box27141_11_gram51_run32_eq (box27141_11_gram51_run64_eq))

def box27141_11_gram51 : Tree 12 := .close 72 0x216552a3a273738621868694763298b1325082a77386b16586945263a253763298b1b68152613250213073a6b16586949184a864a3645263a65376a298b186b1b6815261864153415041325086402130b16591848463a263a25386b1b681546152615341325086402130541086948064846398b1526163415041863121603250634086b9b165b6915461526150616041
private theorem box27141_11_gram51_checked : box27141_11_gram51.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram51_run (by decide +kernel)

def box27141_11_gram49 : Tree 12 := .split 6 0x6394504193a463a4a9645461 1 6 (130084915540918) box27141_11_gram50 box27141_11_gram51
private theorem box27141_11_gram49_checked : box27141_11_gram49.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram49_run box27141_11_gram49_left_eq box27141_11_gram49_right_eq box27141_11_gram50_checked box27141_11_gram51_checked

private def box27141_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram48_right.bind (run row27141Orientation.signs 27 0xb051b0415041b486b186b165b68461848164846386b1b4518641b640b496b465b1658463546186315460b640b410b065506163416041))).map Grid.toRows)
private def box27141_11_gram52_run0 : Option (Grid 12) := box27141_11_gram52_run0Rows.map Grid.ofRows
private theorem box27141_11_gram52_run0_eq : (box27141_11_gram48_right.bind (run row27141Orientation.signs 27 0xb051b0415041b486b186b165b68461848164846386b1b4518641b640b496b465b1658463546186315460b640b410b065506163416041)) = box27141_11_gram52_run0 := by decide +kernel

private theorem box27141_11_gram52_run : box27141_11_gram48_right.bind (run row27141Orientation.signs 27 0xb051b0415041b486b186b165b68461848164846386b1b4518641b640b496b465b1658463546186315460b640b410b065506163416041) = box27141_11_gram52_run0 :=
  box27141_11_gram52_run0_eq

def box27141_11_gram52 : Tree 12 := .close 27 0xb051b0415041b486b186b165b68461848164846386b1b4518641b640b496b465b1658463546186315460b640b410b065506163416041
private theorem box27141_11_gram52_checked : box27141_11_gram52.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram52_run (by decide +kernel)

def box27141_11_gram48 : Tree 12 := .split 0 0x0 4 6 (-39297130377495) box27141_11_gram49 box27141_11_gram52
private theorem box27141_11_gram48_checked : box27141_11_gram48.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram48_run box27141_11_gram48_left_eq box27141_11_gram48_right_eq box27141_11_gram49_checked box27141_11_gram52_checked

private def box27141_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram47_right.bind (run row27141Orientation.signs 8 0x86b998b15041b165b691546150616041))).map Grid.toRows)
private def box27141_11_gram53_run0 : Option (Grid 12) := box27141_11_gram53_run0Rows.map Grid.ofRows
private theorem box27141_11_gram53_run0_eq : (box27141_11_gram47_right.bind (run row27141Orientation.signs 8 0x86b998b15041b165b691546150616041)) = box27141_11_gram53_run0 := by decide +kernel

private theorem box27141_11_gram53_run : box27141_11_gram47_right.bind (run row27141Orientation.signs 8 0x86b998b15041b165b691546150616041) = box27141_11_gram53_run0 :=
  box27141_11_gram53_run0_eq

private def box27141_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram53_run0 0 0 4 6 (-39297130377495) false).map Grid.toRows)
private def box27141_11_gram53_left : Option (Grid 12) := box27141_11_gram53_leftRows.map Grid.ofRows
private theorem box27141_11_gram53_left_eq : splitChild? row27141Orientation.signs box27141_11_gram53_run0 0 0 4 6 (-39297130377495) false = box27141_11_gram53_left := by decide +kernel

private def box27141_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram53_run0 0 0 4 6 (-39297130377495) true).map Grid.toRows)
private def box27141_11_gram53_right : Option (Grid 12) := box27141_11_gram53_rightRows.map Grid.ofRows
private theorem box27141_11_gram53_right_eq : splitChild? row27141Orientation.signs box27141_11_gram53_run0 0 0 4 6 (-39297130377495) true = box27141_11_gram53_right := by decide +kernel

private def box27141_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram53_left.bind (run row27141Orientation.signs 9 0x5261213084a3a891634063a4a964a1646041))).map Grid.toRows)
private def box27141_11_gram54_run0 : Option (Grid 12) := box27141_11_gram54_run0Rows.map Grid.ofRows
private theorem box27141_11_gram54_run0_eq : (box27141_11_gram53_left.bind (run row27141Orientation.signs 9 0x5261213084a3a891634063a4a964a1646041)) = box27141_11_gram54_run0 := by decide +kernel

private theorem box27141_11_gram54_run : box27141_11_gram53_left.bind (run row27141Orientation.signs 9 0x5261213084a3a891634063a4a964a1646041) = box27141_11_gram54_run0 :=
  box27141_11_gram54_run0_eq

private def box27141_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram54_run0 0 0 1 6 (152409543678286) false).map Grid.toRows)
private def box27141_11_gram54_left : Option (Grid 12) := box27141_11_gram54_leftRows.map Grid.ofRows
private theorem box27141_11_gram54_left_eq : splitChild? row27141Orientation.signs box27141_11_gram54_run0 0 0 1 6 (152409543678286) false = box27141_11_gram54_left := by decide +kernel

private def box27141_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram54_run0 0 0 1 6 (152409543678286) true).map Grid.toRows)
private def box27141_11_gram54_right : Option (Grid 12) := box27141_11_gram54_rightRows.map Grid.ofRows
private theorem box27141_11_gram54_right_eq : splitChild? row27141Orientation.signs box27141_11_gram54_run0 0 0 1 6 (152409543678286) true = box27141_11_gram54_right := by decide +kernel

private def box27141_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram54_left.bind (run row27141Orientation.signs 3 0x3250b1655061))).map Grid.toRows)
private def box27141_11_gram55_run0 : Option (Grid 12) := box27141_11_gram55_run0Rows.map Grid.ofRows
private theorem box27141_11_gram55_run0_eq : (box27141_11_gram54_left.bind (run row27141Orientation.signs 3 0x3250b1655061)) = box27141_11_gram55_run0 := by decide +kernel

private theorem box27141_11_gram55_run : box27141_11_gram54_left.bind (run row27141Orientation.signs 3 0x3250b1655061) = box27141_11_gram55_run0 :=
  box27141_11_gram55_run0_eq

private def box27141_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram55_run0 0 0 4 6 (-46197710363694) false).map Grid.toRows)
private def box27141_11_gram55_left : Option (Grid 12) := box27141_11_gram55_leftRows.map Grid.ofRows
private theorem box27141_11_gram55_left_eq : splitChild? row27141Orientation.signs box27141_11_gram55_run0 0 0 4 6 (-46197710363694) false = box27141_11_gram55_left := by decide +kernel

private def box27141_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram55_run0 0 0 4 6 (-46197710363694) true).map Grid.toRows)
private def box27141_11_gram55_right : Option (Grid 12) := box27141_11_gram55_rightRows.map Grid.ofRows
private theorem box27141_11_gram55_right_eq : splitChild? row27141Orientation.signs box27141_11_gram55_run0 0 0 4 6 (-46197710363694) true = box27141_11_gram55_right := by decide +kernel

private def box27141_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram55_left.bind (run row27141Orientation.signs 32 0x8694846386408694809484638640869480949064846390438640869493648064846398b186313250634093a48694a964a3649164846352636341604186316340))).map Grid.toRows)
private def box27141_11_gram56_run0 : Option (Grid 12) := box27141_11_gram56_run0Rows.map Grid.ofRows
private theorem box27141_11_gram56_run0_eq : (box27141_11_gram55_left.bind (run row27141Orientation.signs 32 0x8694846386408694809484638640869480949064846390438640869493648064846398b186313250634093a48694a964a3649164846352636341604186316340)) = box27141_11_gram56_run0 := by decide +kernel

private theorem box27141_11_gram56_run : box27141_11_gram55_left.bind (run row27141Orientation.signs 32 0x8694846386408694809484638640869480949064846390438640869493648064846398b186313250634093a48694a964a3649164846352636341604186316340) = box27141_11_gram56_run0 :=
  box27141_11_gram56_run0_eq

private def box27141_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram56_run0 0 0 1 6 (146828386643944) false).map Grid.toRows)
private def box27141_11_gram56_left : Option (Grid 12) := box27141_11_gram56_leftRows.map Grid.ofRows
private theorem box27141_11_gram56_left_eq : splitChild? row27141Orientation.signs box27141_11_gram56_run0 0 0 1 6 (146828386643944) false = box27141_11_gram56_left := by decide +kernel

private def box27141_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram56_run0 0 0 1 6 (146828386643944) true).map Grid.toRows)
private def box27141_11_gram56_right : Option (Grid 12) := box27141_11_gram56_rightRows.map Grid.ofRows
private theorem box27141_11_gram56_right_eq : splitChild? row27141Orientation.signs box27141_11_gram56_run0 0 0 1 6 (146828386643944) true = box27141_11_gram56_right := by decide +kernel

private def box27141_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram56_left.bind (run row27141Orientation.signs 32 0xa287a863a653a253826152618621632153212130321082a72165869452a3a8638463a2635263a6535341325086405410a287a364a863a65354618261506163412160))).map Grid.toRows)
private def box27141_11_gram57_run0 : Option (Grid 12) := box27141_11_gram57_run0Rows.map Grid.ofRows
private theorem box27141_11_gram57_run0_eq : (box27141_11_gram56_left.bind (run row27141Orientation.signs 32 0xa287a863a653a253826152618621632153212130321082a72165869452a3a8638463a2635263a6535341325086405410a287a364a863a65354618261506163412160)) = box27141_11_gram57_run0 := by decide +kernel

private def box27141_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram57_run0.bind (run row27141Orientation.signs 1 0xa287))).map Grid.toRows)
private def box27141_11_gram57_run32 : Option (Grid 12) := box27141_11_gram57_run32Rows.map Grid.ofRows
private theorem box27141_11_gram57_run32_eq : (box27141_11_gram57_run0.bind (run row27141Orientation.signs 1 0xa287)) = box27141_11_gram57_run32 := by decide +kernel

private theorem box27141_11_gram57_run : box27141_11_gram56_left.bind (run row27141Orientation.signs 33 0xa287a863a653a253826152618621632153212130321082a72165869452a3a8638463a2635263a6535341325086405410a287a364a863a65354618261506163412160) = box27141_11_gram57_run32 :=
  run_from_eq row27141Orientation.signs 32 1 0xa287a863a653a253826152618621632153212130321082a72165869452a3a8638463a2635263a6535341325086405410a287a364a863a65354618261506163412160 box27141_11_gram57_run0_eq (box27141_11_gram57_run32_eq)

def box27141_11_gram57 : Tree 12 := .close 33 0xa287a863a653a253826152618621632153212130321082a72165869452a3a8638463a2635263a6535341325086405410a287a364a863a65354618261506163412160
private theorem box27141_11_gram57_checked : box27141_11_gram57.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram56_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram57_run (by decide +kernel)

private def box27141_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram56_right.bind (run row27141Orientation.signs 19 0xa862a6328632826132a0634082a7a2878694a864a064a8638463a263a6535361826163416041))).map Grid.toRows)
private def box27141_11_gram58_run0 : Option (Grid 12) := box27141_11_gram58_run0Rows.map Grid.ofRows
private theorem box27141_11_gram58_run0_eq : (box27141_11_gram56_right.bind (run row27141Orientation.signs 19 0xa862a6328632826132a0634082a7a2878694a864a064a8638463a263a6535361826163416041)) = box27141_11_gram58_run0 := by decide +kernel

private theorem box27141_11_gram58_run : box27141_11_gram56_right.bind (run row27141Orientation.signs 19 0xa862a6328632826132a0634082a7a2878694a864a064a8638463a263a6535361826163416041) = box27141_11_gram58_run0 :=
  box27141_11_gram58_run0_eq

def box27141_11_gram58 : Tree 12 := .close 19 0xa862a6328632826132a0634082a7a2878694a864a064a8638463a263a6535361826163416041
private theorem box27141_11_gram58_checked : box27141_11_gram58.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram58_run (by decide +kernel)

def box27141_11_gram56 : Tree 12 := .split 32 0x8694846386408694809484638640869480949064846390438640869493648064846398b186313250634093a48694a964a3649164846352636341604186316340 1 6 (146828386643944) box27141_11_gram57 box27141_11_gram58
private theorem box27141_11_gram56_checked : box27141_11_gram56.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram56_run box27141_11_gram56_left_eq box27141_11_gram56_right_eq box27141_11_gram57_checked box27141_11_gram58_checked

private def box27141_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram55_right.bind (run row27141Orientation.signs 17 0x8694846386948463864084638043869484638694846398b186949164634186316340))).map Grid.toRows)
private def box27141_11_gram59_run0 : Option (Grid 12) := box27141_11_gram59_run0Rows.map Grid.ofRows
private theorem box27141_11_gram59_run0_eq : (box27141_11_gram55_right.bind (run row27141Orientation.signs 17 0x8694846386948463864084638043869484638694846398b186949164634186316340)) = box27141_11_gram59_run0 := by decide +kernel

private theorem box27141_11_gram59_run : box27141_11_gram55_right.bind (run row27141Orientation.signs 17 0x8694846386948463864084638043869484638694846398b186949164634186316340) = box27141_11_gram59_run0 :=
  box27141_11_gram59_run0_eq

private def box27141_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram59_run0 0 0 1 6 (146828386643944) false).map Grid.toRows)
private def box27141_11_gram59_left : Option (Grid 12) := box27141_11_gram59_leftRows.map Grid.ofRows
private theorem box27141_11_gram59_left_eq : splitChild? row27141Orientation.signs box27141_11_gram59_run0 0 0 1 6 (146828386643944) false = box27141_11_gram59_left := by decide +kernel

private def box27141_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram59_run0 0 0 1 6 (146828386643944) true).map Grid.toRows)
private def box27141_11_gram59_right : Option (Grid 12) := box27141_11_gram59_rightRows.map Grid.ofRows
private theorem box27141_11_gram59_right_eq : splitChild? row27141Orientation.signs box27141_11_gram59_run0 0 0 1 6 (146828386643944) true = box27141_11_gram59_right := by decide +kernel

private def box27141_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram59_left.bind (run row27141Orientation.signs 32 0x428774a682a642a67486a8768694a8648463a2634263a653763298b153413250864082a7a28773a686949184a864a364826484635463a26352634263a6534253546153615061634160418640))).map Grid.toRows)
private def box27141_11_gram60_run0 : Option (Grid 12) := box27141_11_gram60_run0Rows.map Grid.ofRows
private theorem box27141_11_gram60_run0_eq : (box27141_11_gram59_left.bind (run row27141Orientation.signs 32 0x428774a682a642a67486a8768694a8648463a2634263a653763298b153413250864082a7a28773a686949184a864a364826484635463a26352634263a6534253546153615061634160418640)) = box27141_11_gram60_run0 := by decide +kernel

private def box27141_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram60_run0.bind (run row27141Orientation.signs 6 0x428774a682a642a67486a876))).map Grid.toRows)
private def box27141_11_gram60_run32 : Option (Grid 12) := box27141_11_gram60_run32Rows.map Grid.ofRows
private theorem box27141_11_gram60_run32_eq : (box27141_11_gram60_run0.bind (run row27141Orientation.signs 6 0x428774a682a642a67486a876)) = box27141_11_gram60_run32 := by decide +kernel

private theorem box27141_11_gram60_run : box27141_11_gram59_left.bind (run row27141Orientation.signs 38 0x428774a682a642a67486a8768694a8648463a2634263a653763298b153413250864082a7a28773a686949184a864a364826484635463a26352634263a6534253546153615061634160418640) = box27141_11_gram60_run32 :=
  run_from_eq row27141Orientation.signs 32 6 0x428774a682a642a67486a8768694a8648463a2634263a653763298b153413250864082a7a28773a686949184a864a364826484635463a26352634263a6534253546153615061634160418640 box27141_11_gram60_run0_eq (box27141_11_gram60_run32_eq)

def box27141_11_gram60 : Tree 12 := .close 38 0x428774a682a642a67486a8768694a8648463a2634263a653763298b153413250864082a7a28773a686949184a864a364826484635463a26352634263a6534253546153615061634160418640
private theorem box27141_11_gram60_checked : box27141_11_gram60.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram60_run (by decide +kernel)

private def box27141_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram59_right.bind (run row27141Orientation.signs 32 0x217661757165216571a476a375a352a3a673a2737563a65363827162763282a7a28774a673a67386218686949864a86384638672763282a773868694a8638463a263a653863276328261534132507320541082a78694a8638463a263a65398b1534150413250864063405410b1658694a3649164846352637062b6915461506163416041))).map Grid.toRows)
private def box27141_11_gram61_run0 : Option (Grid 12) := box27141_11_gram61_run0Rows.map Grid.ofRows
private theorem box27141_11_gram61_run0_eq : (box27141_11_gram59_right.bind (run row27141Orientation.signs 32 0x217661757165216571a476a375a352a3a673a2737563a65363827162763282a7a28774a673a67386218686949864a86384638672763282a773868694a8638463a263a653863276328261534132507320541082a78694a8638463a263a65398b1534150413250864063405410b1658694a3649164846352637062b6915461506163416041)) = box27141_11_gram61_run0 := by decide +kernel

private def box27141_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram61_run0.bind (run row27141Orientation.signs 32 0x217661757165216571a476a375a352a3a673a2737563a65363827162763282a7a28774a673a67386218686949864a86384638672763282a773868694a8638463a263a653))).map Grid.toRows)
private def box27141_11_gram61_run32 : Option (Grid 12) := box27141_11_gram61_run32Rows.map Grid.ofRows
private theorem box27141_11_gram61_run32_eq : (box27141_11_gram61_run0.bind (run row27141Orientation.signs 32 0x217661757165216571a476a375a352a3a673a2737563a65363827162763282a7a28774a673a67386218686949864a86384638672763282a773868694a8638463a263a653)) = box27141_11_gram61_run32 := by decide +kernel

private def box27141_11_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram61_run32.bind (run row27141Orientation.signs 2 0x21766175))).map Grid.toRows)
private def box27141_11_gram61_run64 : Option (Grid 12) := box27141_11_gram61_run64Rows.map Grid.ofRows
private theorem box27141_11_gram61_run64_eq : (box27141_11_gram61_run32.bind (run row27141Orientation.signs 2 0x21766175)) = box27141_11_gram61_run64 := by decide +kernel

private theorem box27141_11_gram61_run : box27141_11_gram59_right.bind (run row27141Orientation.signs 66 0x217661757165216571a476a375a352a3a673a2737563a65363827162763282a7a28774a673a67386218686949864a86384638672763282a773868694a8638463a263a653863276328261534132507320541082a78694a8638463a263a65398b1534150413250864063405410b1658694a3649164846352637062b6915461506163416041) = box27141_11_gram61_run64 :=
  run_from_eq row27141Orientation.signs 32 34 0x217661757165216571a476a375a352a3a673a2737563a65363827162763282a7a28774a673a67386218686949864a86384638672763282a773868694a8638463a263a653863276328261534132507320541082a78694a8638463a263a65398b1534150413250864063405410b1658694a3649164846352637062b6915461506163416041 box27141_11_gram61_run0_eq (run_from_eq row27141Orientation.signs 32 2 0x217661757165216571a476a375a352a3a673a2737563a65363827162763282a7a28774a673a67386218686949864a86384638672763282a773868694a8638463a263a653 box27141_11_gram61_run32_eq (box27141_11_gram61_run64_eq))

def box27141_11_gram61 : Tree 12 := .close 66 0x217661757165216571a476a375a352a3a673a2737563a65363827162763282a7a28774a673a67386218686949864a86384638672763282a773868694a8638463a263a653863276328261534132507320541082a78694a8638463a263a65398b1534150413250864063405410b1658694a3649164846352637062b6915461506163416041
private theorem box27141_11_gram61_checked : box27141_11_gram61.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram61_run (by decide +kernel)

def box27141_11_gram59 : Tree 12 := .split 17 0x8694846386948463864084638043869484638694846398b186949164634186316340 1 6 (146828386643944) box27141_11_gram60 box27141_11_gram61
private theorem box27141_11_gram59_checked : box27141_11_gram59.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram59_run box27141_11_gram59_left_eq box27141_11_gram59_right_eq box27141_11_gram60_checked box27141_11_gram61_checked

def box27141_11_gram55 : Tree 12 := .split 3 0x3250b1655061 4 6 (-46197710363694) box27141_11_gram56 box27141_11_gram59
private theorem box27141_11_gram55_checked : box27141_11_gram55.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram55_run box27141_11_gram55_left_eq box27141_11_gram55_right_eq box27141_11_gram56_checked box27141_11_gram59_checked

private def box27141_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram54_right.bind (run row27141Orientation.signs 32 0x42a64296928686948463a653638286729862763282a7a28773868694a8638463a263a6538632763282b1b28153417320541082a7b29686949264a8638463a2634263a65398b186b153415041863142312160325063405410b1658694a36491648463526350437062b691546150616341604186313250))).map Grid.toRows)
private def box27141_11_gram62_run0 : Option (Grid 12) := box27141_11_gram62_run0Rows.map Grid.ofRows
private theorem box27141_11_gram62_run0_eq : (box27141_11_gram54_right.bind (run row27141Orientation.signs 32 0x42a64296928686948463a653638286729862763282a7a28773868694a8638463a263a6538632763282b1b28153417320541082a7b29686949264a8638463a2634263a65398b186b153415041863142312160325063405410b1658694a36491648463526350437062b691546150616341604186313250)) = box27141_11_gram62_run0 := by decide +kernel

private def box27141_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram62_run0.bind (run row27141Orientation.signs 27 0x42a64296928686948463a653638286729862763282a7a28773868694a8638463a263a6538632763282b1b28153417320541082a7b296))).map Grid.toRows)
private def box27141_11_gram62_run32 : Option (Grid 12) := box27141_11_gram62_run32Rows.map Grid.ofRows
private theorem box27141_11_gram62_run32_eq : (box27141_11_gram62_run0.bind (run row27141Orientation.signs 27 0x42a64296928686948463a653638286729862763282a7a28773868694a8638463a263a6538632763282b1b28153417320541082a7b296)) = box27141_11_gram62_run32 := by decide +kernel

private theorem box27141_11_gram62_run : box27141_11_gram54_right.bind (run row27141Orientation.signs 59 0x42a64296928686948463a653638286729862763282a7a28773868694a8638463a263a6538632763282b1b28153417320541082a7b29686949264a8638463a2634263a65398b186b153415041863142312160325063405410b1658694a36491648463526350437062b691546150616341604186313250) = box27141_11_gram62_run32 :=
  run_from_eq row27141Orientation.signs 32 27 0x42a64296928686948463a653638286729862763282a7a28773868694a8638463a263a6538632763282b1b28153417320541082a7b29686949264a8638463a2634263a65398b186b153415041863142312160325063405410b1658694a36491648463526350437062b691546150616341604186313250 box27141_11_gram62_run0_eq (box27141_11_gram62_run32_eq)

def box27141_11_gram62 : Tree 12 := .close 59 0x42a64296928686948463a653638286729862763282a7a28773868694a8638463a263a6538632763282b1b28153417320541082a7b29686949264a8638463a2634263a65398b186b153415041863142312160325063405410b1658694a36491648463526350437062b691546150616341604186313250
private theorem box27141_11_gram62_checked : box27141_11_gram62.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram62_run (by decide +kernel)

def box27141_11_gram54 : Tree 12 := .split 9 0x5261213084a3a891634063a4a964a1646041 1 6 (152409543678286) box27141_11_gram55 box27141_11_gram62
private theorem box27141_11_gram54_checked : box27141_11_gram54.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram54_run box27141_11_gram54_left_eq box27141_11_gram54_right_eq box27141_11_gram55_checked box27141_11_gram62_checked

private def box27141_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram53_right.bind (run row27141Orientation.signs 5 0x213032505261a9642130))).map Grid.toRows)
private def box27141_11_gram63_run0 : Option (Grid 12) := box27141_11_gram63_run0Rows.map Grid.ofRows
private theorem box27141_11_gram63_run0_eq : (box27141_11_gram53_right.bind (run row27141Orientation.signs 5 0x213032505261a9642130)) = box27141_11_gram63_run0 := by decide +kernel

private theorem box27141_11_gram63_run : box27141_11_gram53_right.bind (run row27141Orientation.signs 5 0x213032505261a9642130) = box27141_11_gram63_run0 :=
  box27141_11_gram63_run0_eq

private def box27141_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram63_run0 0 0 1 6 (152409543678286) false).map Grid.toRows)
private def box27141_11_gram63_left : Option (Grid 12) := box27141_11_gram63_leftRows.map Grid.ofRows
private theorem box27141_11_gram63_left_eq : splitChild? row27141Orientation.signs box27141_11_gram63_run0 0 0 1 6 (152409543678286) false = box27141_11_gram63_left := by decide +kernel

private def box27141_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram63_run0 0 0 1 6 (152409543678286) true).map Grid.toRows)
private def box27141_11_gram63_right : Option (Grid 12) := box27141_11_gram63_rightRows.map Grid.ofRows
private theorem box27141_11_gram63_right_eq : splitChild? row27141Orientation.signs box27141_11_gram63_run0 0 0 1 6 (152409543678286) true = box27141_11_gram63_right := by decide +kernel

private def box27141_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram63_left.bind (run row27141Orientation.signs 32 0xa28782b5b265a86452a3a2635263a6536382863286b185b182b1b28185413250213082a7a287b296b165b684a864a36492648463a26352634263a65386b182b1b481b45153415041325086402130b296b6959564926480648463526342635461534150418631425032505410b165a364546152615061634160416310))).map Grid.toRows)
private def box27141_11_gram64_run0 : Option (Grid 12) := box27141_11_gram64_run0Rows.map Grid.ofRows
private theorem box27141_11_gram64_run0_eq : (box27141_11_gram63_left.bind (run row27141Orientation.signs 32 0xa28782b5b265a86452a3a2635263a6536382863286b185b182b1b28185413250213082a7a287b296b165b684a864a36492648463a26352634263a65386b182b1b481b45153415041325086402130b296b6959564926480648463526342635461534150418631425032505410b165a364546152615061634160416310)) = box27141_11_gram64_run0 := by decide +kernel

private def box27141_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram64_run0.bind (run row27141Orientation.signs 30 0xa28782b5b265a86452a3a2635263a6536382863286b185b182b1b28185413250213082a7a287b296b165b684a864a36492648463a26352634263a653))).map Grid.toRows)
private def box27141_11_gram64_run32 : Option (Grid 12) := box27141_11_gram64_run32Rows.map Grid.ofRows
private theorem box27141_11_gram64_run32_eq : (box27141_11_gram64_run0.bind (run row27141Orientation.signs 30 0xa28782b5b265a86452a3a2635263a6536382863286b185b182b1b28185413250213082a7a287b296b165b684a864a36492648463a26352634263a653)) = box27141_11_gram64_run32 := by decide +kernel

private theorem box27141_11_gram64_run : box27141_11_gram63_left.bind (run row27141Orientation.signs 62 0xa28782b5b265a86452a3a2635263a6536382863286b185b182b1b28185413250213082a7a287b296b165b684a864a36492648463a26352634263a65386b182b1b481b45153415041325086402130b296b6959564926480648463526342635461534150418631425032505410b165a364546152615061634160416310) = box27141_11_gram64_run32 :=
  run_from_eq row27141Orientation.signs 32 30 0xa28782b5b265a86452a3a2635263a6536382863286b185b182b1b28185413250213082a7a287b296b165b684a864a36492648463a26352634263a65386b182b1b481b45153415041325086402130b296b6959564926480648463526342635461534150418631425032505410b165a364546152615061634160416310 box27141_11_gram64_run0_eq (box27141_11_gram64_run32_eq)

def box27141_11_gram64 : Tree 12 := .close 62 0xa28782b5b265a86452a3a2635263a6536382863286b185b182b1b28185413250213082a7a287b296b165b684a864a36492648463a26352634263a65386b182b1b481b45153415041325086402130b296b6959564926480648463526342635461534150418631425032505410b165a364546152615061634160416310
private theorem box27141_11_gram64_checked : box27141_11_gram64.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram64_run (by decide +kernel)

private def box27141_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram63_right.bind (run row27141Orientation.signs 19 0xa89142503250213086b9526398b150413250a1649164b6915461526150616341604163406310))).map Grid.toRows)
private def box27141_11_gram65_run0 : Option (Grid 12) := box27141_11_gram65_run0Rows.map Grid.ofRows
private theorem box27141_11_gram65_run0_eq : (box27141_11_gram63_right.bind (run row27141Orientation.signs 19 0xa89142503250213086b9526398b150413250a1649164b6915461526150616341604163406310)) = box27141_11_gram65_run0 := by decide +kernel

private theorem box27141_11_gram65_run : box27141_11_gram63_right.bind (run row27141Orientation.signs 19 0xa89142503250213086b9526398b150413250a1649164b6915461526150616341604163406310) = box27141_11_gram65_run0 :=
  box27141_11_gram65_run0_eq

private def box27141_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram65_run0 0 0 4 6 (-32396550391297) false).map Grid.toRows)
private def box27141_11_gram65_left : Option (Grid 12) := box27141_11_gram65_leftRows.map Grid.ofRows
private theorem box27141_11_gram65_left_eq : splitChild? row27141Orientation.signs box27141_11_gram65_run0 0 0 4 6 (-32396550391297) false = box27141_11_gram65_left := by decide +kernel

private def box27141_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram65_run0 0 0 4 6 (-32396550391297) true).map Grid.toRows)
private def box27141_11_gram65_right : Option (Grid 12) := box27141_11_gram65_rightRows.map Grid.ofRows
private theorem box27141_11_gram65_right_eq : splitChild? row27141Orientation.signs box27141_11_gram65_run0 0 0 4 6 (-32396550391297) true = box27141_11_gram65_right := by decide +kernel

private def box27141_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram65_left.bind (run row27141Orientation.signs 20 0x74a686948463804386948463763298b16340732084a6b29692649164a65370626341604186316340))).map Grid.toRows)
private def box27141_11_gram66_run0 : Option (Grid 12) := box27141_11_gram66_run0Rows.map Grid.ofRows
private theorem box27141_11_gram66_run0_eq : (box27141_11_gram65_left.bind (run row27141Orientation.signs 20 0x74a686948463804386948463763298b16340732084a6b29692649164a65370626341604186316340)) = box27141_11_gram66_run0 := by decide +kernel

private theorem box27141_11_gram66_run : box27141_11_gram65_left.bind (run row27141Orientation.signs 20 0x74a686948463804386948463763298b16340732084a6b29692649164a65370626341604186316340) = box27141_11_gram66_run0 :=
  box27141_11_gram66_run0_eq

private def box27141_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram66_run0 0 0 1 6 (157990700712628) false).map Grid.toRows)
private def box27141_11_gram66_left : Option (Grid 12) := box27141_11_gram66_leftRows.map Grid.ofRows
private theorem box27141_11_gram66_left_eq : splitChild? row27141Orientation.signs box27141_11_gram66_run0 0 0 1 6 (157990700712628) false = box27141_11_gram66_left := by decide +kernel

private def box27141_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram66_run0 0 0 1 6 (157990700712628) true).map Grid.toRows)
private def box27141_11_gram66_right : Option (Grid 12) := box27141_11_gram66_rightRows.map Grid.ofRows
private theorem box27141_11_gram66_right_eq : splitChild? row27141Orientation.signs box27141_11_gram66_run0 0 0 1 6 (157990700712628) true = box27141_11_gram66_right := by decide +kernel

private def box27141_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram66_left.bind (run row27141Orientation.signs 32 0x428784a674a68296429674869286a87686948463a6536382867298628632764082a774a68694a8638463a263a6538632763298b182b15341325082a77386b1658694a86384635463a263a6537632546153615061634160418640))).map Grid.toRows)
private def box27141_11_gram67_run0 : Option (Grid 12) := box27141_11_gram67_run0Rows.map Grid.ofRows
private theorem box27141_11_gram67_run0_eq : (box27141_11_gram66_left.bind (run row27141Orientation.signs 32 0x428784a674a68296429674869286a87686948463a6536382867298628632764082a774a68694a8638463a263a6538632763298b182b15341325082a77386b1658694a86384635463a263a6537632546153615061634160418640)) = box27141_11_gram67_run0 := by decide +kernel

private def box27141_11_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram67_run0.bind (run row27141Orientation.signs 13 0x428784a674a68296429674869286a87686948463a65363828672))).map Grid.toRows)
private def box27141_11_gram67_run32 : Option (Grid 12) := box27141_11_gram67_run32Rows.map Grid.ofRows
private theorem box27141_11_gram67_run32_eq : (box27141_11_gram67_run0.bind (run row27141Orientation.signs 13 0x428784a674a68296429674869286a87686948463a65363828672)) = box27141_11_gram67_run32 := by decide +kernel

private theorem box27141_11_gram67_run : box27141_11_gram66_left.bind (run row27141Orientation.signs 45 0x428784a674a68296429674869286a87686948463a6536382867298628632764082a774a68694a8638463a263a6538632763298b182b15341325082a77386b1658694a86384635463a263a6537632546153615061634160418640) = box27141_11_gram67_run32 :=
  run_from_eq row27141Orientation.signs 32 13 0x428784a674a68296429674869286a87686948463a6536382867298628632764082a774a68694a8638463a263a6538632763298b182b15341325082a77386b1658694a86384635463a263a6537632546153615061634160418640 box27141_11_gram67_run0_eq (box27141_11_gram67_run32_eq)

def box27141_11_gram67 : Tree 12 := .close 45 0x428784a674a68296429674869286a87686948463a6536382867298628632764082a774a68694a8638463a263a6538632763298b182b15341325082a77386b1658694a86384635463a263a6537632546153615061634160418640
private theorem box27141_11_gram67_checked : box27141_11_gram67.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram67_run (by decide +kernel)

private def box27141_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram66_right.bind (run row27141Orientation.signs 32 0x20a7a287a08780a68296a87670a48694a074a0647064a8638463a263a65374627062863298b1534174a04250325076406340541082a774a68694a36492649164a0647064a8638463a26352634263a65370627632546153615061634160418640))).map Grid.toRows)
private def box27141_11_gram68_run0 : Option (Grid 12) := box27141_11_gram68_run0Rows.map Grid.ofRows
private theorem box27141_11_gram68_run0_eq : (box27141_11_gram66_right.bind (run row27141Orientation.signs 32 0x20a7a287a08780a68296a87670a48694a074a0647064a8638463a263a65374627062863298b1534174a04250325076406340541082a774a68694a36492649164a0647064a8638463a26352634263a65370627632546153615061634160418640)) = box27141_11_gram68_run0 := by decide +kernel

private def box27141_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram68_run0.bind (run row27141Orientation.signs 16 0x20a7a287a08780a68296a87670a48694a074a0647064a8638463a263a6537462))).map Grid.toRows)
private def box27141_11_gram68_run32 : Option (Grid 12) := box27141_11_gram68_run32Rows.map Grid.ofRows
private theorem box27141_11_gram68_run32_eq : (box27141_11_gram68_run0.bind (run row27141Orientation.signs 16 0x20a7a287a08780a68296a87670a48694a074a0647064a8638463a263a6537462)) = box27141_11_gram68_run32 := by decide +kernel

private theorem box27141_11_gram68_run : box27141_11_gram66_right.bind (run row27141Orientation.signs 48 0x20a7a287a08780a68296a87670a48694a074a0647064a8638463a263a65374627062863298b1534174a04250325076406340541082a774a68694a36492649164a0647064a8638463a26352634263a65370627632546153615061634160418640) = box27141_11_gram68_run32 :=
  run_from_eq row27141Orientation.signs 32 16 0x20a7a287a08780a68296a87670a48694a074a0647064a8638463a263a65374627062863298b1534174a04250325076406340541082a774a68694a36492649164a0647064a8638463a26352634263a65370627632546153615061634160418640 box27141_11_gram68_run0_eq (box27141_11_gram68_run32_eq)

def box27141_11_gram68 : Tree 12 := .close 48 0x20a7a287a08780a68296a87670a48694a074a0647064a8638463a263a65374627062863298b1534174a04250325076406340541082a774a68694a36492649164a0647064a8638463a26352634263a65370627632546153615061634160418640
private theorem box27141_11_gram68_checked : box27141_11_gram68.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram68_run (by decide +kernel)

def box27141_11_gram66 : Tree 12 := .split 20 0x74a686948463804386948463763298b16340732084a6b29692649164a65370626341604186316340 1 6 (157990700712628) box27141_11_gram67 box27141_11_gram68
private theorem box27141_11_gram66_checked : box27141_11_gram66.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram66_run box27141_11_gram66_left_eq box27141_11_gram66_right_eq box27141_11_gram67_checked box27141_11_gram68_checked

private def box27141_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram65_right.bind (run row27141Orientation.signs 20 0x864080648463546386b1534186b95463a26398b195b182b15341b296926491645463634186316340))).map Grid.toRows)
private def box27141_11_gram69_run0 : Option (Grid 12) := box27141_11_gram69_run0Rows.map Grid.ofRows
private theorem box27141_11_gram69_run0_eq : (box27141_11_gram65_right.bind (run row27141Orientation.signs 20 0x864080648463546386b1534186b95463a26398b195b182b15341b296926491645463634186316340)) = box27141_11_gram69_run0 := by decide +kernel

private theorem box27141_11_gram69_run : box27141_11_gram65_right.bind (run row27141Orientation.signs 20 0x864080648463546386b1534186b95463a26398b195b182b15341b296926491645463634186316340) = box27141_11_gram69_run0 :=
  box27141_11_gram69_run0_eq

private def box27141_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram69_run0 0 0 1 6 (157990700712628) false).map Grid.toRows)
private def box27141_11_gram69_left : Option (Grid 12) := box27141_11_gram69_leftRows.map Grid.ofRows
private theorem box27141_11_gram69_left_eq : splitChild? row27141Orientation.signs box27141_11_gram69_run0 0 0 1 6 (157990700712628) false = box27141_11_gram69_left := by decide +kernel

private def box27141_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram69_run0 0 0 1 6 (157990700712628) true).map Grid.toRows)
private def box27141_11_gram69_right : Option (Grid 12) := box27141_11_gram69_rightRows.map Grid.ofRows
private theorem box27141_11_gram69_right_eq : splitChild? row27141Orientation.signs box27141_11_gram69_run0 0 0 1 6 (157990700712628) true = box27141_11_gram69_right := by decide +kernel

private def box27141_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram69_left.bind (run row27141Orientation.signs 32 0xb043b482b382b35282b1b281b05150413250214042b882a7b496b296b695b465b165a864956492648463a263526342632163a65386b154615061634153416041))).map Grid.toRows)
private def box27141_11_gram70_run0 : Option (Grid 12) := box27141_11_gram70_run0Rows.map Grid.ofRows
private theorem box27141_11_gram70_run0_eq : (box27141_11_gram69_left.bind (run row27141Orientation.signs 32 0xb043b482b382b35282b1b281b05150413250214042b882a7b496b296b695b465b165a864956492648463a263526342632163a65386b154615061634153416041)) = box27141_11_gram70_run0 := by decide +kernel

private theorem box27141_11_gram70_run : box27141_11_gram69_left.bind (run row27141Orientation.signs 32 0xb043b482b382b35282b1b281b05150413250214042b882a7b496b296b695b465b165a864956492648463a263526342632163a65386b154615061634153416041) = box27141_11_gram70_run0 :=
  box27141_11_gram70_run0_eq

def box27141_11_gram70 : Tree 12 := .close 32 0xb043b482b382b35282b1b281b05150413250214042b882a7b496b296b695b465b165a864956492648463a263526342632163a65386b154615061634153416041
private theorem box27141_11_gram70_checked : box27141_11_gram70.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram70_run (by decide +kernel)

private def box27141_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram69_right.bind (run row27141Orientation.signs 32 0x20a7a287a0878296a87670a4a864a064a653a2538672a07280729862746270628632534174a04250764082a7a28774a6a864a364a06470645463a2635263a6538043a072706286327632703298b1534150413250732082a7a28774a6a3649164a86384635463a2635263a65376a2706286b154615061634153416041))).map Grid.toRows)
private def box27141_11_gram71_run0 : Option (Grid 12) := box27141_11_gram71_run0Rows.map Grid.ofRows
private theorem box27141_11_gram71_run0_eq : (box27141_11_gram69_right.bind (run row27141Orientation.signs 32 0x20a7a287a0878296a87670a4a864a064a653a2538672a07280729862746270628632534174a04250764082a7a28774a6a864a364a06470645463a2635263a6538043a072706286327632703298b1534150413250732082a7a28774a6a3649164a86384635463a2635263a65376a2706286b154615061634153416041)) = box27141_11_gram71_run0 := by decide +kernel

private def box27141_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram71_run0.bind (run row27141Orientation.signs 30 0x20a7a287a0878296a87670a4a864a064a653a2538672a07280729862746270628632534174a04250764082a7a28774a6a864a364a06470645463a263))).map Grid.toRows)
private def box27141_11_gram71_run32 : Option (Grid 12) := box27141_11_gram71_run32Rows.map Grid.ofRows
private theorem box27141_11_gram71_run32_eq : (box27141_11_gram71_run0.bind (run row27141Orientation.signs 30 0x20a7a287a0878296a87670a4a864a064a653a2538672a07280729862746270628632534174a04250764082a7a28774a6a864a364a06470645463a263)) = box27141_11_gram71_run32 := by decide +kernel

private theorem box27141_11_gram71_run : box27141_11_gram69_right.bind (run row27141Orientation.signs 62 0x20a7a287a0878296a87670a4a864a064a653a2538672a07280729862746270628632534174a04250764082a7a28774a6a864a364a06470645463a2635263a6538043a072706286327632703298b1534150413250732082a7a28774a6a3649164a86384635463a2635263a65376a2706286b154615061634153416041) = box27141_11_gram71_run32 :=
  run_from_eq row27141Orientation.signs 32 30 0x20a7a287a0878296a87670a4a864a064a653a2538672a07280729862746270628632534174a04250764082a7a28774a6a864a364a06470645463a2635263a6538043a072706286327632703298b1534150413250732082a7a28774a6a3649164a86384635463a2635263a65376a2706286b154615061634153416041 box27141_11_gram71_run0_eq (box27141_11_gram71_run32_eq)

def box27141_11_gram71 : Tree 12 := .close 62 0x20a7a287a0878296a87670a4a864a064a653a2538672a07280729862746270628632534174a04250764082a7a28774a6a864a364a06470645463a2635263a6538043a072706286327632703298b1534150413250732082a7a28774a6a3649164a86384635463a2635263a65376a2706286b154615061634153416041
private theorem box27141_11_gram71_checked : box27141_11_gram71.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram71_run (by decide +kernel)

def box27141_11_gram69 : Tree 12 := .split 20 0x864080648463546386b1534186b95463a26398b195b182b15341b296926491645463634186316340 1 6 (157990700712628) box27141_11_gram70 box27141_11_gram71
private theorem box27141_11_gram69_checked : box27141_11_gram69.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram69_run box27141_11_gram69_left_eq box27141_11_gram69_right_eq box27141_11_gram70_checked box27141_11_gram71_checked

def box27141_11_gram65 : Tree 12 := .split 19 0xa89142503250213086b9526398b150413250a1649164b6915461526150616341604163406310 4 6 (-32396550391297) box27141_11_gram66 box27141_11_gram69
private theorem box27141_11_gram65_checked : box27141_11_gram65.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram65_run box27141_11_gram65_left_eq box27141_11_gram65_right_eq box27141_11_gram66_checked box27141_11_gram69_checked

def box27141_11_gram63 : Tree 12 := .split 5 0x213032505261a9642130 1 6 (152409543678286) box27141_11_gram64 box27141_11_gram65
private theorem box27141_11_gram63_checked : box27141_11_gram63.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram63_run box27141_11_gram63_left_eq box27141_11_gram63_right_eq box27141_11_gram64_checked box27141_11_gram65_checked

def box27141_11_gram53 : Tree 12 := .split 8 0x86b998b15041b165b691546150616041 4 6 (-39297130377495) box27141_11_gram54 box27141_11_gram63
private theorem box27141_11_gram53_checked : box27141_11_gram53.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram53_run box27141_11_gram53_left_eq box27141_11_gram53_right_eq box27141_11_gram54_checked box27141_11_gram63_checked

def box27141_11_gram47 : Tree 12 := .split 0 0x0 1 6 (141247229609602) box27141_11_gram48 box27141_11_gram53
theorem box27141_11_gram47_checked : box27141_11_gram47.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram47_run box27141_11_gram47_left_eq box27141_11_gram47_right_eq box27141_11_gram48_checked box27141_11_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
