module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram574_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_10_gram575_run0 : Option (Grid 11) := box36647_10_gram575_run0Rows.map Grid.ofRows
private theorem box36647_10_gram575_run0_eq : (box36647_10_gram574_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a265)) = box36647_10_gram575_run0 := by decide +kernel

private def box36647_10_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram575_run0.bind (run row36647Orientation.signs 2 0xa26565a2))).map Grid.toRows)
private def box36647_10_gram575_run8 : Option (Grid 11) := box36647_10_gram575_run8Rows.map Grid.ofRows
private theorem box36647_10_gram575_run8_eq : (box36647_10_gram575_run0.bind (run row36647Orientation.signs 2 0xa26565a2)) = box36647_10_gram575_run8 := by decide +kernel

private theorem box36647_10_gram575_run : box36647_10_gram574_left.bind (run row36647Orientation.signs 10 0xa26565a2a26565a2a26565a2a26565a261a5a265) = box36647_10_gram575_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa26565a2a26565a2a26565a2a26565a261a5a265 box36647_10_gram575_run0_eq (box36647_10_gram575_run8_eq)

private def box36647_10_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram575_run8 0 0 4 5 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram575_left : Option (Grid 11) := box36647_10_gram575_leftRows.map Grid.ofRows
private theorem box36647_10_gram575_left_eq : splitChild? row36647Orientation.signs box36647_10_gram575_run8 0 0 4 5 (123794306852360) false = box36647_10_gram575_left := by decide +kernel

private def box36647_10_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram575_run8 0 0 4 5 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram575_right : Option (Grid 11) := box36647_10_gram575_rightRows.map Grid.ofRows
private theorem box36647_10_gram575_right_eq : splitChild? row36647Orientation.signs box36647_10_gram575_run8 0 0 4 5 (123794306852360) true = box36647_10_gram575_right := by decide +kernel

private def box36647_10_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram575_left.bind (run row36647Orientation.signs 1 0x65a2))).map Grid.toRows)
private def box36647_10_gram576_run0 : Option (Grid 11) := box36647_10_gram576_run0Rows.map Grid.ofRows
private theorem box36647_10_gram576_run0_eq : (box36647_10_gram575_left.bind (run row36647Orientation.signs 1 0x65a2)) = box36647_10_gram576_run0 := by decide +kernel

private theorem box36647_10_gram576_run : box36647_10_gram575_left.bind (run row36647Orientation.signs 1 0x65a2) = box36647_10_gram576_run0 :=
  box36647_10_gram576_run0_eq

private def box36647_10_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram576_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram576_left : Option (Grid 11) := box36647_10_gram576_leftRows.map Grid.ofRows
private theorem box36647_10_gram576_left_eq : splitChild? row36647Orientation.signs box36647_10_gram576_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram576_left := by decide +kernel

private def box36647_10_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram576_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram576_right : Option (Grid 11) := box36647_10_gram576_rightRows.map Grid.ofRows
private theorem box36647_10_gram576_right_eq : splitChild? row36647Orientation.signs box36647_10_gram576_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram576_right := by decide +kernel

private def box36647_10_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram576_left.bind (run row36647Orientation.signs 8 0x82a992a6a9615021a1652165a964615421a6426561949864915482a642a6a496a46595648654))).map Grid.toRows)
private def box36647_10_gram577_run0 : Option (Grid 11) := box36647_10_gram577_run0Rows.map Grid.ofRows
private theorem box36647_10_gram577_run0_eq : (box36647_10_gram576_left.bind (run row36647Orientation.signs 8 0x82a992a6a9615021a1652165a964615421a6426561949864915482a642a6a496a46595648654)) = box36647_10_gram577_run0 := by decide +kernel

private def box36647_10_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram577_run0.bind (run row36647Orientation.signs 8 0x82a992a6a9615021a1652165a964615421a642656194))).map Grid.toRows)
private def box36647_10_gram577_run8 : Option (Grid 11) := box36647_10_gram577_run8Rows.map Grid.ofRows
private theorem box36647_10_gram577_run8_eq : (box36647_10_gram577_run0.bind (run row36647Orientation.signs 8 0x82a992a6a9615021a1652165a964615421a642656194)) = box36647_10_gram577_run8 := by decide +kernel

private def box36647_10_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram577_run8.bind (run row36647Orientation.signs 3 0x82a992a6a961))).map Grid.toRows)
private def box36647_10_gram577_run16 : Option (Grid 11) := box36647_10_gram577_run16Rows.map Grid.ofRows
private theorem box36647_10_gram577_run16_eq : (box36647_10_gram577_run8.bind (run row36647Orientation.signs 3 0x82a992a6a961)) = box36647_10_gram577_run16 := by decide +kernel

private theorem box36647_10_gram577_run : box36647_10_gram576_left.bind (run row36647Orientation.signs 19 0x82a992a6a9615021a1652165a964615421a6426561949864915482a642a6a496a46595648654) = box36647_10_gram577_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x82a992a6a9615021a1652165a964615421a6426561949864915482a642a6a496a46595648654 box36647_10_gram577_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x82a992a6a9615021a1652165a964615421a642656194 box36647_10_gram577_run8_eq (box36647_10_gram577_run16_eq))

private def box36647_10_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram577_run16 0 0 4 5 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram577_left : Option (Grid 11) := box36647_10_gram577_leftRows.map Grid.ofRows
private theorem box36647_10_gram577_left_eq : splitChild? row36647Orientation.signs box36647_10_gram577_run16 0 0 4 5 (111268983051703) false = box36647_10_gram577_left := by decide +kernel

private def box36647_10_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram577_run16 0 0 4 5 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram577_right : Option (Grid 11) := box36647_10_gram577_rightRows.map Grid.ofRows
private theorem box36647_10_gram577_right_eq : splitChild? row36647Orientation.signs box36647_10_gram577_run16 0 0 4 5 (111268983051703) true = box36647_10_gram577_right := by decide +kernel

private def box36647_10_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram577_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051502182a9a46542652165615474929842504242514051))).map Grid.toRows)
private def box36647_10_gram578_run0 : Option (Grid 11) := box36647_10_gram578_run0Rows.map Grid.ofRows
private theorem box36647_10_gram578_run0_eq : (box36647_10_gram577_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051502182a9a46542652165615474929842504242514051)) = box36647_10_gram578_run0 := by decide +kernel

private def box36647_10_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram578_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051502182a9a465))).map Grid.toRows)
private def box36647_10_gram578_run8 : Option (Grid 11) := box36647_10_gram578_run8Rows.map Grid.ofRows
private theorem box36647_10_gram578_run8_eq : (box36647_10_gram578_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051502182a9a465)) = box36647_10_gram578_run8 := by decide +kernel

private def box36647_10_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram578_run8.bind (run row36647Orientation.signs 3 0x40a8a0848073))).map Grid.toRows)
private def box36647_10_gram578_run16 : Option (Grid 11) := box36647_10_gram578_run16Rows.map Grid.ofRows
private theorem box36647_10_gram578_run16_eq : (box36647_10_gram578_run8.bind (run row36647Orientation.signs 3 0x40a8a0848073)) = box36647_10_gram578_run16 := by decide +kernel

private theorem box36647_10_gram578_run : box36647_10_gram577_left.bind (run row36647Orientation.signs 19 0x40a8a0848073a0626052874270424051502182a9a46542652165615474929842504242514051) = box36647_10_gram578_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a8a0848073a0626052874270424051502182a9a46542652165615474929842504242514051 box36647_10_gram578_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8a0848073a0626052874270424051502182a9a465 box36647_10_gram578_run8_eq (box36647_10_gram578_run16_eq))

def box36647_10_gram578 : Tree 11 := .close 19 0x40a8a0848073a0626052874270424051502182a9a46542652165615474929842504242514051
private theorem box36647_10_gram578_checked : box36647_10_gram578.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram577_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram578_run (by decide +kernel)

private def box36647_10_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram577_right.bind (run row36647Orientation.signs 8 0x40a8a4658073a06287427042405182a94265749260529842504242514051))).map Grid.toRows)
private def box36647_10_gram579_run0 : Option (Grid 11) := box36647_10_gram579_run0Rows.map Grid.ofRows
private theorem box36647_10_gram579_run0_eq : (box36647_10_gram577_right.bind (run row36647Orientation.signs 8 0x40a8a4658073a06287427042405182a94265749260529842504242514051)) = box36647_10_gram579_run0 := by decide +kernel

private def box36647_10_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram579_run0.bind (run row36647Orientation.signs 7 0x40a8a4658073a062874270424051))).map Grid.toRows)
private def box36647_10_gram579_run8 : Option (Grid 11) := box36647_10_gram579_run8Rows.map Grid.ofRows
private theorem box36647_10_gram579_run8_eq : (box36647_10_gram579_run0.bind (run row36647Orientation.signs 7 0x40a8a4658073a062874270424051)) = box36647_10_gram579_run8 := by decide +kernel

private theorem box36647_10_gram579_run : box36647_10_gram577_right.bind (run row36647Orientation.signs 15 0x40a8a4658073a06287427042405182a94265749260529842504242514051) = box36647_10_gram579_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40a8a4658073a06287427042405182a94265749260529842504242514051 box36647_10_gram579_run0_eq (box36647_10_gram579_run8_eq)

def box36647_10_gram579 : Tree 11 := .close 15 0x40a8a4658073a06287427042405182a94265749260529842504242514051
private theorem box36647_10_gram579_checked : box36647_10_gram579.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram577_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram579_run (by decide +kernel)

def box36647_10_gram577 : Tree 11 := .split 19 0x82a992a6a9615021a1652165a964615421a6426561949864915482a642a6a496a46595648654 4 5 (111268983051703) box36647_10_gram578 box36647_10_gram579
private theorem box36647_10_gram577_checked : box36647_10_gram577.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram576_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram577_run box36647_10_gram577_left_eq box36647_10_gram577_right_eq box36647_10_gram578_checked box36647_10_gram579_checked

private def box36647_10_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram576_right.bind (run row36647Orientation.signs 4 0x6541619491549564))).map Grid.toRows)
private def box36647_10_gram580_run0 : Option (Grid 11) := box36647_10_gram580_run0Rows.map Grid.ofRows
private theorem box36647_10_gram580_run0_eq : (box36647_10_gram576_right.bind (run row36647Orientation.signs 4 0x6541619491549564)) = box36647_10_gram580_run0 := by decide +kernel

private theorem box36647_10_gram580_run : box36647_10_gram576_right.bind (run row36647Orientation.signs 4 0x6541619491549564) = box36647_10_gram580_run0 :=
  box36647_10_gram580_run0_eq

def box36647_10_gram580 : Tree 11 := .close 4 0x6541619491549564
private theorem box36647_10_gram580_checked : box36647_10_gram580.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram576_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram580_run (by decide +kernel)

def box36647_10_gram576 : Tree 11 := .split 1 0x65a2 4 6 (-173895602054987) box36647_10_gram577 box36647_10_gram580
private theorem box36647_10_gram576_checked : box36647_10_gram576.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram575_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram576_run box36647_10_gram576_left_eq box36647_10_gram576_right_eq box36647_10_gram577_checked box36647_10_gram580_checked

private def box36647_10_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram575_right.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_10_gram581_run0 : Option (Grid 11) := box36647_10_gram581_run0Rows.map Grid.ofRows
private theorem box36647_10_gram581_run0_eq : (box36647_10_gram575_right.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_10_gram581_run0 := by decide +kernel

private theorem box36647_10_gram581_run : box36647_10_gram575_right.bind (run row36647Orientation.signs 2 0x61949154) = box36647_10_gram581_run0 :=
  box36647_10_gram581_run0_eq

private def box36647_10_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram581_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram581_left : Option (Grid 11) := box36647_10_gram581_leftRows.map Grid.ofRows
private theorem box36647_10_gram581_left_eq : splitChild? row36647Orientation.signs box36647_10_gram581_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram581_left := by decide +kernel

private def box36647_10_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram581_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram581_right : Option (Grid 11) := box36647_10_gram581_rightRows.map Grid.ofRows
private theorem box36647_10_gram581_right_eq : splitChild? row36647Orientation.signs box36647_10_gram581_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram581_right := by decide +kernel

private def box36647_10_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram581_left.bind (run row36647Orientation.signs 8 0x82a9984282a992a6a9614251a16521656154618481a921a66184986481a986a491a4a96442a6a496a46598648654))).map Grid.toRows)
private def box36647_10_gram582_run0 : Option (Grid 11) := box36647_10_gram582_run0Rows.map Grid.ofRows
private theorem box36647_10_gram582_run0_eq : (box36647_10_gram581_left.bind (run row36647Orientation.signs 8 0x82a9984282a992a6a9614251a16521656154618481a921a66184986481a986a491a4a96442a6a496a46598648654)) = box36647_10_gram582_run0 := by decide +kernel

private def box36647_10_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram582_run0.bind (run row36647Orientation.signs 8 0x82a9984282a992a6a9614251a16521656154618481a921a66184986481a9))).map Grid.toRows)
private def box36647_10_gram582_run8 : Option (Grid 11) := box36647_10_gram582_run8Rows.map Grid.ofRows
private theorem box36647_10_gram582_run8_eq : (box36647_10_gram582_run0.bind (run row36647Orientation.signs 8 0x82a9984282a992a6a9614251a16521656154618481a921a66184986481a9)) = box36647_10_gram582_run8 := by decide +kernel

private def box36647_10_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram582_run8.bind (run row36647Orientation.signs 7 0x82a9984282a992a6a9614251a165))).map Grid.toRows)
private def box36647_10_gram582_run16 : Option (Grid 11) := box36647_10_gram582_run16Rows.map Grid.ofRows
private theorem box36647_10_gram582_run16_eq : (box36647_10_gram582_run8.bind (run row36647Orientation.signs 7 0x82a9984282a992a6a9614251a165)) = box36647_10_gram582_run16 := by decide +kernel

private theorem box36647_10_gram582_run : box36647_10_gram581_left.bind (run row36647Orientation.signs 23 0x82a9984282a992a6a9614251a16521656154618481a921a66184986481a986a491a4a96442a6a496a46598648654) = box36647_10_gram582_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x82a9984282a992a6a9614251a16521656154618481a921a66184986481a986a491a4a96442a6a496a46598648654 box36647_10_gram582_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x82a9984282a992a6a9614251a16521656154618481a921a66184986481a9 box36647_10_gram582_run8_eq (box36647_10_gram582_run16_eq))

private def box36647_10_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram582_run16 0 0 4 5 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram582_left : Option (Grid 11) := box36647_10_gram582_leftRows.map Grid.ofRows
private theorem box36647_10_gram582_left_eq : splitChild? row36647Orientation.signs box36647_10_gram582_run16 0 0 4 5 (136319630653016) false = box36647_10_gram582_left := by decide +kernel

private def box36647_10_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram582_run16 0 0 4 5 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram582_right : Option (Grid 11) := box36647_10_gram582_rightRows.map Grid.ofRows
private theorem box36647_10_gram582_right_eq : splitChild? row36647Orientation.signs box36647_10_gram582_run16 0 0 4 5 (136319630653016) true = box36647_10_gram582_right := by decide +kernel

private def box36647_10_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram582_left.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a92165615474924265984250424251))).map Grid.toRows)
private def box36647_10_gram583_run0 : Option (Grid 11) := box36647_10_gram583_run0Rows.map Grid.ofRows
private theorem box36647_10_gram583_run0_eq : (box36647_10_gram582_left.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a92165615474924265984250424251)) = box36647_10_gram583_run0 := by decide +kernel

private def box36647_10_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram583_run0.bind (run row36647Orientation.signs 6 0x807387428042704240515021))).map Grid.toRows)
private def box36647_10_gram583_run8 : Option (Grid 11) := box36647_10_gram583_run8Rows.map Grid.ofRows
private theorem box36647_10_gram583_run8_eq : (box36647_10_gram583_run0.bind (run row36647Orientation.signs 6 0x807387428042704240515021)) = box36647_10_gram583_run8 := by decide +kernel

private theorem box36647_10_gram583_run : box36647_10_gram582_left.bind (run row36647Orientation.signs 14 0x80738742804270424051502182a92165615474924265984250424251) = box36647_10_gram583_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x80738742804270424051502182a92165615474924265984250424251 box36647_10_gram583_run0_eq (box36647_10_gram583_run8_eq)

def box36647_10_gram583 : Tree 11 := .close 14 0x80738742804270424051502182a92165615474924265984250424251
private theorem box36647_10_gram583_checked : box36647_10_gram583.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram582_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram583_run (by decide +kernel)

private def box36647_10_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram582_right.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a992a6749298425042a961425182a9216592a491a461549842a451))).map Grid.toRows)
private def box36647_10_gram584_run0 : Option (Grid 11) := box36647_10_gram584_run0Rows.map Grid.ofRows
private theorem box36647_10_gram584_run0_eq : (box36647_10_gram582_right.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a992a6749298425042a961425182a9216592a491a461549842a451)) = box36647_10_gram584_run0 := by decide +kernel

private def box36647_10_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram584_run0.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a992a6749298425042a961))).map Grid.toRows)
private def box36647_10_gram584_run8 : Option (Grid 11) := box36647_10_gram584_run8Rows.map Grid.ofRows
private theorem box36647_10_gram584_run8_eq : (box36647_10_gram584_run0.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a992a6749298425042a961)) = box36647_10_gram584_run8 := by decide +kernel

private def box36647_10_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram584_run8.bind (run row36647Orientation.signs 4 0x2084807387428042))).map Grid.toRows)
private def box36647_10_gram584_run16 : Option (Grid 11) := box36647_10_gram584_run16Rows.map Grid.ofRows
private theorem box36647_10_gram584_run16_eq : (box36647_10_gram584_run8.bind (run row36647Orientation.signs 4 0x2084807387428042)) = box36647_10_gram584_run16 := by decide +kernel

private theorem box36647_10_gram584_run : box36647_10_gram582_right.bind (run row36647Orientation.signs 20 0x20848073874280427042405182a992a6749298425042a961425182a9216592a491a461549842a451) = box36647_10_gram584_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x20848073874280427042405182a992a6749298425042a961425182a9216592a491a461549842a451 box36647_10_gram584_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x20848073874280427042405182a992a6749298425042a961 box36647_10_gram584_run8_eq (box36647_10_gram584_run16_eq))

def box36647_10_gram584 : Tree 11 := .close 20 0x20848073874280427042405182a992a6749298425042a961425182a9216592a491a461549842a451
private theorem box36647_10_gram584_checked : box36647_10_gram584.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram582_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram584_run (by decide +kernel)

def box36647_10_gram582 : Tree 11 := .split 23 0x82a9984282a992a6a9614251a16521656154618481a921a66184986481a986a491a4a96442a6a496a46598648654 4 5 (136319630653016) box36647_10_gram583 box36647_10_gram584
private theorem box36647_10_gram582_checked : box36647_10_gram582.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram581_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram582_run box36647_10_gram582_left_eq box36647_10_gram582_right_eq box36647_10_gram583_checked box36647_10_gram584_checked

private def box36647_10_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram581_right.bind (run row36647Orientation.signs 4 0x6541615461949164))).map Grid.toRows)
private def box36647_10_gram585_run0 : Option (Grid 11) := box36647_10_gram585_run0Rows.map Grid.ofRows
private theorem box36647_10_gram585_run0_eq : (box36647_10_gram581_right.bind (run row36647Orientation.signs 4 0x6541615461949164)) = box36647_10_gram585_run0 := by decide +kernel

private theorem box36647_10_gram585_run : box36647_10_gram581_right.bind (run row36647Orientation.signs 4 0x6541615461949164) = box36647_10_gram585_run0 :=
  box36647_10_gram585_run0_eq

def box36647_10_gram585 : Tree 11 := .close 4 0x6541615461949164
private theorem box36647_10_gram585_checked : box36647_10_gram585.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram581_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram585_run (by decide +kernel)

def box36647_10_gram581 : Tree 11 := .split 2 0x61949154 4 6 (-173895602054987) box36647_10_gram582 box36647_10_gram585
private theorem box36647_10_gram581_checked : box36647_10_gram581.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram575_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram581_run box36647_10_gram581_left_eq box36647_10_gram581_right_eq box36647_10_gram582_checked box36647_10_gram585_checked

def box36647_10_gram575 : Tree 11 := .split 10 0xa26565a2a26565a2a26565a2a26565a261a5a265 4 5 (123794306852360) box36647_10_gram576 box36647_10_gram581
theorem box36647_10_gram575_checked : box36647_10_gram575.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram574_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram575_run box36647_10_gram575_left_eq box36647_10_gram575_right_eq box36647_10_gram576_checked box36647_10_gram581_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
