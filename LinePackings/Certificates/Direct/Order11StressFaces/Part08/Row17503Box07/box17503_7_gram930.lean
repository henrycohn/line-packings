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
private theorem box17503_7_gram930_run : box17503_7_gram929_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram929_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram929_left

private def box17503_7_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram929_left 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram930_left : Option (Grid 11) := box17503_7_gram930_leftRows.map Grid.ofRows
private theorem box17503_7_gram930_left_eq : splitChild? row17503Orientation.signs box17503_7_gram929_left 0 0 1 8 (173097215861337) false = box17503_7_gram930_left := by decide +kernel

private def box17503_7_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram929_left 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram930_right : Option (Grid 11) := box17503_7_gram930_rightRows.map Grid.ofRows
private theorem box17503_7_gram930_right_eq : splitChild? row17503Orientation.signs box17503_7_gram929_left 0 0 1 8 (173097215861337) true = box17503_7_gram930_right := by decide +kernel

private def box17503_7_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram930_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram931_run0 : Option (Grid 11) := box17503_7_gram931_run0Rows.map Grid.ofRows
private theorem box17503_7_gram931_run0_eq : (box17503_7_gram930_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram931_run0 := by decide +kernel

private theorem box17503_7_gram931_run : box17503_7_gram930_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram931_run0 :=
  box17503_7_gram931_run0_eq

private def box17503_7_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram931_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram931_left : Option (Grid 11) := box17503_7_gram931_leftRows.map Grid.ofRows
private theorem box17503_7_gram931_left_eq : splitChild? row17503Orientation.signs box17503_7_gram931_run0 0 0 1 10 (108957103927980) false = box17503_7_gram931_left := by decide +kernel

private def box17503_7_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram931_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram931_right : Option (Grid 11) := box17503_7_gram931_rightRows.map Grid.ofRows
private theorem box17503_7_gram931_right_eq : splitChild? row17503Orientation.signs box17503_7_gram931_run0 0 0 1 10 (108957103927980) true = box17503_7_gram931_right := by decide +kernel

private def box17503_7_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram931_left.bind (run row17503Orientation.signs 7 0x54a1438151a8a08384a1a381a371))).map Grid.toRows)
private def box17503_7_gram932_run0 : Option (Grid 11) := box17503_7_gram932_run0Rows.map Grid.ofRows
private theorem box17503_7_gram932_run0_eq : (box17503_7_gram931_left.bind (run row17503Orientation.signs 7 0x54a1438151a8a08384a1a381a371)) = box17503_7_gram932_run0 := by decide +kernel

private theorem box17503_7_gram932_run : box17503_7_gram931_left.bind (run row17503Orientation.signs 7 0x54a1438151a8a08384a1a381a371) = box17503_7_gram932_run0 :=
  box17503_7_gram932_run0_eq

private def box17503_7_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram932_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram932_left : Option (Grid 11) := box17503_7_gram932_leftRows.map Grid.ofRows
private theorem box17503_7_gram932_left_eq : splitChild? row17503Orientation.signs box17503_7_gram932_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram932_left := by decide +kernel

private def box17503_7_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram932_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram932_right : Option (Grid 11) := box17503_7_gram932_rightRows.map Grid.ofRows
private theorem box17503_7_gram932_right_eq : splitChild? row17503Orientation.signs box17503_7_gram932_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram932_right := by decide +kernel

private def box17503_7_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram932_left.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28571a474a1745182a075a1a25151a8a081))).map Grid.toRows)
private def box17503_7_gram933_run0 : Option (Grid 11) := box17503_7_gram933_run0Rows.map Grid.ofRows
private theorem box17503_7_gram933_run0_eq : (box17503_7_gram932_left.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28571a474a1745182a075a1a25151a8a081)) = box17503_7_gram933_run0 := by decide +kernel

private def box17503_7_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram933_run0.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_7_gram933_run8 : Option (Grid 11) := box17503_7_gram933_run8Rows.map Grid.ofRows
private theorem box17503_7_gram933_run8_eq : (box17503_7_gram933_run0.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a285)) = box17503_7_gram933_run8 := by decide +kernel

private def box17503_7_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram933_run8.bind (run row17503Orientation.signs 2 0x927672a1))).map Grid.toRows)
private def box17503_7_gram933_run16 : Option (Grid 11) := box17503_7_gram933_run16Rows.map Grid.ofRows
private theorem box17503_7_gram933_run16_eq : (box17503_7_gram933_run8.bind (run row17503Orientation.signs 2 0x927672a1)) = box17503_7_gram933_run16 := by decide +kernel

private theorem box17503_7_gram933_run : box17503_7_gram932_left.bind (run row17503Orientation.signs 18 0x927672a121a0a28582a0a28582a0a28582a0a28571a474a1745182a075a1a25151a8a081) = box17503_7_gram933_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927672a121a0a28582a0a28582a0a28582a0a28571a474a1745182a075a1a25151a8a081 box17503_7_gram933_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927672a121a0a28582a0a28582a0a28582a0a285 box17503_7_gram933_run8_eq (box17503_7_gram933_run16_eq))

private def box17503_7_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram933_run16 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram933_left : Option (Grid 11) := box17503_7_gram933_leftRows.map Grid.ofRows
private theorem box17503_7_gram933_left_eq : splitChild? row17503Orientation.signs box17503_7_gram933_run16 0 0 1 8 (160817496562848) false = box17503_7_gram933_left := by decide +kernel

private def box17503_7_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram933_run16 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram933_right : Option (Grid 11) := box17503_7_gram933_rightRows.map Grid.ofRows
private theorem box17503_7_gram933_right_eq : splitChild? row17503Orientation.signs box17503_7_gram933_run16 0 0 1 8 (160817496562848) true = box17503_7_gram933_right := by decide +kernel

private def box17503_7_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram933_left.bind (run row17503Orientation.signs 8 0x976297a192a1a981a92121a0918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram934_run0 : Option (Grid 11) := box17503_7_gram934_run0Rows.map Grid.ofRows
private theorem box17503_7_gram934_run0_eq : (box17503_7_gram933_left.bind (run row17503Orientation.signs 8 0x976297a192a1a981a92121a0918484a1a0818031)) = box17503_7_gram934_run0 := by decide +kernel

private def box17503_7_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram934_run0.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_7_gram934_run8 : Option (Grid 11) := box17503_7_gram934_run8Rows.map Grid.ofRows
private theorem box17503_7_gram934_run8_eq : (box17503_7_gram934_run0.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_7_gram934_run8 := by decide +kernel

private theorem box17503_7_gram934_run : box17503_7_gram933_left.bind (run row17503Orientation.signs 10 0x976297a192a1a981a92121a0918484a1a0818031) = box17503_7_gram934_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x976297a192a1a981a92121a0918484a1a0818031 box17503_7_gram934_run0_eq (box17503_7_gram934_run8_eq)

def box17503_7_gram934 : Tree 11 := .close 10 0x976297a192a1a981a92121a0918484a1a0818031
private theorem box17503_7_gram934_checked : box17503_7_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram933_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram934_run (by decide +kernel)

private def box17503_7_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram933_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a091a850a89384918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram935_run0 : Option (Grid 11) := box17503_7_gram935_run0Rows.map Grid.ofRows
private theorem box17503_7_gram935_run0_eq : (box17503_7_gram933_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a091a850a89384918484a1a0818031)) = box17503_7_gram935_run0 := by decide +kernel

private def box17503_7_gram935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram935_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a98140819031))).map Grid.toRows)
private def box17503_7_gram935_run8 : Option (Grid 11) := box17503_7_gram935_run8Rows.map Grid.ofRows
private theorem box17503_7_gram935_run8_eq : (box17503_7_gram935_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a98140819031)) = box17503_7_gram935_run8 := by decide +kernel

private theorem box17503_7_gram935_run : box17503_7_gram933_right.bind (run row17503Orientation.signs 15 0x809490a2905292a1a9814081903121a091a850a89384918484a1a0818031) = box17503_7_gram935_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a9814081903121a091a850a89384918484a1a0818031 box17503_7_gram935_run0_eq (box17503_7_gram935_run8_eq)

def box17503_7_gram935 : Tree 11 := .close 15 0x809490a2905292a1a9814081903121a091a850a89384918484a1a0818031
private theorem box17503_7_gram935_checked : box17503_7_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram933_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram935_run (by decide +kernel)

def box17503_7_gram933 : Tree 11 := .split 18 0x927672a121a0a28582a0a28582a0a28582a0a28571a474a1745182a075a1a25151a8a081 1 8 (160817496562848) box17503_7_gram934 box17503_7_gram935
private theorem box17503_7_gram933_checked : box17503_7_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram932_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram933_run box17503_7_gram933_left_eq box17503_7_gram933_right_eq box17503_7_gram934_checked box17503_7_gram935_checked

private def box17503_7_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram932_right.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0a08771a4708387a174a1a98193817451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram936_run0 : Option (Grid 11) := box17503_7_gram936_run0Rows.map Grid.ofRows
private theorem box17503_7_gram936_run0_eq : (box17503_7_gram932_right.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0a08771a4708387a174a1a98193817451a25175a851a8918487a384a1a381a081)) = box17503_7_gram936_run0 := by decide +kernel

private def box17503_7_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram936_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0a08771a4708387a174a1a98193817451))).map Grid.toRows)
private def box17503_7_gram936_run8 : Option (Grid 11) := box17503_7_gram936_run8Rows.map Grid.ofRows
private theorem box17503_7_gram936_run8_eq : (box17503_7_gram936_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0a08771a4708387a174a1a98193817451)) = box17503_7_gram936_run8 := by decide +kernel

private def box17503_7_gram936_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram936_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0))).map Grid.toRows)
private def box17503_7_gram936_run16 : Option (Grid 11) := box17503_7_gram936_run16Rows.map Grid.ofRows
private theorem box17503_7_gram936_run16_eq : (box17503_7_gram936_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0)) = box17503_7_gram936_run16 := by decide +kernel

private def box17503_7_gram936_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram936_run16.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a1978182a021a0a2859183))).map Grid.toRows)
private def box17503_7_gram936_run24 : Option (Grid 11) := box17503_7_gram936_run24Rows.map Grid.ofRows
private theorem box17503_7_gram936_run24_eq : (box17503_7_gram936_run16.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a1978182a021a0a2859183)) = box17503_7_gram936_run24 := by decide +kernel

private def box17503_7_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram936_run24.bind (run row17503Orientation.signs 7 0x9183934242a121a0324042989276))).map Grid.toRows)
private def box17503_7_gram936_run32 : Option (Grid 11) := box17503_7_gram936_run32Rows.map Grid.ofRows
private theorem box17503_7_gram936_run32_eq : (box17503_7_gram936_run24.bind (run row17503Orientation.signs 7 0x9183934242a121a0324042989276)) = box17503_7_gram936_run32 := by decide +kernel

private theorem box17503_7_gram936_run : box17503_7_gram932_right.bind (run row17503Orientation.signs 39 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0a08771a4708387a174a1a98193817451a25175a851a8918487a384a1a381a081) = box17503_7_gram936_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0a08771a4708387a174a1a98193817451a25175a851a8918487a384a1a381a081 box17503_7_gram936_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0a08771a4708387a174a1a98193817451 box17503_7_gram936_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0 box17503_7_gram936_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9183934242a121a0324042989276a28592a172a1978182a021a0a2859183 box17503_7_gram936_run24_eq (box17503_7_gram936_run32_eq))))

def box17503_7_gram936 : Tree 11 := .close 39 0x9183934242a121a0324042989276a28592a172a1978182a021a0a285918340a19381425182a021a0a285918382a0a08771a4708387a174a1a98193817451a25175a851a8918487a384a1a381a081
private theorem box17503_7_gram936_checked : box17503_7_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram932_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram936_run (by decide +kernel)

def box17503_7_gram932 : Tree 11 := .split 7 0x54a1438151a8a08384a1a381a371 8 10 (-83614375205029) box17503_7_gram933 box17503_7_gram936
private theorem box17503_7_gram932_checked : box17503_7_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram931_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram932_run box17503_7_gram932_left_eq box17503_7_gram932_right_eq box17503_7_gram933_checked box17503_7_gram936_checked

private def box17503_7_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram931_right.bind (run row17503Orientation.signs 3 0xa03151a4a381))).map Grid.toRows)
private def box17503_7_gram937_run0 : Option (Grid 11) := box17503_7_gram937_run0Rows.map Grid.ofRows
private theorem box17503_7_gram937_run0_eq : (box17503_7_gram931_right.bind (run row17503Orientation.signs 3 0xa03151a4a381)) = box17503_7_gram937_run0 := by decide +kernel

private theorem box17503_7_gram937_run : box17503_7_gram931_right.bind (run row17503Orientation.signs 3 0xa03151a4a381) = box17503_7_gram937_run0 :=
  box17503_7_gram937_run0_eq

private def box17503_7_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram937_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram937_left : Option (Grid 11) := box17503_7_gram937_leftRows.map Grid.ofRows
private theorem box17503_7_gram937_left_eq : splitChild? row17503Orientation.signs box17503_7_gram937_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram937_left := by decide +kernel

private def box17503_7_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram937_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram937_right : Option (Grid 11) := box17503_7_gram937_rightRows.map Grid.ofRows
private theorem box17503_7_gram937_right_eq : splitChild? row17503Orientation.signs box17503_7_gram937_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram937_right := by decide +kernel

private def box17503_7_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram937_left.bind (run row17503Orientation.signs 7 0x74a1745187a575a154a1a25151a8))).map Grid.toRows)
private def box17503_7_gram938_run0 : Option (Grid 11) := box17503_7_gram938_run0Rows.map Grid.ofRows
private theorem box17503_7_gram938_run0_eq : (box17503_7_gram937_left.bind (run row17503Orientation.signs 7 0x74a1745187a575a154a1a25151a8)) = box17503_7_gram938_run0 := by decide +kernel

private theorem box17503_7_gram938_run : box17503_7_gram937_left.bind (run row17503Orientation.signs 7 0x74a1745187a575a154a1a25151a8) = box17503_7_gram938_run0 :=
  box17503_7_gram938_run0_eq

private def box17503_7_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram938_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram938_left : Option (Grid 11) := box17503_7_gram938_leftRows.map Grid.ofRows
private theorem box17503_7_gram938_left_eq : splitChild? row17503Orientation.signs box17503_7_gram938_run0 0 0 1 8 (160817496562848) false = box17503_7_gram938_left := by decide +kernel

private def box17503_7_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram938_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram938_right : Option (Grid 11) := box17503_7_gram938_rightRows.map Grid.ofRows
private theorem box17503_7_gram938_right_eq : splitChild? row17503Orientation.signs box17503_7_gram938_run0 0 0 1 8 (160817496562848) true = box17503_7_gram938_right := by decide +kernel

private def box17503_7_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram938_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a2859543a98193814381408182a053a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram939_run0 : Option (Grid 11) := box17503_7_gram939_run0Rows.map Grid.ofRows
private theorem box17503_7_gram939_run0_eq : (box17503_7_gram938_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a2859543a98193814381408182a053a850a8918484a1a0818031)) = box17503_7_gram939_run0 := by decide +kernel

private def box17503_7_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram939_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a2859543a98193814381))).map Grid.toRows)
private def box17503_7_gram939_run8 : Option (Grid 11) := box17503_7_gram939_run8Rows.map Grid.ofRows
private theorem box17503_7_gram939_run8_eq : (box17503_7_gram939_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a2859543a98193814381)) = box17503_7_gram939_run8 := by decide +kernel

private def box17503_7_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram939_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_7_gram939_run16 : Option (Grid 11) := box17503_7_gram939_run16Rows.map Grid.ofRows
private theorem box17503_7_gram939_run16_eq : (box17503_7_gram939_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_7_gram939_run16 := by decide +kernel

private theorem box17503_7_gram939_run : box17503_7_gram938_left.bind (run row17503Orientation.signs 19 0x809490a2905292a121a091a8a2859543a98193814381408182a053a850a8918484a1a0818031) = box17503_7_gram939_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a121a091a8a2859543a98193814381408182a053a850a8918484a1a0818031 box17503_7_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a121a091a8a2859543a98193814381 box17503_7_gram939_run8_eq (box17503_7_gram939_run16_eq))

def box17503_7_gram939 : Tree 11 := .close 19 0x809490a2905292a121a091a8a2859543a98193814381408182a053a850a8918484a1a0818031
private theorem box17503_7_gram939_checked : box17503_7_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram938_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram939_run (by decide +kernel)

private def box17503_7_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram938_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a17251425182a021a0a985a285a943954354a193814381a94182a053a891a851a8918487a184a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram940_run0 : Option (Grid 11) := box17503_7_gram940_run0Rows.map Grid.ofRows
private theorem box17503_7_gram940_run0_eq : (box17503_7_gram938_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a17251425182a021a0a985a285a943954354a193814381a94182a053a891a851a8918487a184a1a381a0818031)) = box17503_7_gram940_run0 := by decide +kernel

private def box17503_7_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram940_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a17251425182a021a0a985a285a943954354a193814381a94182a053a8))).map Grid.toRows)
private def box17503_7_gram940_run8 : Option (Grid 11) := box17503_7_gram940_run8Rows.map Grid.ofRows
private theorem box17503_7_gram940_run8_eq : (box17503_7_gram940_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a17251425182a021a0a985a285a943954354a193814381a94182a053a8)) = box17503_7_gram940_run8 := by decide +kernel

private def box17503_7_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram940_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a17251425182a021a0a985a285))).map Grid.toRows)
private def box17503_7_gram940_run16 : Option (Grid 11) := box17503_7_gram940_run16Rows.map Grid.ofRows
private theorem box17503_7_gram940_run16_eq : (box17503_7_gram940_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a17251425182a021a0a985a285)) = box17503_7_gram940_run16 := by decide +kernel

private def box17503_7_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram940_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285))).map Grid.toRows)
private def box17503_7_gram940_run24 : Option (Grid 11) := box17503_7_gram940_run24Rows.map Grid.ofRows
private theorem box17503_7_gram940_run24_eq : (box17503_7_gram940_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285)) = box17503_7_gram940_run24 := by decide +kernel

private theorem box17503_7_gram940_run : box17503_7_gram938_right.bind (run row17503Orientation.signs 30 0x429882a742a772969276a285928597a17251425182a021a0a985a285a943954354a193814381a94182a053a891a851a8918487a184a1a381a0818031) = box17503_7_gram940_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429882a742a772969276a285928597a17251425182a021a0a985a285a943954354a193814381a94182a053a891a851a8918487a184a1a381a0818031 box17503_7_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429882a742a772969276a285928597a17251425182a021a0a985a285a943954354a193814381a94182a053a8 box17503_7_gram940_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a742a772969276a285928597a17251425182a021a0a985a285 box17503_7_gram940_run16_eq (box17503_7_gram940_run24_eq)))

def box17503_7_gram940 : Tree 11 := .close 30 0x429882a742a772969276a285928597a17251425182a021a0a985a285a943954354a193814381a94182a053a891a851a8918487a184a1a381a0818031
private theorem box17503_7_gram940_checked : box17503_7_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram938_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram940_run (by decide +kernel)

def box17503_7_gram938 : Tree 11 := .split 7 0x74a1745187a575a154a1a25151a8 1 8 (160817496562848) box17503_7_gram939 box17503_7_gram940
private theorem box17503_7_gram938_checked : box17503_7_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram937_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram938_run box17503_7_gram938_left_eq box17503_7_gram938_right_eq box17503_7_gram939_checked box17503_7_gram940_checked

private def box17503_7_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram937_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a28582a075a154a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_7_gram941_run0 : Option (Grid 11) := box17503_7_gram941_run0Rows.map Grid.ofRows
private theorem box17503_7_gram941_run0_eq : (box17503_7_gram937_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a28582a075a154a1a25153a851a884a1a081)) = box17503_7_gram941_run0 := by decide +kernel

private def box17503_7_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram941_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a285))).map Grid.toRows)
private def box17503_7_gram941_run8 : Option (Grid 11) := box17503_7_gram941_run8Rows.map Grid.ofRows
private theorem box17503_7_gram941_run8_eq : (box17503_7_gram941_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a285)) = box17503_7_gram941_run8 := by decide +kernel

private def box17503_7_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram941_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_7_gram941_run16 : Option (Grid 11) := box17503_7_gram941_run16Rows.map Grid.ofRows
private theorem box17503_7_gram941_run16_eq : (box17503_7_gram941_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_7_gram941_run16 := by decide +kernel

private theorem box17503_7_gram941_run : box17503_7_gram937_right.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a285918382a0a28582a0a28582a075a154a1a25153a851a884a1a081) = box17503_7_gram941_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a285918382a0a28582a0a28582a075a154a1a25153a851a884a1a081 box17503_7_gram941_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a285918382a0a28582a0a285 box17503_7_gram941_run8_eq (box17503_7_gram941_run16_eq))

private def box17503_7_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram941_run16 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram941_left : Option (Grid 11) := box17503_7_gram941_leftRows.map Grid.ofRows
private theorem box17503_7_gram941_left_eq : splitChild? row17503Orientation.signs box17503_7_gram941_run16 0 0 1 8 (160817496562848) false = box17503_7_gram941_left := by decide +kernel

private def box17503_7_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram941_run16 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram941_right : Option (Grid 11) := box17503_7_gram941_rightRows.map Grid.ofRows
private theorem box17503_7_gram941_right_eq : splitChild? row17503Orientation.signs box17503_7_gram941_run16 0 0 1 8 (160817496562848) true = box17503_7_gram941_right := by decide +kernel

private def box17503_7_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram941_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram942_run0 : Option (Grid 11) := box17503_7_gram942_run0Rows.map Grid.ofRows
private theorem box17503_7_gram942_run0_eq : (box17503_7_gram941_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031)) = box17503_7_gram942_run0 := by decide +kernel

private def box17503_7_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram942_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a9814081903121a0))).map Grid.toRows)
private def box17503_7_gram942_run8 : Option (Grid 11) := box17503_7_gram942_run8Rows.map Grid.ofRows
private theorem box17503_7_gram942_run8_eq : (box17503_7_gram942_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a9814081903121a0)) = box17503_7_gram942_run8 := by decide +kernel

private theorem box17503_7_gram942_run : box17503_7_gram941_left.bind (run row17503Orientation.signs 15 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031) = box17503_7_gram942_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031 box17503_7_gram942_run0_eq (box17503_7_gram942_run8_eq)

def box17503_7_gram942 : Tree 11 := .close 15 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031
private theorem box17503_7_gram942_checked : box17503_7_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram941_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram942_run (by decide +kernel)

private def box17503_7_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram941_right.bind (run row17503Orientation.signs 8 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram943_run0 : Option (Grid 11) := box17503_7_gram943_run0Rows.map Grid.ofRows
private theorem box17503_7_gram943_run0_eq : (box17503_7_gram941_right.bind (run row17503Orientation.signs 8 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031)) = box17503_7_gram943_run0 := by decide +kernel

private def box17503_7_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram943_run0.bind (run row17503Orientation.signs 8 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1a98140817251903182a021a091a851a8))).map Grid.toRows)
private def box17503_7_gram943_run8 : Option (Grid 11) := box17503_7_gram943_run8Rows.map Grid.ofRows
private theorem box17503_7_gram943_run8_eq : (box17503_7_gram943_run0.bind (run row17503Orientation.signs 8 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1a98140817251903182a021a091a851a8)) = box17503_7_gram943_run8 := by decide +kernel

private def box17503_7_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram943_run8.bind (run row17503Orientation.signs 8 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1))).map Grid.toRows)
private def box17503_7_gram943_run16 : Option (Grid 11) := box17503_7_gram943_run16Rows.map Grid.ofRows
private theorem box17503_7_gram943_run16_eq : (box17503_7_gram943_run8.bind (run row17503Orientation.signs 8 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1)) = box17503_7_gram943_run16 := by decide +kernel

private def box17503_7_gram943_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram943_run16.bind (run row17503Orientation.signs 5 0x90a2a09292a190a1a041))).map Grid.toRows)
private def box17503_7_gram943_run24 : Option (Grid 11) := box17503_7_gram943_run24Rows.map Grid.ofRows
private theorem box17503_7_gram943_run24_eq : (box17503_7_gram943_run16.bind (run row17503Orientation.signs 5 0x90a2a09292a190a1a041)) = box17503_7_gram943_run24 := by decide +kernel

private theorem box17503_7_gram943_run : box17503_7_gram941_right.bind (run row17503Orientation.signs 29 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031) = box17503_7_gram943_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031 box17503_7_gram943_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1a98140817251903182a021a091a851a8 box17503_7_gram943_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1 box17503_7_gram943_run16_eq (box17503_7_gram943_run24_eq)))

def box17503_7_gram943 : Tree 11 := .close 29 0x90a2a09292a190a1a041a940a92040989276a2859084905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031
private theorem box17503_7_gram943_checked : box17503_7_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram941_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram943_run (by decide +kernel)

def box17503_7_gram941 : Tree 11 := .split 18 0xa28582a0a28582a0a285918382a0a28582a0a28582a075a154a1a25153a851a884a1a081 1 8 (160817496562848) box17503_7_gram942 box17503_7_gram943
private theorem box17503_7_gram941_checked : box17503_7_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram937_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram941_run box17503_7_gram941_left_eq box17503_7_gram941_right_eq box17503_7_gram942_checked box17503_7_gram943_checked

def box17503_7_gram937 : Tree 11 := .split 3 0xa03151a4a381 8 10 (-83614375205029) box17503_7_gram938 box17503_7_gram941
private theorem box17503_7_gram937_checked : box17503_7_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram931_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram937_run box17503_7_gram937_left_eq box17503_7_gram937_right_eq box17503_7_gram938_checked box17503_7_gram941_checked

def box17503_7_gram931 : Tree 11 := .split 1 0x8031 1 10 (108957103927980) box17503_7_gram932 box17503_7_gram937
private theorem box17503_7_gram931_checked : box17503_7_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram930_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram931_run box17503_7_gram931_left_eq box17503_7_gram931_right_eq box17503_7_gram932_checked box17503_7_gram937_checked

private def box17503_7_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram930_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_7_gram944_run0 : Option (Grid 11) := box17503_7_gram944_run0Rows.map Grid.ofRows
private theorem box17503_7_gram944_run0_eq : (box17503_7_gram930_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram944_run0 := by decide +kernel

private theorem box17503_7_gram944_run : box17503_7_gram930_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram944_run0 :=
  box17503_7_gram944_run0_eq

private def box17503_7_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram944_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram944_left : Option (Grid 11) := box17503_7_gram944_leftRows.map Grid.ofRows
private theorem box17503_7_gram944_left_eq : splitChild? row17503Orientation.signs box17503_7_gram944_run0 0 0 1 10 (108957103927980) false = box17503_7_gram944_left := by decide +kernel

private def box17503_7_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram944_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram944_right : Option (Grid 11) := box17503_7_gram944_rightRows.map Grid.ofRows
private theorem box17503_7_gram944_right_eq : splitChild? row17503Orientation.signs box17503_7_gram944_run0 0 0 1 10 (108957103927980) true = box17503_7_gram944_right := by decide +kernel

private theorem box17503_7_gram945_run : box17503_7_gram944_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram944_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram944_left

private def box17503_7_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram944_left 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram945_left : Option (Grid 11) := box17503_7_gram945_leftRows.map Grid.ofRows
private theorem box17503_7_gram945_left_eq : splitChild? row17503Orientation.signs box17503_7_gram944_left 0 0 8 10 (-83614375205029) false = box17503_7_gram945_left := by decide +kernel

private def box17503_7_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram944_left 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram945_right : Option (Grid 11) := box17503_7_gram945_rightRows.map Grid.ofRows
private theorem box17503_7_gram945_right_eq : splitChild? row17503Orientation.signs box17503_7_gram944_left 0 0 8 10 (-83614375205029) true = box17503_7_gram945_right := by decide +kernel

private def box17503_7_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram945_left.bind (run row17503Orientation.signs 8 0x71a474a17451a041403175a154a1438175a853a891a851a884a1))).map Grid.toRows)
private def box17503_7_gram946_run0 : Option (Grid 11) := box17503_7_gram946_run0Rows.map Grid.ofRows
private theorem box17503_7_gram946_run0_eq : (box17503_7_gram945_left.bind (run row17503Orientation.signs 8 0x71a474a17451a041403175a154a1438175a853a891a851a884a1)) = box17503_7_gram946_run0 := by decide +kernel

private def box17503_7_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram946_run0.bind (run row17503Orientation.signs 5 0x71a474a17451a0414031))).map Grid.toRows)
private def box17503_7_gram946_run8 : Option (Grid 11) := box17503_7_gram946_run8Rows.map Grid.ofRows
private theorem box17503_7_gram946_run8_eq : (box17503_7_gram946_run0.bind (run row17503Orientation.signs 5 0x71a474a17451a0414031)) = box17503_7_gram946_run8 := by decide +kernel

private theorem box17503_7_gram946_run : box17503_7_gram945_left.bind (run row17503Orientation.signs 13 0x71a474a17451a041403175a154a1438175a853a891a851a884a1) = box17503_7_gram946_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x71a474a17451a041403175a154a1438175a853a891a851a884a1 box17503_7_gram946_run0_eq (box17503_7_gram946_run8_eq)

private def box17503_7_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram946_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram946_left : Option (Grid 11) := box17503_7_gram946_leftRows.map Grid.ofRows
private theorem box17503_7_gram946_left_eq : splitChild? row17503Orientation.signs box17503_7_gram946_run8 0 0 1 8 (185376935159826) false = box17503_7_gram946_left := by decide +kernel

private def box17503_7_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram946_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram946_right : Option (Grid 11) := box17503_7_gram946_rightRows.map Grid.ofRows
private theorem box17503_7_gram946_right_eq : splitChild? row17503Orientation.signs box17503_7_gram946_run8 0 0 1 8 (185376935159826) true = box17503_7_gram946_right := by decide +kernel

private def box17503_7_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram946_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28591a497a17251a94182a021a091a8a985954375a154a193814381a25151a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram947_run0 : Option (Grid 11) := box17503_7_gram947_run0Rows.map Grid.ofRows
private theorem box17503_7_gram947_run0_eq : (box17503_7_gram946_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28591a497a17251a94182a021a091a8a985954375a154a193814381a25151a850a8918484a1a0818031)) = box17503_7_gram947_run0 := by decide +kernel

private def box17503_7_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram947_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28591a497a17251a94182a021a091a8a985954375a154a19381))).map Grid.toRows)
private def box17503_7_gram947_run8 : Option (Grid 11) := box17503_7_gram947_run8Rows.map Grid.ofRows
private theorem box17503_7_gram947_run8_eq : (box17503_7_gram947_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28591a497a17251a94182a021a091a8a985954375a154a19381)) = box17503_7_gram947_run8 := by decide +kernel

private def box17503_7_gram947_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram947_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28591a497a17251a941))).map Grid.toRows)
private def box17503_7_gram947_run16 : Option (Grid 11) := box17503_7_gram947_run16Rows.map Grid.ofRows
private theorem box17503_7_gram947_run16_eq : (box17503_7_gram947_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28591a497a17251a941)) = box17503_7_gram947_run16 := by decide +kernel

private def box17503_7_gram947_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram947_run16.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_7_gram947_run24 : Option (Grid 11) := box17503_7_gram947_run24Rows.map Grid.ofRows
private theorem box17503_7_gram947_run24_eq : (box17503_7_gram947_run16.bind (run row17503Orientation.signs 1 0x8051)) = box17503_7_gram947_run24 := by decide +kernel

private theorem box17503_7_gram947_run : box17503_7_gram946_left.bind (run row17503Orientation.signs 25 0x8051512021a99276a28591a497a17251a94182a021a091a8a985954375a154a193814381a25151a850a8918484a1a0818031) = box17503_7_gram947_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8051512021a99276a28591a497a17251a94182a021a091a8a985954375a154a193814381a25151a850a8918484a1a0818031 box17503_7_gram947_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8051512021a99276a28591a497a17251a94182a021a091a8a985954375a154a19381 box17503_7_gram947_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a99276a28591a497a17251a941 box17503_7_gram947_run16_eq (box17503_7_gram947_run24_eq)))

def box17503_7_gram947 : Tree 11 := .close 25 0x8051512021a99276a28591a497a17251a94182a021a091a8a985954375a154a193814381a25151a850a8918484a1a0818031
private theorem box17503_7_gram947_checked : box17503_7_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram946_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram947_run (by decide +kernel)

private def box17503_7_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram946_right.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a985954375a154a193814381a2519041215091a851a850a8a083504384a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram948_run0 : Option (Grid 11) := box17503_7_gram948_run0Rows.map Grid.ofRows
private theorem box17503_7_gram948_run0_eq : (box17503_7_gram946_right.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a985954375a154a193814381a2519041215091a851a850a8a083504384a1a381a0818031)) = box17503_7_gram948_run0 := by decide +kernel

private def box17503_7_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram948_run0.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a985954375a154a193814381a2519041215091a8))).map Grid.toRows)
private def box17503_7_gram948_run8 : Option (Grid 11) := box17503_7_gram948_run8Rows.map Grid.ofRows
private theorem box17503_7_gram948_run8_eq : (box17503_7_gram948_run0.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a985954375a154a193814381a2519041215091a8)) = box17503_7_gram948_run8 := by decide +kernel

private def box17503_7_gram948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram948_run8.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a9859543))).map Grid.toRows)
private def box17503_7_gram948_run16 : Option (Grid 11) := box17503_7_gram948_run16Rows.map Grid.ofRows
private theorem box17503_7_gram948_run16_eq : (box17503_7_gram948_run8.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a9859543)) = box17503_7_gram948_run16 := by decide +kernel

private def box17503_7_gram948_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram948_run16.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a941))).map Grid.toRows)
private def box17503_7_gram948_run24 : Option (Grid 11) := box17503_7_gram948_run24Rows.map Grid.ofRows
private theorem box17503_7_gram948_run24_eq : (box17503_7_gram948_run16.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a941)) = box17503_7_gram948_run24 := by decide +kernel

private def box17503_7_gram948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram948_run24.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a8))).map Grid.toRows)
private def box17503_7_gram948_run32 : Option (Grid 11) := box17503_7_gram948_run32Rows.map Grid.ofRows
private theorem box17503_7_gram948_run32_eq : (box17503_7_gram948_run24.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a8)) = box17503_7_gram948_run32 := by decide +kernel

private def box17503_7_gram948_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram948_run32.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276))).map Grid.toRows)
private def box17503_7_gram948_run40 : Option (Grid 11) := box17503_7_gram948_run40Rows.map Grid.ofRows
private theorem box17503_7_gram948_run40_eq : (box17503_7_gram948_run32.bind (run row17503Orientation.signs 8 0xa54154205120421021a9509840989276)) = box17503_7_gram948_run40 := by decide +kernel

private theorem box17503_7_gram948_run : box17503_7_gram946_right.bind (run row17503Orientation.signs 48 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a985954375a154a193814381a2519041215091a851a850a8a083504384a1a381a0818031) = box17503_7_gram948_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a985954375a154a193814381a2519041215091a851a850a8a083504384a1a381a0818031 box17503_7_gram948_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a985954375a154a193814381a2519041215091a8 box17503_7_gram948_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a9859543 box17503_7_gram948_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a941 box17503_7_gram948_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a8 box17503_7_gram948_run32_eq (box17503_7_gram948_run40_eq)))))

def box17503_7_gram948 : Tree 11 := .close 48 0xa54154205120421021a9509840989276905292a1a271a2517251425121a095a87296927697a192a190a1a2517251a94121a091a4a081a041403191a8a985954375a154a193814381a2519041215091a851a850a8a083504384a1a381a0818031
private theorem box17503_7_gram948_checked : box17503_7_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram946_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram948_run (by decide +kernel)

def box17503_7_gram946 : Tree 11 := .split 13 0x71a474a17451a041403175a154a1438175a853a891a851a884a1 1 8 (185376935159826) box17503_7_gram947 box17503_7_gram948
private theorem box17503_7_gram946_checked : box17503_7_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram945_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram946_run box17503_7_gram946_left_eq box17503_7_gram946_right_eq box17503_7_gram947_checked box17503_7_gram948_checked

private def box17503_7_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram945_right.bind (run row17503Orientation.signs 8 0x74a1745187a575a154a1a25191a851a8a083a381))).map Grid.toRows)
private def box17503_7_gram949_run0 : Option (Grid 11) := box17503_7_gram949_run0Rows.map Grid.ofRows
private theorem box17503_7_gram949_run0_eq : (box17503_7_gram945_right.bind (run row17503Orientation.signs 8 0x74a1745187a575a154a1a25191a851a8a083a381)) = box17503_7_gram949_run0 := by decide +kernel

private def box17503_7_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram949_run0.bind (run row17503Orientation.signs 2 0x74a17451))).map Grid.toRows)
private def box17503_7_gram949_run8 : Option (Grid 11) := box17503_7_gram949_run8Rows.map Grid.ofRows
private theorem box17503_7_gram949_run8_eq : (box17503_7_gram949_run0.bind (run row17503Orientation.signs 2 0x74a17451)) = box17503_7_gram949_run8 := by decide +kernel

private theorem box17503_7_gram949_run : box17503_7_gram945_right.bind (run row17503Orientation.signs 10 0x74a1745187a575a154a1a25191a851a8a083a381) = box17503_7_gram949_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x74a1745187a575a154a1a25191a851a8a083a381 box17503_7_gram949_run0_eq (box17503_7_gram949_run8_eq)

private def box17503_7_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram949_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram949_left : Option (Grid 11) := box17503_7_gram949_leftRows.map Grid.ofRows
private theorem box17503_7_gram949_left_eq : splitChild? row17503Orientation.signs box17503_7_gram949_run8 0 0 1 8 (185376935159826) false = box17503_7_gram949_left := by decide +kernel

private def box17503_7_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram949_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram949_right : Option (Grid 11) := box17503_7_gram949_rightRows.map Grid.ofRows
private theorem box17503_7_gram949_right_eq : splitChild? row17503Orientation.signs box17503_7_gram949_run8 0 0 1 8 (185376935159826) true = box17503_7_gram949_right := by decide +kernel

private def box17503_7_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram949_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a47251425182a021a0a985a285954375a154a19381438182a053a851a8918487a184a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram950_run0 : Option (Grid 11) := box17503_7_gram950_run0Rows.map Grid.ofRows
private theorem box17503_7_gram950_run0_eq : (box17503_7_gram949_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a47251425182a021a0a985a285954375a154a19381438182a053a851a8918487a184a1a381a0818031)) = box17503_7_gram950_run0 := by decide +kernel

private def box17503_7_gram950_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram950_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a47251425182a021a0a985a285954375a154a19381438182a0))).map Grid.toRows)
private def box17503_7_gram950_run8 : Option (Grid 11) := box17503_7_gram950_run8Rows.map Grid.ofRows
private theorem box17503_7_gram950_run8_eq : (box17503_7_gram950_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a47251425182a021a0a985a285954375a154a19381438182a0)) = box17503_7_gram950_run8 := by decide +kernel

private def box17503_7_gram950_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram950_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a47251425182a021a0))).map Grid.toRows)
private def box17503_7_gram950_run16 : Option (Grid 11) := box17503_7_gram950_run16Rows.map Grid.ofRows
private theorem box17503_7_gram950_run16_eq : (box17503_7_gram950_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a47251425182a021a0)) = box17503_7_gram950_run16 := by decide +kernel

private def box17503_7_gram950_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram950_run16.bind (run row17503Orientation.signs 4 0x429882a742a77296))).map Grid.toRows)
private def box17503_7_gram950_run24 : Option (Grid 11) := box17503_7_gram950_run24Rows.map Grid.ofRows
private theorem box17503_7_gram950_run24_eq : (box17503_7_gram950_run16.bind (run row17503Orientation.signs 4 0x429882a742a77296)) = box17503_7_gram950_run24 := by decide +kernel

private theorem box17503_7_gram950_run : box17503_7_gram949_left.bind (run row17503Orientation.signs 28 0x429882a742a772969276a285928597a47251425182a021a0a985a285954375a154a19381438182a053a851a8918487a184a1a381a0818031) = box17503_7_gram950_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x429882a742a772969276a285928597a47251425182a021a0a985a285954375a154a19381438182a053a851a8918487a184a1a381a0818031 box17503_7_gram950_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x429882a742a772969276a285928597a47251425182a021a0a985a285954375a154a19381438182a0 box17503_7_gram950_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x429882a742a772969276a285928597a47251425182a021a0 box17503_7_gram950_run16_eq (box17503_7_gram950_run24_eq)))

def box17503_7_gram950 : Tree 11 := .close 28 0x429882a742a772969276a285928597a47251425182a021a0a985a285954375a154a19381438182a053a851a8918487a184a1a381a0818031
private theorem box17503_7_gram950_checked : box17503_7_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram949_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram950_run (by decide +kernel)

private def box17503_7_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram949_right.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a154a193814381a251903121a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram951_run0 : Option (Grid 11) := box17503_7_gram951_run0Rows.map Grid.ofRows
private theorem box17503_7_gram951_run0_eq : (box17503_7_gram949_right.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a154a193814381a251903121a053a891a851a850a8918484a1a3819381a0818031)) = box17503_7_gram951_run0 := by decide +kernel

private def box17503_7_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram951_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a154a193814381a251903121a053a891a8))).map Grid.toRows)
private def box17503_7_gram951_run8 : Option (Grid 11) := box17503_7_gram951_run8Rows.map Grid.ofRows
private theorem box17503_7_gram951_run8_eq : (box17503_7_gram951_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a154a193814381a251903121a053a891a8)) = box17503_7_gram951_run8 := by decide +kernel

private def box17503_7_gram951_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram951_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a1))).map Grid.toRows)
private def box17503_7_gram951_run16 : Option (Grid 11) := box17503_7_gram951_run16Rows.map Grid.ofRows
private theorem box17503_7_gram951_run16_eq : (box17503_7_gram951_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a1)) = box17503_7_gram951_run16 := by decide +kernel

private def box17503_7_gram951_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram951_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a4))).map Grid.toRows)
private def box17503_7_gram951_run24 : Option (Grid 11) := box17503_7_gram951_run24Rows.map Grid.ofRows
private theorem box17503_7_gram951_run24_eq : (box17503_7_gram951_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a4)) = box17503_7_gram951_run24 := by decide +kernel

private def box17503_7_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram951_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a2517251))).map Grid.toRows)
private def box17503_7_gram951_run32 : Option (Grid 11) := box17503_7_gram951_run32Rows.map Grid.ofRows
private theorem box17503_7_gram951_run32_eq : (box17503_7_gram951_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a285905297a192a142a1a2517251)) = box17503_7_gram951_run32 := by decide +kernel

private def box17503_7_gram951_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram951_run32.bind (run row17503Orientation.signs 3 0x421021a94098))).map Grid.toRows)
private def box17503_7_gram951_run40 : Option (Grid 11) := box17503_7_gram951_run40Rows.map Grid.ofRows
private theorem box17503_7_gram951_run40_eq : (box17503_7_gram951_run32.bind (run row17503Orientation.signs 3 0x421021a94098)) = box17503_7_gram951_run40 := by decide +kernel

private theorem box17503_7_gram951_run : box17503_7_gram949_right.bind (run row17503Orientation.signs 43 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a154a193814381a251903121a053a891a851a850a8918484a1a3819381a0818031) = box17503_7_gram951_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a154a193814381a251903121a053a891a851a850a8918484a1a3819381a0818031 box17503_7_gram951_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a154a193814381a251903121a053a891a8 box17503_7_gram951_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a1 box17503_7_gram951_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a4 box17503_7_gram951_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x421021a940989276a285905297a192a142a1a2517251 box17503_7_gram951_run32_eq (box17503_7_gram951_run40_eq)))))

def box17503_7_gram951 : Tree 11 := .close 43 0x421021a940989276a285905297a192a142a1a25172514251a94182a021a09276a28597a491a49543725182a021a0a9859384954375a154a193814381a251903121a053a891a851a850a8918484a1a3819381a0818031
private theorem box17503_7_gram951_checked : box17503_7_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram949_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram951_run (by decide +kernel)

def box17503_7_gram949 : Tree 11 := .split 10 0x74a1745187a575a154a1a25191a851a8a083a381 1 8 (185376935159826) box17503_7_gram950 box17503_7_gram951
private theorem box17503_7_gram949_checked : box17503_7_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram945_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram949_run box17503_7_gram949_left_eq box17503_7_gram949_right_eq box17503_7_gram950_checked box17503_7_gram951_checked

def box17503_7_gram945 : Tree 11 := .split 0 0x0 8 10 (-83614375205029) box17503_7_gram946 box17503_7_gram949
private theorem box17503_7_gram945_checked : box17503_7_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram944_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram945_run box17503_7_gram945_left_eq box17503_7_gram945_right_eq box17503_7_gram946_checked box17503_7_gram949_checked

private def box17503_7_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram944_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_7_gram952_run0 : Option (Grid 11) := box17503_7_gram952_run0Rows.map Grid.ofRows
private theorem box17503_7_gram952_run0_eq : (box17503_7_gram944_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_7_gram952_run0 := by decide +kernel

private theorem box17503_7_gram952_run : box17503_7_gram944_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_7_gram952_run0 :=
  box17503_7_gram952_run0_eq

private def box17503_7_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram952_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram952_left : Option (Grid 11) := box17503_7_gram952_leftRows.map Grid.ofRows
private theorem box17503_7_gram952_left_eq : splitChild? row17503Orientation.signs box17503_7_gram952_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram952_left := by decide +kernel

private def box17503_7_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram952_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram952_right : Option (Grid 11) := box17503_7_gram952_rightRows.map Grid.ofRows
private theorem box17503_7_gram952_right_eq : splitChild? row17503Orientation.signs box17503_7_gram952_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram952_right := by decide +kernel

private def box17503_7_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram952_left.bind (run row17503Orientation.signs 5 0x745154a175a891a851a8))).map Grid.toRows)
private def box17503_7_gram953_run0 : Option (Grid 11) := box17503_7_gram953_run0Rows.map Grid.ofRows
private theorem box17503_7_gram953_run0_eq : (box17503_7_gram952_left.bind (run row17503Orientation.signs 5 0x745154a175a891a851a8)) = box17503_7_gram953_run0 := by decide +kernel

private theorem box17503_7_gram953_run : box17503_7_gram952_left.bind (run row17503Orientation.signs 5 0x745154a175a891a851a8) = box17503_7_gram953_run0 :=
  box17503_7_gram953_run0_eq

private def box17503_7_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram953_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram953_left : Option (Grid 11) := box17503_7_gram953_leftRows.map Grid.ofRows
private theorem box17503_7_gram953_left_eq : splitChild? row17503Orientation.signs box17503_7_gram953_run0 0 0 1 8 (185376935159826) false = box17503_7_gram953_left := by decide +kernel

private def box17503_7_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram953_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram953_right : Option (Grid 11) := box17503_7_gram953_rightRows.map Grid.ofRows
private theorem box17503_7_gram953_right_eq : splitChild? row17503Orientation.signs box17503_7_gram953_run0 0 0 1 8 (185376935159826) true = box17503_7_gram953_right := by decide +kernel

private def box17503_7_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram953_left.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a850a8a985954375a154a14381a0814081a251a03153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_7_gram954_run0 : Option (Grid 11) := box17503_7_gram954_run0Rows.map Grid.ofRows
private theorem box17503_7_gram954_run0_eq : (box17503_7_gram953_left.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a850a8a985954375a154a14381a0814081a251a03153a851a884a1a38193818031)) = box17503_7_gram954_run0 := by decide +kernel

private def box17503_7_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram954_run0.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a850a8a985954375a154a14381a0814081))).map Grid.toRows)
private def box17503_7_gram954_run8 : Option (Grid 11) := box17503_7_gram954_run8Rows.map Grid.ofRows
private theorem box17503_7_gram954_run8_eq : (box17503_7_gram954_run0.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a850a8a985954375a154a14381a0814081)) = box17503_7_gram954_run8 := by decide +kernel

private def box17503_7_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram954_run8.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a8))).map Grid.toRows)
private def box17503_7_gram954_run16 : Option (Grid 11) := box17503_7_gram954_run16Rows.map Grid.ofRows
private theorem box17503_7_gram954_run16_eq : (box17503_7_gram954_run8.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a8)) = box17503_7_gram954_run16 := by decide +kernel

private def box17503_7_gram954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram954_run16.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a251))).map Grid.toRows)
private def box17503_7_gram954_run24 : Option (Grid 11) := box17503_7_gram954_run24Rows.map Grid.ofRows
private theorem box17503_7_gram954_run24_eq : (box17503_7_gram954_run16.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a251)) = box17503_7_gram954_run24 := by decide +kernel

private def box17503_7_gram954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram954_run24.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a251))).map Grid.toRows)
private def box17503_7_gram954_run32 : Option (Grid 11) := box17503_7_gram954_run32Rows.map Grid.ofRows
private theorem box17503_7_gram954_run32_eq : (box17503_7_gram954_run24.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a251)) = box17503_7_gram954_run32 := by decide +kernel

private def box17503_7_gram954_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram954_run32.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210))).map Grid.toRows)
private def box17503_7_gram954_run40 : Option (Grid 11) := box17503_7_gram954_run40Rows.map Grid.ofRows
private theorem box17503_7_gram954_run40_eq : (box17503_7_gram954_run32.bind (run row17503Orientation.signs 8 0xa9329381a251a941329093809180214051204210)) = box17503_7_gram954_run40 := by decide +kernel

private def box17503_7_gram954_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram954_run40.bind (run row17503Orientation.signs 2 0xa9329381))).map Grid.toRows)
private def box17503_7_gram954_run48 : Option (Grid 11) := box17503_7_gram954_run48Rows.map Grid.ofRows
private theorem box17503_7_gram954_run48_eq : (box17503_7_gram954_run40.bind (run row17503Orientation.signs 2 0xa9329381)) = box17503_7_gram954_run48 := by decide +kernel

private theorem box17503_7_gram954_run : box17503_7_gram953_left.bind (run row17503Orientation.signs 50 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a850a8a985954375a154a14381a0814081a251a03153a851a884a1a38193818031) = box17503_7_gram954_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a850a8a985954375a154a14381a0814081a251a03153a851a884a1a38193818031 box17503_7_gram954_run0_eq (run_from_eq row17503Orientation.signs 8 34 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a850a8a985954375a154a14381a0814081 box17503_7_gram954_run8_eq (run_from_eq row17503Orientation.signs 8 26 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a8 box17503_7_gram954_run16_eq (run_from_eq row17503Orientation.signs 8 18 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a251 box17503_7_gram954_run24_eq (run_from_eq row17503Orientation.signs 8 10 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a251 box17503_7_gram954_run32_eq (run_from_eq row17503Orientation.signs 8 2 0xa9329381a251a941329093809180214051204210 box17503_7_gram954_run40_eq (box17503_7_gram954_run48_eq))))))

def box17503_7_gram954 : Tree 11 := .close 50 0xa9329381a251a941329093809180214051204210321021a9509840989276905292a1a2517251425121a095a8927697a19081a2517251a941903121a091a4a25121a091a850a8a985954375a154a14381a0814081a251a03153a851a884a1a38193818031
private theorem box17503_7_gram954_checked : box17503_7_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram953_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram954_run (by decide +kernel)

private def box17503_7_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram953_right.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a041403195a891a8a985954393814381a94153a891a851a884a150a1a381a08184318031))).map Grid.toRows)
private def box17503_7_gram955_run0 : Option (Grid 11) := box17503_7_gram955_run0Rows.map Grid.ofRows
private theorem box17503_7_gram955_run0_eq : (box17503_7_gram953_right.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a041403195a891a8a985954393814381a94153a891a851a884a150a1a381a08184318031)) = box17503_7_gram955_run0 := by decide +kernel

private def box17503_7_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram955_run0.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a041403195a891a8a985954393814381a94153a8))).map Grid.toRows)
private def box17503_7_gram955_run8 : Option (Grid 11) := box17503_7_gram955_run8Rows.map Grid.ofRows
private theorem box17503_7_gram955_run8_eq : (box17503_7_gram955_run0.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a041403195a891a8a985954393814381a94153a8)) = box17503_7_gram955_run8 := by decide +kernel

private def box17503_7_gram955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram955_run8.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a0414031))).map Grid.toRows)
private def box17503_7_gram955_run16 : Option (Grid 11) := box17503_7_gram955_run16Rows.map Grid.ofRows
private theorem box17503_7_gram955_run16_eq : (box17503_7_gram955_run8.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a0414031)) = box17503_7_gram955_run16 := by decide +kernel

private def box17503_7_gram955_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram955_run16.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251))).map Grid.toRows)
private def box17503_7_gram955_run24 : Option (Grid 11) := box17503_7_gram955_run24Rows.map Grid.ofRows
private theorem box17503_7_gram955_run24_eq : (box17503_7_gram955_run16.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251)) = box17503_7_gram955_run24 := by decide +kernel

private def box17503_7_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram955_run24.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a25121505098))).map Grid.toRows)
private def box17503_7_gram955_run32 : Option (Grid 11) := box17503_7_gram955_run32Rows.map Grid.ofRows
private theorem box17503_7_gram955_run32_eq : (box17503_7_gram955_run24.bind (run row17503Orientation.signs 8 0x6571612050989052605292a16571a25121505098)) = box17503_7_gram955_run32 := by decide +kernel

private def box17503_7_gram955_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram955_run32.bind (run row17503Orientation.signs 2 0x65716120))).map Grid.toRows)
private def box17503_7_gram955_run40 : Option (Grid 11) := box17503_7_gram955_run40Rows.map Grid.ofRows
private theorem box17503_7_gram955_run40_eq : (box17503_7_gram955_run32.bind (run row17503Orientation.signs 2 0x65716120)) = box17503_7_gram955_run40 := by decide +kernel

private theorem box17503_7_gram955_run : box17503_7_gram953_right.bind (run row17503Orientation.signs 42 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a041403195a891a8a985954393814381a94153a891a851a884a150a1a381a08184318031) = box17503_7_gram955_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a041403195a891a8a985954393814381a94153a891a851a884a150a1a381a08184318031 box17503_7_gram955_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a041403195a891a8a985954393814381a94153a8 box17503_7_gram955_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a0414031 box17503_7_gram955_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251 box17503_7_gram955_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x6571612050989052605292a16571a25121505098 box17503_7_gram955_run32_eq (box17503_7_gram955_run40_eq)))))

private def box17503_7_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram955_run40 0 0 1 10 (115292786108718) false).map Grid.toRows)
private def box17503_7_gram955_left : Option (Grid 11) := box17503_7_gram955_leftRows.map Grid.ofRows
private theorem box17503_7_gram955_left_eq : splitChild? row17503Orientation.signs box17503_7_gram955_run40 0 0 1 10 (115292786108718) false = box17503_7_gram955_left := by decide +kernel

private def box17503_7_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram955_run40 0 0 1 10 (115292786108718) true).map Grid.toRows)
private def box17503_7_gram955_right : Option (Grid 11) := box17503_7_gram955_rightRows.map Grid.ofRows
private theorem box17503_7_gram955_right_eq : splitChild? row17503Orientation.signs box17503_7_gram955_run40 0 0 1 10 (115292786108718) true = box17503_7_gram955_right := by decide +kernel

private def box17503_7_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram955_left.bind (run row17503Orientation.signs 8 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a995a851a85098729671a49052605297a175a184a174a154a192a140a1a251a941))).map Grid.toRows)
private def box17503_7_gram956_run0 : Option (Grid 11) := box17503_7_gram956_run0Rows.map Grid.ofRows
private theorem box17503_7_gram956_run0_eq : (box17503_7_gram955_left.bind (run row17503Orientation.signs 8 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a995a851a85098729671a49052605297a175a184a174a154a192a140a1a251a941)) = box17503_7_gram956_run0 := by decide +kernel

private def box17503_7_gram956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram956_run0.bind (run row17503Orientation.signs 8 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a995a851a85098729671a49052605297a1))).map Grid.toRows)
private def box17503_7_gram956_run8 : Option (Grid 11) := box17503_7_gram956_run8Rows.map Grid.ofRows
private theorem box17503_7_gram956_run8_eq : (box17503_7_gram956_run0.bind (run row17503Orientation.signs 8 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a995a851a85098729671a49052605297a1)) = box17503_7_gram956_run8 := by decide +kernel

private def box17503_7_gram956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram956_run8.bind (run row17503Orientation.signs 8 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a9))).map Grid.toRows)
private def box17503_7_gram956_run16 : Option (Grid 11) := box17503_7_gram956_run16Rows.map Grid.ofRows
private theorem box17503_7_gram956_run16_eq : (box17503_7_gram956_run8.bind (run row17503Orientation.signs 8 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a9)) = box17503_7_gram956_run16 := by decide +kernel

private def box17503_7_gram956_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram956_run16.bind (run row17503Orientation.signs 8 0x9052504292a1908191805098927642769076605274a154a1))).map Grid.toRows)
private def box17503_7_gram956_run24 : Option (Grid 11) := box17503_7_gram956_run24Rows.map Grid.ofRows
private theorem box17503_7_gram956_run24_eq : (box17503_7_gram956_run16.bind (run row17503Orientation.signs 8 0x9052504292a1908191805098927642769076605274a154a1)) = box17503_7_gram956_run24 := by decide +kernel

private def box17503_7_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram956_run24.bind (run row17503Orientation.signs 4 0x9052504292a19081))).map Grid.toRows)
private def box17503_7_gram956_run32 : Option (Grid 11) := box17503_7_gram956_run32Rows.map Grid.ofRows
private theorem box17503_7_gram956_run32_eq : (box17503_7_gram956_run24.bind (run row17503Orientation.signs 4 0x9052504292a19081)) = box17503_7_gram956_run32 := by decide +kernel

private theorem box17503_7_gram956_run : box17503_7_gram955_left.bind (run row17503Orientation.signs 36 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a995a851a85098729671a49052605297a175a184a174a154a192a140a1a251a941) = box17503_7_gram956_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a995a851a85098729671a49052605297a175a184a174a154a192a140a1a251a941 box17503_7_gram956_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a995a851a85098729671a49052605297a1 box17503_7_gram956_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a9 box17503_7_gram956_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9052504292a1908191805098927642769076605274a154a1 box17503_7_gram956_run24_eq (box17503_7_gram956_run32_eq))))

def box17503_7_gram956 : Tree 11 := .close 36 0x9052504292a1908191805098927642769076605274a154a170a16571a271725142516480215064a995a851a85098729671a49052605297a175a184a174a154a192a140a1a251a941
private theorem box17503_7_gram956_checked : box17503_7_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram955_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram956_run (by decide +kernel)

private def box17503_7_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram955_right.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480215053a891a851a851985098907691a4605297a184a154a170a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram957_run0 : Option (Grid 11) := box17503_7_gram957_run0Rows.map Grid.ofRows
private theorem box17503_7_gram957_run0_eq : (box17503_7_gram955_right.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480215053a891a851a851985098907691a4605297a184a154a170a140a1a381a081)) = box17503_7_gram957_run0 := by decide +kernel

private def box17503_7_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram957_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480215053a891a851a851985098907691a4))).map Grid.toRows)
private def box17503_7_gram957_run8 : Option (Grid 11) := box17503_7_gram957_run8Rows.map Grid.ofRows
private theorem box17503_7_gram957_run8_eq : (box17503_7_gram957_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480215053a891a851a851985098907691a4)) = box17503_7_gram957_run8 := by decide +kernel

private def box17503_7_gram957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram957_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480))).map Grid.toRows)
private def box17503_7_gram957_run16 : Option (Grid 11) := box17503_7_gram957_run16Rows.map Grid.ofRows
private theorem box17503_7_gram957_run16_eq : (box17503_7_gram957_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480)) = box17503_7_gram957_run16 := by decide +kernel

private def box17503_7_gram957_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram957_run16.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251a04140319180612051985098a6979076))).map Grid.toRows)
private def box17503_7_gram957_run24 : Option (Grid 11) := box17503_7_gram957_run24Rows.map Grid.ofRows
private theorem box17503_7_gram957_run24_eq : (box17503_7_gram957_run16.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251a04140319180612051985098a6979076)) = box17503_7_gram957_run24 := by decide +kernel

private def box17503_7_gram957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram957_run24.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251))).map Grid.toRows)
private def box17503_7_gram957_run32 : Option (Grid 11) := box17503_7_gram957_run32Rows.map Grid.ofRows
private theorem box17503_7_gram957_run32_eq : (box17503_7_gram957_run24.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251)) = box17503_7_gram957_run32 := by decide +kernel

private theorem box17503_7_gram957_run : box17503_7_gram955_right.bind (run row17503Orientation.signs 40 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480215053a891a851a851985098907691a4605297a184a154a170a140a1a381a081) = box17503_7_gram957_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480215053a891a851a851985098907691a4605297a184a154a170a140a1a381a081 box17503_7_gram957_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480215053a891a851a851985098907691a4 box17503_7_gram957_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480 box17503_7_gram957_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9062605292a160a19081a6716571a251a04140319180612051985098a6979076 box17503_7_gram957_run24_eq (box17503_7_gram957_run32_eq))))

def box17503_7_gram957 : Tree 11 := .close 40 0x9062605292a160a19081a6716571a251a04140319180612051985098a69790766194605297a175a165714351a9416480215053a891a851a851985098907691a4605297a184a154a170a140a1a381a081
private theorem box17503_7_gram957_checked : box17503_7_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram955_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram957_run (by decide +kernel)

def box17503_7_gram955 : Tree 11 := .split 42 0x6571612050989052605292a16571a251215050986194905264a995a875a192a19081a251a9419031215050a8519891a4a041403195a891a8a985954393814381a94153a891a851a884a150a1a381a08184318031 1 10 (115292786108718) box17503_7_gram956 box17503_7_gram957
private theorem box17503_7_gram955_checked : box17503_7_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram953_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram955_run box17503_7_gram955_left_eq box17503_7_gram955_right_eq box17503_7_gram956_checked box17503_7_gram957_checked

def box17503_7_gram953 : Tree 11 := .split 5 0x745154a175a891a851a8 1 8 (185376935159826) box17503_7_gram954 box17503_7_gram955
private theorem box17503_7_gram953_checked : box17503_7_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram952_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram953_run box17503_7_gram953_left_eq box17503_7_gram953_right_eq box17503_7_gram954_checked box17503_7_gram955_checked

private def box17503_7_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram952_right.bind (run row17503Orientation.signs 5 0x745175a154a191a851a8))).map Grid.toRows)
private def box17503_7_gram958_run0 : Option (Grid 11) := box17503_7_gram958_run0Rows.map Grid.ofRows
private theorem box17503_7_gram958_run0_eq : (box17503_7_gram952_right.bind (run row17503Orientation.signs 5 0x745175a154a191a851a8)) = box17503_7_gram958_run0 := by decide +kernel

private theorem box17503_7_gram958_run : box17503_7_gram952_right.bind (run row17503Orientation.signs 5 0x745175a154a191a851a8) = box17503_7_gram958_run0 :=
  box17503_7_gram958_run0_eq

private def box17503_7_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram958_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram958_left : Option (Grid 11) := box17503_7_gram958_leftRows.map Grid.ofRows
private theorem box17503_7_gram958_left_eq : splitChild? row17503Orientation.signs box17503_7_gram958_run0 0 0 1 8 (185376935159826) false = box17503_7_gram958_left := by decide +kernel

private def box17503_7_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram958_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram958_right : Option (Grid 11) := box17503_7_gram958_rightRows.map Grid.ofRows
private theorem box17503_7_gram958_right_eq : splitChild? row17503Orientation.signs box17503_7_gram958_run0 0 0 1 8 (185376935159826) true = box17503_7_gram958_right := by decide +kernel

private def box17503_7_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram958_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram959_run0 : Option (Grid 11) := box17503_7_gram959_run0Rows.map Grid.ofRows
private theorem box17503_7_gram959_run0_eq : (box17503_7_gram958_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031)) = box17503_7_gram959_run0 := by decide +kernel

private def box17503_7_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram959_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943954375a154a193814381a251a9412150))).map Grid.toRows)
private def box17503_7_gram959_run8 : Option (Grid 11) := box17503_7_gram959_run8Rows.map Grid.ofRows
private theorem box17503_7_gram959_run8_eq : (box17503_7_gram959_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943954375a154a193814381a251a9412150)) = box17503_7_gram959_run8 := by decide +kernel

private def box17503_7_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram959_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943))).map Grid.toRows)
private def box17503_7_gram959_run16 : Option (Grid 11) := box17503_7_gram959_run16Rows.map Grid.ofRows
private theorem box17503_7_gram959_run16_eq : (box17503_7_gram959_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943)) = box17503_7_gram959_run16 := by decide +kernel

private def box17503_7_gram959_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram959_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a1725182a021a0))).map Grid.toRows)
private def box17503_7_gram959_run24 : Option (Grid 11) := box17503_7_gram959_run24Rows.map Grid.ofRows
private theorem box17503_7_gram959_run24_eq : (box17503_7_gram959_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a1725182a021a0)) = box17503_7_gram959_run24 := by decide +kernel

private def box17503_7_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram959_run24.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_7_gram959_run32 : Option (Grid 11) := box17503_7_gram959_run32Rows.map Grid.ofRows
private theorem box17503_7_gram959_run32_eq : (box17503_7_gram959_run24.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_7_gram959_run32 := by decide +kernel

private theorem box17503_7_gram959_run : box17503_7_gram958_left.bind (run row17503Orientation.signs 34 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031) = box17503_7_gram959_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031 box17503_7_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943954375a154a193814381a251a9412150 box17503_7_gram959_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943 box17503_7_gram959_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a89276a28597a1725182a021a0 box17503_7_gram959_run24_eq (box17503_7_gram959_run32_eq))))

def box17503_7_gram959 : Tree 11 := .close 34 0x312032a921a993a89276a28597a1725182a021a0a28591a4a94382a093a891a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031
private theorem box17503_7_gram959_checked : box17503_7_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram958_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram959_run (by decide +kernel)

private def box17503_7_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram958_right.bind (run row17503Orientation.signs 8 0x91a491a8a985954354a193814381a251215053a851a850a8a08384a150a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram960_run0 : Option (Grid 11) := box17503_7_gram960_run0Rows.map Grid.ofRows
private theorem box17503_7_gram960_run0_eq : (box17503_7_gram958_right.bind (run row17503Orientation.signs 8 0x91a491a8a985954354a193814381a251215053a851a850a8a08384a150a1a381a0818031)) = box17503_7_gram960_run0 := by decide +kernel

private def box17503_7_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram960_run0.bind (run row17503Orientation.signs 8 0x91a491a8a985954354a193814381a251215053a8))).map Grid.toRows)
private def box17503_7_gram960_run8 : Option (Grid 11) := box17503_7_gram960_run8Rows.map Grid.ofRows
private theorem box17503_7_gram960_run8_eq : (box17503_7_gram960_run0.bind (run row17503Orientation.signs 8 0x91a491a8a985954354a193814381a251215053a8)) = box17503_7_gram960_run8 := by decide +kernel

private def box17503_7_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram960_run8.bind (run row17503Orientation.signs 2 0x91a491a8))).map Grid.toRows)
private def box17503_7_gram960_run16 : Option (Grid 11) := box17503_7_gram960_run16Rows.map Grid.ofRows
private theorem box17503_7_gram960_run16_eq : (box17503_7_gram960_run8.bind (run row17503Orientation.signs 2 0x91a491a8)) = box17503_7_gram960_run16 := by decide +kernel

private theorem box17503_7_gram960_run : box17503_7_gram958_right.bind (run row17503Orientation.signs 18 0x91a491a8a985954354a193814381a251215053a851a850a8a08384a150a1a381a0818031) = box17503_7_gram960_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x91a491a8a985954354a193814381a251215053a851a850a8a08384a150a1a381a0818031 box17503_7_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x91a491a8a985954354a193814381a251215053a8 box17503_7_gram960_run8_eq (box17503_7_gram960_run16_eq))

private def box17503_7_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram960_run16 0 0 1 10 (115292786108718) false).map Grid.toRows)
private def box17503_7_gram960_left : Option (Grid 11) := box17503_7_gram960_leftRows.map Grid.ofRows
private theorem box17503_7_gram960_left_eq : splitChild? row17503Orientation.signs box17503_7_gram960_run16 0 0 1 10 (115292786108718) false = box17503_7_gram960_left := by decide +kernel

private def box17503_7_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram960_run16 0 0 1 10 (115292786108718) true).map Grid.toRows)
private def box17503_7_gram960_right : Option (Grid 11) := box17503_7_gram960_rightRows.map Grid.ofRows
private theorem box17503_7_gram960_right_eq : splitChild? row17503Orientation.signs box17503_7_gram960_run16 0 0 1 10 (115292786108718) true = box17503_7_gram960_right := by decide +kernel

private def box17503_7_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram960_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a093a851a897a175a1a381a081a251a941))).map Grid.toRows)
private def box17503_7_gram961_run0 : Option (Grid 11) := box17503_7_gram961_run0Rows.map Grid.ofRows
private theorem box17503_7_gram961_run0_eq : (box17503_7_gram960_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a093a851a897a175a1a381a081a251a941)) = box17503_7_gram961_run0 := by decide +kernel

private def box17503_7_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram961_run0.bind (run row17503Orientation.signs 7 0x312032a921a99276a251725121a0))).map Grid.toRows)
private def box17503_7_gram961_run8 : Option (Grid 11) := box17503_7_gram961_run8Rows.map Grid.ofRows
private theorem box17503_7_gram961_run8_eq : (box17503_7_gram961_run0.bind (run row17503Orientation.signs 7 0x312032a921a99276a251725121a0)) = box17503_7_gram961_run8 := by decide +kernel

private theorem box17503_7_gram961_run : box17503_7_gram960_left.bind (run row17503Orientation.signs 15 0x312032a921a99276a251725121a093a851a897a175a1a381a081a251a941) = box17503_7_gram961_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a99276a251725121a093a851a897a175a1a381a081a251a941 box17503_7_gram961_run0_eq (box17503_7_gram961_run8_eq)

def box17503_7_gram961 : Tree 11 := .close 15 0x312032a921a99276a251725121a093a851a897a175a1a381a081a251a941
private theorem box17503_7_gram961_checked : box17503_7_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram960_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram961_run (by decide +kernel)

private def box17503_7_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram960_right.bind (run row17503Orientation.signs 8 0x321032542154429332109276427692a1a251725121a064a993a8729697a175a174a154a192a14381a2514251a94121a091a851a891a484a1a381a081))).map Grid.toRows)
private def box17503_7_gram962_run0 : Option (Grid 11) := box17503_7_gram962_run0Rows.map Grid.ofRows
private theorem box17503_7_gram962_run0_eq : (box17503_7_gram960_right.bind (run row17503Orientation.signs 8 0x321032542154429332109276427692a1a251725121a064a993a8729697a175a174a154a192a14381a2514251a94121a091a851a891a484a1a381a081)) = box17503_7_gram962_run0 := by decide +kernel

private def box17503_7_gram962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram962_run0.bind (run row17503Orientation.signs 8 0x321032542154429332109276427692a1a251725121a064a993a8729697a175a174a154a192a14381a2514251))).map Grid.toRows)
private def box17503_7_gram962_run8 : Option (Grid 11) := box17503_7_gram962_run8Rows.map Grid.ofRows
private theorem box17503_7_gram962_run8_eq : (box17503_7_gram962_run0.bind (run row17503Orientation.signs 8 0x321032542154429332109276427692a1a251725121a064a993a8729697a175a174a154a192a14381a2514251)) = box17503_7_gram962_run8 := by decide +kernel

private def box17503_7_gram962_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram962_run8.bind (run row17503Orientation.signs 8 0x321032542154429332109276427692a1a251725121a064a993a87296))).map Grid.toRows)
private def box17503_7_gram962_run16 : Option (Grid 11) := box17503_7_gram962_run16Rows.map Grid.ofRows
private theorem box17503_7_gram962_run16_eq : (box17503_7_gram962_run8.bind (run row17503Orientation.signs 8 0x321032542154429332109276427692a1a251725121a064a993a87296)) = box17503_7_gram962_run16 := by decide +kernel

private def box17503_7_gram962_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram962_run16.bind (run row17503Orientation.signs 6 0x321032542154429332109276))).map Grid.toRows)
private def box17503_7_gram962_run24 : Option (Grid 11) := box17503_7_gram962_run24Rows.map Grid.ofRows
private theorem box17503_7_gram962_run24_eq : (box17503_7_gram962_run16.bind (run row17503Orientation.signs 6 0x321032542154429332109276)) = box17503_7_gram962_run24 := by decide +kernel

private theorem box17503_7_gram962_run : box17503_7_gram960_right.bind (run row17503Orientation.signs 30 0x321032542154429332109276427692a1a251725121a064a993a8729697a175a174a154a192a14381a2514251a94121a091a851a891a484a1a381a081) = box17503_7_gram962_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032542154429332109276427692a1a251725121a064a993a8729697a175a174a154a192a14381a2514251a94121a091a851a891a484a1a381a081 box17503_7_gram962_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032542154429332109276427692a1a251725121a064a993a8729697a175a174a154a192a14381a2514251 box17503_7_gram962_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032542154429332109276427692a1a251725121a064a993a87296 box17503_7_gram962_run16_eq (box17503_7_gram962_run24_eq)))

def box17503_7_gram962 : Tree 11 := .close 30 0x321032542154429332109276427692a1a251725121a064a993a8729697a175a174a154a192a14381a2514251a94121a091a851a891a484a1a381a081
private theorem box17503_7_gram962_checked : box17503_7_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram960_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram962_run (by decide +kernel)

def box17503_7_gram960 : Tree 11 := .split 18 0x91a491a8a985954354a193814381a251215053a851a850a8a08384a150a1a381a0818031 1 10 (115292786108718) box17503_7_gram961 box17503_7_gram962
private theorem box17503_7_gram960_checked : box17503_7_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram958_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram960_run box17503_7_gram960_left_eq box17503_7_gram960_right_eq box17503_7_gram961_checked box17503_7_gram962_checked

def box17503_7_gram958 : Tree 11 := .split 5 0x745175a154a191a851a8 1 8 (185376935159826) box17503_7_gram959 box17503_7_gram960
private theorem box17503_7_gram958_checked : box17503_7_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram952_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram958_run box17503_7_gram958_left_eq box17503_7_gram958_right_eq box17503_7_gram959_checked box17503_7_gram960_checked

def box17503_7_gram952 : Tree 11 := .split 2 0x91a451a4 8 10 (-83614375205029) box17503_7_gram953 box17503_7_gram958
private theorem box17503_7_gram952_checked : box17503_7_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram944_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram952_run box17503_7_gram952_left_eq box17503_7_gram952_right_eq box17503_7_gram953_checked box17503_7_gram958_checked

def box17503_7_gram944 : Tree 11 := .split 1 0x8431 1 10 (108957103927980) box17503_7_gram945 box17503_7_gram952
private theorem box17503_7_gram944_checked : box17503_7_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram930_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram944_run box17503_7_gram944_left_eq box17503_7_gram944_right_eq box17503_7_gram945_checked box17503_7_gram952_checked

def box17503_7_gram930 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram931 box17503_7_gram944
theorem box17503_7_gram930_checked : box17503_7_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram929_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram930_run box17503_7_gram930_left_eq box17503_7_gram930_right_eq box17503_7_gram931_checked box17503_7_gram944_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
