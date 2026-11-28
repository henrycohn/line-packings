module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram147_run : box17503_10_gram146_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram146_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram146_left

private def box17503_10_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram146_left 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram147_left : Option (Grid 11) := box17503_10_gram147_leftRows.map Grid.ofRows
private theorem box17503_10_gram147_left_eq : splitChild? row17503Orientation.signs box17503_10_gram146_left 0 0 8 10 (-173895602054987) false = box17503_10_gram147_left := by decide +kernel

private def box17503_10_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram146_left 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram147_right : Option (Grid 11) := box17503_10_gram147_rightRows.map Grid.ofRows
private theorem box17503_10_gram147_right_eq : splitChild? row17503Orientation.signs box17503_10_gram146_left 0 0 8 10 (-173895602054987) true = box17503_10_gram147_right := by decide +kernel

private def box17503_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram147_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_10_gram148_run0 : Option (Grid 11) := box17503_10_gram148_run0Rows.map Grid.ofRows
private theorem box17503_10_gram148_run0_eq : (box17503_10_gram147_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_10_gram148_run0 := by decide +kernel

private theorem box17503_10_gram148_run : box17503_10_gram147_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_10_gram148_run0 :=
  box17503_10_gram148_run0_eq

private def box17503_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram148_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram148_left : Option (Grid 11) := box17503_10_gram148_leftRows.map Grid.ofRows
private theorem box17503_10_gram148_left_eq : splitChild? row17503Orientation.signs box17503_10_gram148_run0 0 0 1 8 (126034387028458) false = box17503_10_gram148_left := by decide +kernel

private def box17503_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram148_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram148_right : Option (Grid 11) := box17503_10_gram148_rightRows.map Grid.ofRows
private theorem box17503_10_gram148_right_eq : splitChild? row17503Orientation.signs box17503_10_gram148_run0 0 0 1 8 (126034387028458) true = box17503_10_gram148_right := by decide +kernel

private def box17503_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram148_left.bind (run row17503Orientation.signs 8 0x518353a8a3414381908190a1a081a0419041a984918484a140818031))).map Grid.toRows)
private def box17503_10_gram149_run0 : Option (Grid 11) := box17503_10_gram149_run0Rows.map Grid.ofRows
private theorem box17503_10_gram149_run0_eq : (box17503_10_gram148_left.bind (run row17503Orientation.signs 8 0x518353a8a3414381908190a1a081a0419041a984918484a140818031)) = box17503_10_gram149_run0 := by decide +kernel

private def box17503_10_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram149_run0.bind (run row17503Orientation.signs 6 0x518353a8a3414381908190a1))).map Grid.toRows)
private def box17503_10_gram149_run8 : Option (Grid 11) := box17503_10_gram149_run8Rows.map Grid.ofRows
private theorem box17503_10_gram149_run8_eq : (box17503_10_gram149_run0.bind (run row17503Orientation.signs 6 0x518353a8a3414381908190a1)) = box17503_10_gram149_run8 := by decide +kernel

private theorem box17503_10_gram149_run : box17503_10_gram148_left.bind (run row17503Orientation.signs 14 0x518353a8a3414381908190a1a081a0419041a984918484a140818031) = box17503_10_gram149_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x518353a8a3414381908190a1a081a0419041a984918484a140818031 box17503_10_gram149_run0_eq (box17503_10_gram149_run8_eq)

private def box17503_10_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram149_run8 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram149_left : Option (Grid 11) := box17503_10_gram149_leftRows.map Grid.ofRows
private theorem box17503_10_gram149_left_eq : splitChild? row17503Orientation.signs box17503_10_gram149_run8 0 0 1 10 (61167687849076) false = box17503_10_gram149_left := by decide +kernel

private def box17503_10_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram149_run8 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram149_right : Option (Grid 11) := box17503_10_gram149_rightRows.map Grid.ofRows
private theorem box17503_10_gram149_right_eq : splitChild? row17503Orientation.signs box17503_10_gram149_run8 0 0 1 10 (61167687849076) true = box17503_10_gram149_right := by decide +kernel

private def box17503_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram149_left.bind (run row17503Orientation.signs 2 0x97a1a980))).map Grid.toRows)
private def box17503_10_gram150_run0 : Option (Grid 11) := box17503_10_gram150_run0Rows.map Grid.ofRows
private theorem box17503_10_gram150_run0_eq : (box17503_10_gram149_left.bind (run row17503Orientation.signs 2 0x97a1a980)) = box17503_10_gram150_run0 := by decide +kernel

private theorem box17503_10_gram150_run : box17503_10_gram149_left.bind (run row17503Orientation.signs 2 0x97a1a980) = box17503_10_gram150_run0 :=
  box17503_10_gram150_run0_eq

private def box17503_10_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram150_run0 0 0 8 10 (-186420925855644) false).map Grid.toRows)
private def box17503_10_gram150_left : Option (Grid 11) := box17503_10_gram150_leftRows.map Grid.ofRows
private theorem box17503_10_gram150_left_eq : splitChild? row17503Orientation.signs box17503_10_gram150_run0 0 0 8 10 (-186420925855644) false = box17503_10_gram150_left := by decide +kernel

private def box17503_10_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram150_run0 0 0 8 10 (-186420925855644) true).map Grid.toRows)
private def box17503_10_gram150_right : Option (Grid 11) := box17503_10_gram150_rightRows.map Grid.ofRows
private theorem box17503_10_gram150_right_eq : splitChild? row17503Orientation.signs box17503_10_gram150_run0 0 0 8 10 (-186420925855644) true = box17503_10_gram150_right := by decide +kernel

private def box17503_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram150_left.bind (run row17503Orientation.signs 8 0xa096a0855062605290a160a1a671657161a9a6976194918475a184a0a98064a975a851a850a8908497a187a1a08184a0a980))).map Grid.toRows)
private def box17503_10_gram151_run0 : Option (Grid 11) := box17503_10_gram151_run0Rows.map Grid.ofRows
private theorem box17503_10_gram151_run0_eq : (box17503_10_gram150_left.bind (run row17503Orientation.signs 8 0xa096a0855062605290a160a1a671657161a9a6976194918475a184a0a98064a975a851a850a8908497a187a1a08184a0a980)) = box17503_10_gram151_run0 := by decide +kernel

private def box17503_10_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram151_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605290a160a1a671657161a9a6976194918475a184a0a98064a975a8))).map Grid.toRows)
private def box17503_10_gram151_run8 : Option (Grid 11) := box17503_10_gram151_run8Rows.map Grid.ofRows
private theorem box17503_10_gram151_run8_eq : (box17503_10_gram151_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605290a160a1a671657161a9a6976194918475a184a0a98064a975a8)) = box17503_10_gram151_run8 := by decide +kernel

private def box17503_10_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram151_run8.bind (run row17503Orientation.signs 8 0xa096a0855062605290a160a1a671657161a9))).map Grid.toRows)
private def box17503_10_gram151_run16 : Option (Grid 11) := box17503_10_gram151_run16Rows.map Grid.ofRows
private theorem box17503_10_gram151_run16_eq : (box17503_10_gram151_run8.bind (run row17503Orientation.signs 8 0xa096a0855062605290a160a1a671657161a9)) = box17503_10_gram151_run16 := by decide +kernel

private def box17503_10_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram151_run16.bind (run row17503Orientation.signs 1 0xa096))).map Grid.toRows)
private def box17503_10_gram151_run24 : Option (Grid 11) := box17503_10_gram151_run24Rows.map Grid.ofRows
private theorem box17503_10_gram151_run24_eq : (box17503_10_gram151_run16.bind (run row17503Orientation.signs 1 0xa096)) = box17503_10_gram151_run24 := by decide +kernel

private theorem box17503_10_gram151_run : box17503_10_gram150_left.bind (run row17503Orientation.signs 25 0xa096a0855062605290a160a1a671657161a9a6976194918475a184a0a98064a975a851a850a8908497a187a1a08184a0a980) = box17503_10_gram151_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa096a0855062605290a160a1a671657161a9a6976194918475a184a0a98064a975a851a850a8908497a187a1a08184a0a980 box17503_10_gram151_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa096a0855062605290a160a1a671657161a9a6976194918475a184a0a98064a975a8 box17503_10_gram151_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa096a0855062605290a160a1a671657161a9 box17503_10_gram151_run16_eq (box17503_10_gram151_run24_eq)))

def box17503_10_gram151 : Tree 11 := .close 25 0xa096a0855062605290a160a1a671657161a9a6976194918475a184a0a98064a975a851a850a8908497a187a1a08184a0a980
private theorem box17503_10_gram151_checked : box17503_10_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram150_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram151_run (by decide +kernel)

private def box17503_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram150_right.bind (run row17503Orientation.signs 8 0x9276728575a192a182a1a2512180215075a851a850a882a550a287a1a081))).map Grid.toRows)
private def box17503_10_gram152_run0 : Option (Grid 11) := box17503_10_gram152_run0Rows.map Grid.ofRows
private theorem box17503_10_gram152_run0_eq : (box17503_10_gram150_right.bind (run row17503Orientation.signs 8 0x9276728575a192a182a1a2512180215075a851a850a882a550a287a1a081)) = box17503_10_gram152_run0 := by decide +kernel

private def box17503_10_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram152_run0.bind (run row17503Orientation.signs 7 0x9276728575a192a182a1a2512180))).map Grid.toRows)
private def box17503_10_gram152_run8 : Option (Grid 11) := box17503_10_gram152_run8Rows.map Grid.ofRows
private theorem box17503_10_gram152_run8_eq : (box17503_10_gram152_run0.bind (run row17503Orientation.signs 7 0x9276728575a192a182a1a2512180)) = box17503_10_gram152_run8 := by decide +kernel

private theorem box17503_10_gram152_run : box17503_10_gram150_right.bind (run row17503Orientation.signs 15 0x9276728575a192a182a1a2512180215075a851a850a882a550a287a1a081) = box17503_10_gram152_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9276728575a192a182a1a2512180215075a851a850a882a550a287a1a081 box17503_10_gram152_run0_eq (box17503_10_gram152_run8_eq)

def box17503_10_gram152 : Tree 11 := .close 15 0x9276728575a192a182a1a2512180215075a851a850a882a550a287a1a081
private theorem box17503_10_gram152_checked : box17503_10_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram150_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram152_run (by decide +kernel)

def box17503_10_gram150 : Tree 11 := .split 2 0x97a1a980 8 10 (-186420925855644) box17503_10_gram151 box17503_10_gram152
private theorem box17503_10_gram150_checked : box17503_10_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram149_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram150_run box17503_10_gram150_left_eq box17503_10_gram150_right_eq box17503_10_gram151_checked box17503_10_gram152_checked

private def box17503_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram149_right.bind (run row17503Orientation.signs 6 0x64a997a1a980908484a1a081))).map Grid.toRows)
private def box17503_10_gram153_run0 : Option (Grid 11) := box17503_10_gram153_run0Rows.map Grid.ofRows
private theorem box17503_10_gram153_run0_eq : (box17503_10_gram149_right.bind (run row17503Orientation.signs 6 0x64a997a1a980908484a1a081)) = box17503_10_gram153_run0 := by decide +kernel

private theorem box17503_10_gram153_run : box17503_10_gram149_right.bind (run row17503Orientation.signs 6 0x64a997a1a980908484a1a081) = box17503_10_gram153_run0 :=
  box17503_10_gram153_run0_eq

private def box17503_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram153_run0 0 0 8 10 (-186420925855644) false).map Grid.toRows)
private def box17503_10_gram153_left : Option (Grid 11) := box17503_10_gram153_leftRows.map Grid.ofRows
private theorem box17503_10_gram153_left_eq : splitChild? row17503Orientation.signs box17503_10_gram153_run0 0 0 8 10 (-186420925855644) false = box17503_10_gram153_left := by decide +kernel

private def box17503_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram153_run0 0 0 8 10 (-186420925855644) true).map Grid.toRows)
private def box17503_10_gram153_right : Option (Grid 11) := box17503_10_gram153_rightRows.map Grid.ofRows
private theorem box17503_10_gram153_right_eq : splitChild? row17503Orientation.signs box17503_10_gram153_run0 0 0 8 10 (-186420925855644) true = box17503_10_gram153_right := by decide +kernel

private def box17503_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram153_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18271a251218051a87296518387a192a121a0a98087a953a891a8a381a081a980))).map Grid.toRows)
private def box17503_10_gram154_run0 : Option (Grid 11) := box17503_10_gram154_run0Rows.map Grid.ofRows
private theorem box17503_10_gram154_run0_eq : (box17503_10_gram153_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18271a251218051a87296518387a192a121a0a98087a953a891a8a381a081a980)) = box17503_10_gram154_run0 := by decide +kernel

private def box17503_10_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram154_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18271a251218051a87296518387a192a1))).map Grid.toRows)
private def box17503_10_gram154_run8 : Option (Grid 11) := box17503_10_gram154_run8Rows.map Grid.ofRows
private theorem box17503_10_gram154_run8_eq : (box17503_10_gram154_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18271a251218051a87296518387a192a1)) = box17503_10_gram154_run8 := by decide +kernel

private def box17503_10_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram154_run8.bind (run row17503Orientation.signs 6 0x21a772969276a28592a172a1))).map Grid.toRows)
private def box17503_10_gram154_run16 : Option (Grid 11) := box17503_10_gram154_run16Rows.map Grid.ofRows
private theorem box17503_10_gram154_run16_eq : (box17503_10_gram154_run8.bind (run row17503Orientation.signs 6 0x21a772969276a28592a172a1)) = box17503_10_gram154_run16 := by decide +kernel

private theorem box17503_10_gram154_run : box17503_10_gram153_left.bind (run row17503Orientation.signs 22 0x21a772969276a28592a172a18271a251218051a87296518387a192a121a0a98087a953a891a8a381a081a980) = box17503_10_gram154_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a772969276a28592a172a18271a251218051a87296518387a192a121a0a98087a953a891a8a381a081a980 box17503_10_gram154_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a772969276a28592a172a18271a251218051a87296518387a192a1 box17503_10_gram154_run8_eq (box17503_10_gram154_run16_eq))

def box17503_10_gram154 : Tree 11 := .close 22 0x21a772969276a28592a172a18271a251218051a87296518387a192a121a0a98087a953a891a8a381a081a980
private theorem box17503_10_gram154_checked : box17503_10_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram153_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram154_run (by decide +kernel)

private def box17503_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram153_right.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182a1a251218082404296927682a592a1725142a021a0918475a1a25184a075a851a8718387a1a081))).map Grid.toRows)
private def box17503_10_gram155_run0 : Option (Grid 11) := box17503_10_gram155_run0Rows.map Grid.ofRows
private theorem box17503_10_gram155_run0_eq : (box17503_10_gram153_right.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182a1a251218082404296927682a592a1725142a021a0918475a1a25184a075a851a8718387a1a081)) = box17503_10_gram155_run0 := by decide +kernel

private def box17503_10_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram155_run0.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182a1a251218082404296927682a592a1725142a021a09184))).map Grid.toRows)
private def box17503_10_gram155_run8 : Option (Grid 11) := box17503_10_gram155_run8Rows.map Grid.ofRows
private theorem box17503_10_gram155_run8_eq : (box17503_10_gram155_run0.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182a1a251218082404296927682a592a1725142a021a09184)) = box17503_10_gram155_run8 := by decide +kernel

private def box17503_10_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram155_run8.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182a1a25121808240))).map Grid.toRows)
private def box17503_10_gram155_run16 : Option (Grid 11) := box17503_10_gram155_run16Rows.map Grid.ofRows
private theorem box17503_10_gram155_run16_eq : (box17503_10_gram155_run8.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182a1a25121808240)) = box17503_10_gram155_run16 := by decide +kernel

private def box17503_10_gram155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram155_run16.bind (run row17503Orientation.signs 1 0x2187))).map Grid.toRows)
private def box17503_10_gram155_run24 : Option (Grid 11) := box17503_10_gram155_run24Rows.map Grid.ofRows
private theorem box17503_10_gram155_run24_eq : (box17503_10_gram155_run16.bind (run row17503Orientation.signs 1 0x2187)) = box17503_10_gram155_run24 := by decide +kernel

private theorem box17503_10_gram155_run : box17503_10_gram153_right.bind (run row17503Orientation.signs 25 0x2187729682a5a28592a182a1a251218082404296927682a592a1725142a021a0918475a1a25184a075a851a8718387a1a081) = box17503_10_gram155_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x2187729682a5a28592a182a1a251218082404296927682a592a1725142a021a0918475a1a25184a075a851a8718387a1a081 box17503_10_gram155_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x2187729682a5a28592a182a1a251218082404296927682a592a1725142a021a09184 box17503_10_gram155_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x2187729682a5a28592a182a1a25121808240 box17503_10_gram155_run16_eq (box17503_10_gram155_run24_eq)))

def box17503_10_gram155 : Tree 11 := .close 25 0x2187729682a5a28592a182a1a251218082404296927682a592a1725142a021a0918475a1a25184a075a851a8718387a1a081
private theorem box17503_10_gram155_checked : box17503_10_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram153_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram155_run (by decide +kernel)

def box17503_10_gram153 : Tree 11 := .split 6 0x64a997a1a980908484a1a081 8 10 (-186420925855644) box17503_10_gram154 box17503_10_gram155
private theorem box17503_10_gram153_checked : box17503_10_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram149_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram153_run box17503_10_gram153_left_eq box17503_10_gram153_right_eq box17503_10_gram154_checked box17503_10_gram155_checked

def box17503_10_gram149 : Tree 11 := .split 14 0x518353a8a3414381908190a1a081a0419041a984918484a140818031 1 10 (61167687849076) box17503_10_gram150 box17503_10_gram153
private theorem box17503_10_gram149_checked : box17503_10_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram148_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram149_run box17503_10_gram149_left_eq box17503_10_gram149_right_eq box17503_10_gram150_checked box17503_10_gram153_checked

private def box17503_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram148_right.bind (run row17503Orientation.signs 8 0xa980908190a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031))).map Grid.toRows)
private def box17503_10_gram156_run0 : Option (Grid 11) := box17503_10_gram156_run0Rows.map Grid.ofRows
private theorem box17503_10_gram156_run0_eq : (box17503_10_gram148_right.bind (run row17503Orientation.signs 8 0xa980908190a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031)) = box17503_10_gram156_run0 := by decide +kernel

private def box17503_10_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram156_run0.bind (run row17503Orientation.signs 8 0xa980908190a1a0414031a98090a14381a0414031))).map Grid.toRows)
private def box17503_10_gram156_run8 : Option (Grid 11) := box17503_10_gram156_run8Rows.map Grid.ofRows
private theorem box17503_10_gram156_run8_eq : (box17503_10_gram156_run0.bind (run row17503Orientation.signs 8 0xa980908190a1a0414031a98090a14381a0414031)) = box17503_10_gram156_run8 := by decide +kernel

private def box17503_10_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram156_run8.bind (run row17503Orientation.signs 2 0xa9809081))).map Grid.toRows)
private def box17503_10_gram156_run16 : Option (Grid 11) := box17503_10_gram156_run16Rows.map Grid.ofRows
private theorem box17503_10_gram156_run16_eq : (box17503_10_gram156_run8.bind (run row17503Orientation.signs 2 0xa9809081)) = box17503_10_gram156_run16 := by decide +kernel

private theorem box17503_10_gram156_run : box17503_10_gram148_right.bind (run row17503Orientation.signs 18 0xa980908190a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031) = box17503_10_gram156_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa980908190a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031 box17503_10_gram156_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa980908190a1a0414031a98090a14381a0414031 box17503_10_gram156_run8_eq (box17503_10_gram156_run16_eq))

private def box17503_10_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram156_run16 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram156_left : Option (Grid 11) := box17503_10_gram156_leftRows.map Grid.ofRows
private theorem box17503_10_gram156_left_eq : splitChild? row17503Orientation.signs box17503_10_gram156_run16 0 0 1 10 (61167687849076) false = box17503_10_gram156_left := by decide +kernel

private def box17503_10_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram156_run16 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram156_right : Option (Grid 11) := box17503_10_gram156_rightRows.map Grid.ofRows
private theorem box17503_10_gram156_right_eq : splitChild? row17503Orientation.signs box17503_10_gram156_run16 0 0 1 10 (61167687849076) true = box17503_10_gram156_right := by decide +kernel

private def box17503_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram156_left.bind (run row17503Orientation.signs 5 0x619464a997a190a1a041))).map Grid.toRows)
private def box17503_10_gram157_run0 : Option (Grid 11) := box17503_10_gram157_run0Rows.map Grid.ofRows
private theorem box17503_10_gram157_run0_eq : (box17503_10_gram156_left.bind (run row17503Orientation.signs 5 0x619464a997a190a1a041)) = box17503_10_gram157_run0 := by decide +kernel

private theorem box17503_10_gram157_run : box17503_10_gram156_left.bind (run row17503Orientation.signs 5 0x619464a997a190a1a041) = box17503_10_gram157_run0 :=
  box17503_10_gram157_run0_eq

private def box17503_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram157_run0 0 0 8 10 (-186420925855644) false).map Grid.toRows)
private def box17503_10_gram157_left : Option (Grid 11) := box17503_10_gram157_leftRows.map Grid.ofRows
private theorem box17503_10_gram157_left_eq : splitChild? row17503Orientation.signs box17503_10_gram157_run0 0 0 8 10 (-186420925855644) false = box17503_10_gram157_left := by decide +kernel

private def box17503_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram157_run0 0 0 8 10 (-186420925855644) true).map Grid.toRows)
private def box17503_10_gram157_right : Option (Grid 11) := box17503_10_gram157_rightRows.map Grid.ofRows
private theorem box17503_10_gram157_right_eq : splitChild? row17503Orientation.signs box17503_10_gram157_run0 0 0 8 10 (-186420925855644) true = box17503_10_gram157_right := by decide +kernel

private def box17503_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram157_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980))).map Grid.toRows)
private def box17503_10_gram158_run0 : Option (Grid 11) := box17503_10_gram158_run0Rows.map Grid.ofRows
private theorem box17503_10_gram158_run0_eq : (box17503_10_gram157_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980)) = box17503_10_gram158_run0 := by decide +kernel

private def box17503_10_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram158_run0.bind (run row17503Orientation.signs 7 0xa085506265a160a1a671512061a9))).map Grid.toRows)
private def box17503_10_gram158_run8 : Option (Grid 11) := box17503_10_gram158_run8Rows.map Grid.ofRows
private theorem box17503_10_gram158_run8_eq : (box17503_10_gram158_run0.bind (run row17503Orientation.signs 7 0xa085506265a160a1a671512061a9)) = box17503_10_gram158_run8 := by decide +kernel

private theorem box17503_10_gram158_run : box17503_10_gram157_left.bind (run row17503Orientation.signs 15 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980) = box17503_10_gram158_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980 box17503_10_gram158_run0_eq (box17503_10_gram158_run8_eq)

def box17503_10_gram158 : Tree 11 := .close 15 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980
private theorem box17503_10_gram158_checked : box17503_10_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram157_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram158_run (by decide +kernel)

private def box17503_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram157_right.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a25121a051a8a285a980512050a882a590a1a081))).map Grid.toRows)
private def box17503_10_gram159_run0 : Option (Grid 11) := box17503_10_gram159_run0Rows.map Grid.ofRows
private theorem box17503_10_gram159_run0_eq : (box17503_10_gram157_right.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a25121a051a8a285a980512050a882a590a1a081)) = box17503_10_gram159_run0 := by decide +kernel

private def box17503_10_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram159_run0.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a25121a0))).map Grid.toRows)
private def box17503_10_gram159_run8 : Option (Grid 11) := box17503_10_gram159_run8Rows.map Grid.ofRows
private theorem box17503_10_gram159_run8_eq : (box17503_10_gram159_run0.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a25121a0)) = box17503_10_gram159_run8 := by decide +kernel

private def box17503_10_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram159_run8.bind (run row17503Orientation.signs 6 0xa852a2718231218021303210))).map Grid.toRows)
private def box17503_10_gram159_run16 : Option (Grid 11) := box17503_10_gram159_run16Rows.map Grid.ofRows
private theorem box17503_10_gram159_run16_eq : (box17503_10_gram159_run8.bind (run row17503Orientation.signs 6 0xa852a2718231218021303210)) = box17503_10_gram159_run16 := by decide +kernel

private theorem box17503_10_gram159_run : box17503_10_gram157_right.bind (run row17503Orientation.signs 22 0xa852a271823121802130321021a97296927682a592a172a1a25121a051a8a285a980512050a882a590a1a081) = box17503_10_gram159_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa852a271823121802130321021a97296927682a592a172a1a25121a051a8a285a980512050a882a590a1a081 box17503_10_gram159_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a271823121802130321021a97296927682a592a172a1a25121a0 box17503_10_gram159_run8_eq (box17503_10_gram159_run16_eq))

def box17503_10_gram159 : Tree 11 := .close 22 0xa852a271823121802130321021a97296927682a592a172a1a25121a051a8a285a980512050a882a590a1a081
private theorem box17503_10_gram159_checked : box17503_10_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram157_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram159_run (by decide +kernel)

def box17503_10_gram157 : Tree 11 := .split 5 0x619464a997a190a1a041 8 10 (-186420925855644) box17503_10_gram158 box17503_10_gram159
private theorem box17503_10_gram157_checked : box17503_10_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram156_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram157_run box17503_10_gram157_left_eq box17503_10_gram157_right_eq box17503_10_gram158_checked box17503_10_gram159_checked

private def box17503_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram156_right.bind (run row17503Orientation.signs 8 0x21a090a1a341a0414031a98097a190a14381a98091a8718387a184a1a081))).map Grid.toRows)
private def box17503_10_gram160_run0 : Option (Grid 11) := box17503_10_gram160_run0Rows.map Grid.ofRows
private theorem box17503_10_gram160_run0_eq : (box17503_10_gram156_right.bind (run row17503Orientation.signs 8 0x21a090a1a341a0414031a98097a190a14381a98091a8718387a184a1a081)) = box17503_10_gram160_run0 := by decide +kernel

private def box17503_10_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram160_run0.bind (run row17503Orientation.signs 7 0x21a090a1a341a0414031a98097a1))).map Grid.toRows)
private def box17503_10_gram160_run8 : Option (Grid 11) := box17503_10_gram160_run8Rows.map Grid.ofRows
private theorem box17503_10_gram160_run8_eq : (box17503_10_gram160_run0.bind (run row17503Orientation.signs 7 0x21a090a1a341a0414031a98097a1)) = box17503_10_gram160_run8 := by decide +kernel

private theorem box17503_10_gram160_run : box17503_10_gram156_right.bind (run row17503Orientation.signs 15 0x21a090a1a341a0414031a98097a190a14381a98091a8718387a184a1a081) = box17503_10_gram160_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a090a1a341a0414031a98097a190a14381a98091a8718387a184a1a081 box17503_10_gram160_run0_eq (box17503_10_gram160_run8_eq)

private def box17503_10_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram160_run8 0 0 8 10 (-186420925855644) false).map Grid.toRows)
private def box17503_10_gram160_left : Option (Grid 11) := box17503_10_gram160_leftRows.map Grid.ofRows
private theorem box17503_10_gram160_left_eq : splitChild? row17503Orientation.signs box17503_10_gram160_run8 0 0 8 10 (-186420925855644) false = box17503_10_gram160_left := by decide +kernel

private def box17503_10_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram160_run8 0 0 8 10 (-186420925855644) true).map Grid.toRows)
private def box17503_10_gram160_right : Option (Grid 11) := box17503_10_gram160_rightRows.map Grid.ofRows
private theorem box17503_10_gram160_right_eq : splitChild? row17503Orientation.signs box17503_10_gram160_run8 0 0 8 10 (-186420925855644) true = box17503_10_gram160_right := by decide +kernel

private def box17503_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram160_left.bind (run row17503Orientation.signs 8 0x84204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a140a1a081a980))).map Grid.toRows)
private def box17503_10_gram161_run0 : Option (Grid 11) := box17503_10_gram161_run0Rows.map Grid.ofRows
private theorem box17503_10_gram161_run0_eq : (box17503_10_gram160_left.bind (run row17503Orientation.signs 8 0x84204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a140a1a081a980)) = box17503_10_gram161_run0 := by decide +kernel

private def box17503_10_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram161_run0.bind (run row17503Orientation.signs 8 0x84204296927682a597a192a172a1a27142a021a064a991a8))).map Grid.toRows)
private def box17503_10_gram161_run8 : Option (Grid 11) := box17503_10_gram161_run8Rows.map Grid.ofRows
private theorem box17503_10_gram161_run8_eq : (box17503_10_gram161_run0.bind (run row17503Orientation.signs 8 0x84204296927682a597a192a172a1a27142a021a064a991a8)) = box17503_10_gram161_run8 := by decide +kernel

private def box17503_10_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram161_run8.bind (run row17503Orientation.signs 4 0x84204296927682a5))).map Grid.toRows)
private def box17503_10_gram161_run16 : Option (Grid 11) := box17503_10_gram161_run16Rows.map Grid.ofRows
private theorem box17503_10_gram161_run16_eq : (box17503_10_gram161_run8.bind (run row17503Orientation.signs 4 0x84204296927682a5)) = box17503_10_gram161_run16 := by decide +kernel

private theorem box17503_10_gram161_run : box17503_10_gram160_left.bind (run row17503Orientation.signs 20 0x84204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a140a1a081a980) = box17503_10_gram161_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x84204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a140a1a081a980 box17503_10_gram161_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x84204296927682a597a192a172a1a27142a021a064a991a8 box17503_10_gram161_run8_eq (box17503_10_gram161_run16_eq))

def box17503_10_gram161 : Tree 11 := .close 20 0x84204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a140a1a081a980
private theorem box17503_10_gram161_checked : box17503_10_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram160_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram161_run (by decide +kernel)

private def box17503_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram160_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_10_gram162_run0 : Option (Grid 11) := box17503_10_gram162_run0Rows.map Grid.ofRows
private theorem box17503_10_gram162_run0_eq : (box17503_10_gram160_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_10_gram162_run0 := by decide +kernel

private theorem box17503_10_gram162_run : box17503_10_gram160_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_10_gram162_run0 :=
  box17503_10_gram162_run0_eq

private def box17503_10_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram162_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram162_left : Option (Grid 11) := box17503_10_gram162_leftRows.map Grid.ofRows
private theorem box17503_10_gram162_left_eq : splitChild? row17503Orientation.signs box17503_10_gram162_run0 0 0 1 8 (138186364133098) false = box17503_10_gram162_left := by decide +kernel

private def box17503_10_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram162_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram162_right : Option (Grid 11) := box17503_10_gram162_rightRows.map Grid.ofRows
private theorem box17503_10_gram162_right_eq : splitChild? row17503Orientation.signs box17503_10_gram162_run0 0 0 1 8 (138186364133098) true = box17503_10_gram162_right := by decide +kernel

private def box17503_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram162_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a87183518387a1a08190818031))).map Grid.toRows)
private def box17503_10_gram163_run0 : Option (Grid 11) := box17503_10_gram163_run0Rows.map Grid.ofRows
private theorem box17503_10_gram163_run0_eq : (box17503_10_gram162_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a87183518387a1a08190818031)) = box17503_10_gram163_run0 := by decide +kernel

private def box17503_10_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram163_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_10_gram163_run8 : Option (Grid 11) := box17503_10_gram163_run8Rows.map Grid.ofRows
private theorem box17503_10_gram163_run8_eq : (box17503_10_gram163_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_10_gram163_run8 := by decide +kernel

private theorem box17503_10_gram163_run : box17503_10_gram162_left.bind (run row17503Orientation.signs 14 0x927697a192a172a1a25121a0a98051a87183518387a1a08190818031) = box17503_10_gram163_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0a98051a87183518387a1a08190818031 box17503_10_gram163_run0_eq (box17503_10_gram163_run8_eq)

def box17503_10_gram163 : Tree 11 := .close 14 0x927697a192a172a1a25121a0a98051a87183518387a1a08190818031
private theorem box17503_10_gram163_checked : box17503_10_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram162_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram163_run (by decide +kernel)

private def box17503_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram162_right.bind (run row17503Orientation.signs 8 0x802121808230321021a9927697a172a1a25121a0a980512051a850a8718387a1a08190818031))).map Grid.toRows)
private def box17503_10_gram164_run0 : Option (Grid 11) := box17503_10_gram164_run0Rows.map Grid.ofRows
private theorem box17503_10_gram164_run0_eq : (box17503_10_gram162_right.bind (run row17503Orientation.signs 8 0x802121808230321021a9927697a172a1a25121a0a980512051a850a8718387a1a08190818031)) = box17503_10_gram164_run0 := by decide +kernel

private def box17503_10_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram164_run0.bind (run row17503Orientation.signs 8 0x802121808230321021a9927697a172a1a25121a0a980))).map Grid.toRows)
private def box17503_10_gram164_run8 : Option (Grid 11) := box17503_10_gram164_run8Rows.map Grid.ofRows
private theorem box17503_10_gram164_run8_eq : (box17503_10_gram164_run0.bind (run row17503Orientation.signs 8 0x802121808230321021a9927697a172a1a25121a0a980)) = box17503_10_gram164_run8 := by decide +kernel

private def box17503_10_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram164_run8.bind (run row17503Orientation.signs 3 0x802121808230))).map Grid.toRows)
private def box17503_10_gram164_run16 : Option (Grid 11) := box17503_10_gram164_run16Rows.map Grid.ofRows
private theorem box17503_10_gram164_run16_eq : (box17503_10_gram164_run8.bind (run row17503Orientation.signs 3 0x802121808230)) = box17503_10_gram164_run16 := by decide +kernel

private theorem box17503_10_gram164_run : box17503_10_gram162_right.bind (run row17503Orientation.signs 19 0x802121808230321021a9927697a172a1a25121a0a980512051a850a8718387a1a08190818031) = box17503_10_gram164_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x802121808230321021a9927697a172a1a25121a0a980512051a850a8718387a1a08190818031 box17503_10_gram164_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x802121808230321021a9927697a172a1a25121a0a980 box17503_10_gram164_run8_eq (box17503_10_gram164_run16_eq))

def box17503_10_gram164 : Tree 11 := .close 19 0x802121808230321021a9927697a172a1a25121a0a980512051a850a8718387a1a08190818031
private theorem box17503_10_gram164_checked : box17503_10_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram162_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram164_run (by decide +kernel)

def box17503_10_gram162 : Tree 11 := .split 1 0x53a8 1 8 (138186364133098) box17503_10_gram163 box17503_10_gram164
private theorem box17503_10_gram162_checked : box17503_10_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram160_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram162_run box17503_10_gram162_left_eq box17503_10_gram162_right_eq box17503_10_gram163_checked box17503_10_gram164_checked

def box17503_10_gram160 : Tree 11 := .split 15 0x21a090a1a341a0414031a98097a190a14381a98091a8718387a184a1a081 8 10 (-186420925855644) box17503_10_gram161 box17503_10_gram162
private theorem box17503_10_gram160_checked : box17503_10_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram156_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram160_run box17503_10_gram160_left_eq box17503_10_gram160_right_eq box17503_10_gram161_checked box17503_10_gram162_checked

def box17503_10_gram156 : Tree 11 := .split 18 0xa980908190a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031 1 10 (61167687849076) box17503_10_gram157 box17503_10_gram160
private theorem box17503_10_gram156_checked : box17503_10_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram148_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram156_run box17503_10_gram156_left_eq box17503_10_gram156_right_eq box17503_10_gram157_checked box17503_10_gram160_checked

def box17503_10_gram148 : Tree 11 := .split 1 0x84a1 1 8 (126034387028458) box17503_10_gram149 box17503_10_gram156
private theorem box17503_10_gram148_checked : box17503_10_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram147_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram148_run box17503_10_gram148_left_eq box17503_10_gram148_right_eq box17503_10_gram149_checked box17503_10_gram156_checked

private def box17503_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram147_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_10_gram165_run0 : Option (Grid 11) := box17503_10_gram165_run0Rows.map Grid.ofRows
private theorem box17503_10_gram165_run0_eq : (box17503_10_gram147_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_10_gram165_run0 := by decide +kernel

private theorem box17503_10_gram165_run : box17503_10_gram147_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_10_gram165_run0 :=
  box17503_10_gram165_run0_eq

private def box17503_10_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram165_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram165_left : Option (Grid 11) := box17503_10_gram165_leftRows.map Grid.ofRows
private theorem box17503_10_gram165_left_eq : splitChild? row17503Orientation.signs box17503_10_gram165_run0 0 0 1 8 (126034387028458) false = box17503_10_gram165_left := by decide +kernel

private def box17503_10_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram165_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram165_right : Option (Grid 11) := box17503_10_gram165_rightRows.map Grid.ofRows
private theorem box17503_10_gram165_right_eq : splitChild? row17503Orientation.signs box17503_10_gram165_run0 0 0 1 8 (126034387028458) true = box17503_10_gram165_right := by decide +kernel

private def box17503_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram165_left.bind (run row17503Orientation.signs 8 0xa31070a8a081a041904175a851a85183408187318031))).map Grid.toRows)
private def box17503_10_gram166_run0 : Option (Grid 11) := box17503_10_gram166_run0Rows.map Grid.ofRows
private theorem box17503_10_gram166_run0_eq : (box17503_10_gram165_left.bind (run row17503Orientation.signs 8 0xa31070a8a081a041904175a851a85183408187318031)) = box17503_10_gram166_run0 := by decide +kernel

private def box17503_10_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram166_run0.bind (run row17503Orientation.signs 3 0xa31070a8a081))).map Grid.toRows)
private def box17503_10_gram166_run8 : Option (Grid 11) := box17503_10_gram166_run8Rows.map Grid.ofRows
private theorem box17503_10_gram166_run8_eq : (box17503_10_gram166_run0.bind (run row17503Orientation.signs 3 0xa31070a8a081)) = box17503_10_gram166_run8 := by decide +kernel

private theorem box17503_10_gram166_run : box17503_10_gram165_left.bind (run row17503Orientation.signs 11 0xa31070a8a081a041904175a851a85183408187318031) = box17503_10_gram166_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa31070a8a081a041904175a851a85183408187318031 box17503_10_gram166_run0_eq (box17503_10_gram166_run8_eq)

private def box17503_10_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram166_run8 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram166_left : Option (Grid 11) := box17503_10_gram166_leftRows.map Grid.ofRows
private theorem box17503_10_gram166_left_eq : splitChild? row17503Orientation.signs box17503_10_gram166_run8 0 0 1 10 (61167687849076) false = box17503_10_gram166_left := by decide +kernel

private def box17503_10_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram166_run8 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram166_right : Option (Grid 11) := box17503_10_gram166_rightRows.map Grid.ofRows
private theorem box17503_10_gram166_right_eq : splitChild? row17503Orientation.signs box17503_10_gram166_run8 0 0 1 10 (61167687849076) true = box17503_10_gram166_right := by decide +kernel

private def box17503_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram166_left.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a174a182a1a2518731a98074805187918490847183a07387a175a184a170a1a381))).map Grid.toRows)
private def box17503_10_gram167_run0 : Option (Grid 11) := box17503_10_gram167_run0Rows.map Grid.ofRows
private theorem box17503_10_gram167_run0_eq : (box17503_10_gram166_left.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a174a182a1a2518731a98074805187918490847183a07387a175a184a170a1a381)) = box17503_10_gram167_run0 := by decide +kernel

private def box17503_10_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram167_run0.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a174a182a1a2518731a980748051879184))).map Grid.toRows)
private def box17503_10_gram167_run8 : Option (Grid 11) := box17503_10_gram167_run8Rows.map Grid.ofRows
private theorem box17503_10_gram167_run8_eq : (box17503_10_gram167_run0.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a174a182a1a2518731a980748051879184)) = box17503_10_gram167_run8 := by decide +kernel

private def box17503_10_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram167_run8.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a1))).map Grid.toRows)
private def box17503_10_gram167_run16 : Option (Grid 11) := box17503_10_gram167_run16Rows.map Grid.ofRows
private theorem box17503_10_gram167_run16_eq : (box17503_10_gram167_run8.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a1)) = box17503_10_gram167_run16 := by decide +kernel

private def box17503_10_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram167_run16.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a172a1a281))).map Grid.toRows)
private def box17503_10_gram167_run24 : Option (Grid 11) := box17503_10_gram167_run24Rows.map Grid.ofRows
private theorem box17503_10_gram167_run24_eq : (box17503_10_gram167_run16.bind (run row17503Orientation.signs 8 0xa194a97491a2976297a192a172a1a281)) = box17503_10_gram167_run24 := by decide +kernel

private theorem box17503_10_gram167_run : box17503_10_gram166_left.bind (run row17503Orientation.signs 32 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a174a182a1a2518731a98074805187918490847183a07387a175a184a170a1a381) = box17503_10_gram167_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a174a182a1a2518731a98074805187918490847183a07387a175a184a170a1a381 box17503_10_gram167_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a174a182a1a2518731a980748051879184 box17503_10_gram167_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a1 box17503_10_gram167_run16_eq (box17503_10_gram167_run24_eq)))

def box17503_10_gram167 : Tree 11 := .close 32 0xa194a97491a2976297a192a172a1a281a9212180927682a5a285728597a175a174a182a1a2518731a98074805187918490847183a07387a175a184a170a1a381
private theorem box17503_10_gram167_checked : box17503_10_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram166_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram167_run (by decide +kernel)

private def box17503_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram166_right.bind (run row17503Orientation.signs 8 0x75a1a251518750a275a1518775a19041518775a1408187315187718387a175a184a1a081))).map Grid.toRows)
private def box17503_10_gram168_run0 : Option (Grid 11) := box17503_10_gram168_run0Rows.map Grid.ofRows
private theorem box17503_10_gram168_run0_eq : (box17503_10_gram166_right.bind (run row17503Orientation.signs 8 0x75a1a251518750a275a1518775a19041518775a1408187315187718387a175a184a1a081)) = box17503_10_gram168_run0 := by decide +kernel

private def box17503_10_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram168_run0.bind (run row17503Orientation.signs 8 0x75a1a251518750a275a1518775a19041518775a1))).map Grid.toRows)
private def box17503_10_gram168_run8 : Option (Grid 11) := box17503_10_gram168_run8Rows.map Grid.ofRows
private theorem box17503_10_gram168_run8_eq : (box17503_10_gram168_run0.bind (run row17503Orientation.signs 8 0x75a1a251518750a275a1518775a19041518775a1)) = box17503_10_gram168_run8 := by decide +kernel

private def box17503_10_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram168_run8.bind (run row17503Orientation.signs 2 0x75a1a251))).map Grid.toRows)
private def box17503_10_gram168_run16 : Option (Grid 11) := box17503_10_gram168_run16Rows.map Grid.ofRows
private theorem box17503_10_gram168_run16_eq : (box17503_10_gram168_run8.bind (run row17503Orientation.signs 2 0x75a1a251)) = box17503_10_gram168_run16 := by decide +kernel

private theorem box17503_10_gram168_run : box17503_10_gram166_right.bind (run row17503Orientation.signs 18 0x75a1a251518750a275a1518775a19041518775a1408187315187718387a175a184a1a081) = box17503_10_gram168_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x75a1a251518750a275a1518775a19041518775a1408187315187718387a175a184a1a081 box17503_10_gram168_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x75a1a251518750a275a1518775a19041518775a1 box17503_10_gram168_run8_eq (box17503_10_gram168_run16_eq))

private def box17503_10_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram168_run16 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram168_left : Option (Grid 11) := box17503_10_gram168_leftRows.map Grid.ofRows
private theorem box17503_10_gram168_left_eq : splitChild? row17503Orientation.signs box17503_10_gram168_run16 0 0 8 10 (-161370278254331) false = box17503_10_gram168_left := by decide +kernel

private def box17503_10_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram168_run16 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram168_right : Option (Grid 11) := box17503_10_gram168_rightRows.map Grid.ofRows
private theorem box17503_10_gram168_right_eq : splitChild? row17503Orientation.signs box17503_10_gram168_run16 0 0 8 10 (-161370278254331) true = box17503_10_gram168_right := by decide +kernel

private def box17503_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram168_left.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a887a582a591849084a08184a0))).map Grid.toRows)
private def box17503_10_gram169_run0 : Option (Grid 11) := box17503_10_gram169_run0Rows.map Grid.ofRows
private theorem box17503_10_gram169_run0_eq : (box17503_10_gram168_left.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a887a582a591849084a08184a0)) = box17503_10_gram169_run0 := by decide +kernel

private def box17503_10_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram169_run0.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a251a98021802150))).map Grid.toRows)
private def box17503_10_gram169_run8 : Option (Grid 11) := box17503_10_gram169_run8Rows.map Grid.ofRows
private theorem box17503_10_gram169_run8_eq : (box17503_10_gram169_run0.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a251a98021802150)) = box17503_10_gram169_run8 := by decide +kernel

private def box17503_10_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram169_run8.bind (run row17503Orientation.signs 4 0x9276728597a175a1))).map Grid.toRows)
private def box17503_10_gram169_run16 : Option (Grid 11) := box17503_10_gram169_run16Rows.map Grid.ofRows
private theorem box17503_10_gram169_run16_eq : (box17503_10_gram169_run8.bind (run row17503Orientation.signs 4 0x9276728597a175a1)) = box17503_10_gram169_run16 := by decide +kernel

private theorem box17503_10_gram169_run : box17503_10_gram168_left.bind (run row17503Orientation.signs 20 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a887a582a591849084a08184a0) = box17503_10_gram169_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a887a582a591849084a08184a0 box17503_10_gram169_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276728597a175a192a182a1a2818271a251a98021802150 box17503_10_gram169_run8_eq (box17503_10_gram169_run16_eq))

def box17503_10_gram169 : Tree 11 := .close 20 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a887a582a591849084a08184a0
private theorem box17503_10_gram169_checked : box17503_10_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram168_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram169_run (by decide +kernel)

private def box17503_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram168_right.bind (run row17503Orientation.signs 8 0x92767285976292a182a172a19781a281a980218082a5a285918487a182a1))).map Grid.toRows)
private def box17503_10_gram170_run0 : Option (Grid 11) := box17503_10_gram170_run0Rows.map Grid.ofRows
private theorem box17503_10_gram170_run0_eq : (box17503_10_gram168_right.bind (run row17503Orientation.signs 8 0x92767285976292a182a172a19781a281a980218082a5a285918487a182a1)) = box17503_10_gram170_run0 := by decide +kernel

private def box17503_10_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram170_run0.bind (run row17503Orientation.signs 7 0x92767285976292a182a172a19781))).map Grid.toRows)
private def box17503_10_gram170_run8 : Option (Grid 11) := box17503_10_gram170_run8Rows.map Grid.ofRows
private theorem box17503_10_gram170_run8_eq : (box17503_10_gram170_run0.bind (run row17503Orientation.signs 7 0x92767285976292a182a172a19781)) = box17503_10_gram170_run8 := by decide +kernel

private theorem box17503_10_gram170_run : box17503_10_gram168_right.bind (run row17503Orientation.signs 15 0x92767285976292a182a172a19781a281a980218082a5a285918487a182a1) = box17503_10_gram170_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x92767285976292a182a172a19781a281a980218082a5a285918487a182a1 box17503_10_gram170_run0_eq (box17503_10_gram170_run8_eq)

def box17503_10_gram170 : Tree 11 := .close 15 0x92767285976292a182a172a19781a281a980218082a5a285918487a182a1
private theorem box17503_10_gram170_checked : box17503_10_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram168_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram170_run (by decide +kernel)

def box17503_10_gram168 : Tree 11 := .split 18 0x75a1a251518750a275a1518775a19041518775a1408187315187718387a175a184a1a081 8 10 (-161370278254331) box17503_10_gram169 box17503_10_gram170
private theorem box17503_10_gram168_checked : box17503_10_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram166_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram168_run box17503_10_gram168_left_eq box17503_10_gram168_right_eq box17503_10_gram169_checked box17503_10_gram170_checked

def box17503_10_gram166 : Tree 11 := .split 11 0xa31070a8a081a041904175a851a85183408187318031 1 10 (61167687849076) box17503_10_gram167 box17503_10_gram168
private theorem box17503_10_gram166_checked : box17503_10_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram165_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram166_run box17503_10_gram166_left_eq box17503_10_gram166_right_eq box17503_10_gram167_checked box17503_10_gram168_checked

private def box17503_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram165_right.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_10_gram171_run0 : Option (Grid 11) := box17503_10_gram171_run0Rows.map Grid.ofRows
private theorem box17503_10_gram171_run0_eq : (box17503_10_gram165_right.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_10_gram171_run0 := by decide +kernel

private theorem box17503_10_gram171_run : box17503_10_gram165_right.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_10_gram171_run0 :=
  box17503_10_gram171_run0_eq

private def box17503_10_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram171_run0 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram171_left : Option (Grid 11) := box17503_10_gram171_leftRows.map Grid.ofRows
private theorem box17503_10_gram171_left_eq : splitChild? row17503Orientation.signs box17503_10_gram171_run0 0 0 1 10 (61167687849076) false = box17503_10_gram171_left := by decide +kernel

private def box17503_10_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram171_run0 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram171_right : Option (Grid 11) := box17503_10_gram171_rightRows.map Grid.ofRows
private theorem box17503_10_gram171_right_eq : splitChild? row17503Orientation.signs box17503_10_gram171_run0 0 0 1 10 (61167687849076) true = box17503_10_gram171_right := by decide +kernel

private def box17503_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram171_left.bind (run row17503Orientation.signs 8 0x51839083938153a8918484a1a081a341a041))).map Grid.toRows)
private def box17503_10_gram172_run0 : Option (Grid 11) := box17503_10_gram172_run0Rows.map Grid.ofRows
private theorem box17503_10_gram172_run0_eq : (box17503_10_gram171_left.bind (run row17503Orientation.signs 8 0x51839083938153a8918484a1a081a341a041)) = box17503_10_gram172_run0 := by decide +kernel

private def box17503_10_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram172_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_10_gram172_run8 : Option (Grid 11) := box17503_10_gram172_run8Rows.map Grid.ofRows
private theorem box17503_10_gram172_run8_eq : (box17503_10_gram172_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_10_gram172_run8 := by decide +kernel

private theorem box17503_10_gram172_run : box17503_10_gram171_left.bind (run row17503Orientation.signs 9 0x51839083938153a8918484a1a081a341a041) = box17503_10_gram172_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51839083938153a8918484a1a081a341a041 box17503_10_gram172_run0_eq (box17503_10_gram172_run8_eq)

private def box17503_10_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram172_run8 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram172_left : Option (Grid 11) := box17503_10_gram172_leftRows.map Grid.ofRows
private theorem box17503_10_gram172_left_eq : splitChild? row17503Orientation.signs box17503_10_gram172_run8 0 0 8 10 (-161370278254331) false = box17503_10_gram172_left := by decide +kernel

private def box17503_10_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram172_run8 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram172_right : Option (Grid 11) := box17503_10_gram172_rightRows.map Grid.ofRows
private theorem box17503_10_gram172_right_eq : splitChild? row17503Orientation.signs box17503_10_gram172_run8 0 0 8 10 (-161370278254331) true = box17503_10_gram172_right := by decide +kernel

private def box17503_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram172_left.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a251823121802130321021a9927682a597a172a1a251a98051a850a89184908484a190a1a081a980))).map Grid.toRows)
private def box17503_10_gram173_run0 : Option (Grid 11) := box17503_10_gram173_run0Rows.map Grid.ofRows
private theorem box17503_10_gram173_run0_eq : (box17503_10_gram172_left.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a251823121802130321021a9927682a597a172a1a251a98051a850a89184908484a190a1a081a980)) = box17503_10_gram173_run0 := by decide +kernel

private def box17503_10_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram173_run0.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a251823121802130321021a9927682a597a172a1a251a980))).map Grid.toRows)
private def box17503_10_gram173_run8 : Option (Grid 11) := box17503_10_gram173_run8Rows.map Grid.ofRows
private theorem box17503_10_gram173_run8_eq : (box17503_10_gram173_run0.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a251823121802130321021a9927682a597a172a1a251a980)) = box17503_10_gram173_run8 := by decide +kernel

private def box17503_10_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram173_run8.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a251823121802130))).map Grid.toRows)
private def box17503_10_gram173_run16 : Option (Grid 11) := box17503_10_gram173_run16Rows.map Grid.ofRows
private theorem box17503_10_gram173_run16_eq : (box17503_10_gram173_run8.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a251823121802130)) = box17503_10_gram173_run16 := by decide +kernel

private def box17503_10_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram173_run16.bind (run row17503Orientation.signs 1 0x8092))).map Grid.toRows)
private def box17503_10_gram173_run24 : Option (Grid 11) := box17503_10_gram173_run24Rows.map Grid.ofRows
private theorem box17503_10_gram173_run24_eq : (box17503_10_gram173_run16.bind (run row17503Orientation.signs 1 0x8092)) = box17503_10_gram173_run24 := by decide +kernel

private theorem box17503_10_gram173_run : box17503_10_gram172_left.bind (run row17503Orientation.signs 25 0x80929082905292a190a1a251823121802130321021a9927682a597a172a1a251a98051a850a89184908484a190a1a081a980) = box17503_10_gram173_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x80929082905292a190a1a251823121802130321021a9927682a597a172a1a251a98051a850a89184908484a190a1a081a980 box17503_10_gram173_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x80929082905292a190a1a251823121802130321021a9927682a597a172a1a251a980 box17503_10_gram173_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x80929082905292a190a1a251823121802130 box17503_10_gram173_run16_eq (box17503_10_gram173_run24_eq)))

def box17503_10_gram173 : Tree 11 := .close 25 0x80929082905292a190a1a251823121802130321021a9927682a597a172a1a251a98051a850a89184908484a190a1a081a980
private theorem box17503_10_gram173_checked : box17503_10_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram172_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram173_run (by decide +kernel)

private def box17503_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram172_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582a021a0a980904397a175a14381a251a98051a884a1a381a081))).map Grid.toRows)
private def box17503_10_gram174_run0 : Option (Grid 11) := box17503_10_gram174_run0Rows.map Grid.ofRows
private theorem box17503_10_gram174_run0_eq : (box17503_10_gram172_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582a021a0a980904397a175a14381a251a98051a884a1a381a081)) = box17503_10_gram174_run0 := by decide +kernel

private def box17503_10_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram174_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582a021a0a980904397a1))).map Grid.toRows)
private def box17503_10_gram174_run8 : Option (Grid 11) := box17503_10_gram174_run8Rows.map Grid.ofRows
private theorem box17503_10_gram174_run8_eq : (box17503_10_gram174_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582a021a0a980904397a1)) = box17503_10_gram174_run8 := by decide +kernel

private def box17503_10_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram174_run8.bind (run row17503Orientation.signs 4 0x321021a932a89276))).map Grid.toRows)
private def box17503_10_gram174_run16 : Option (Grid 11) := box17503_10_gram174_run16Rows.map Grid.ofRows
private theorem box17503_10_gram174_run16_eq : (box17503_10_gram174_run8.bind (run row17503Orientation.signs 4 0x321021a932a89276)) = box17503_10_gram174_run16 := by decide +kernel

private theorem box17503_10_gram174_run : box17503_10_gram172_right.bind (run row17503Orientation.signs 20 0x321021a932a8927682a572a5a28582a021a0a980904397a175a14381a251a98051a884a1a381a081) = box17503_10_gram174_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321021a932a8927682a572a5a28582a021a0a980904397a175a14381a251a98051a884a1a381a081 box17503_10_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a8927682a572a5a28582a021a0a980904397a1 box17503_10_gram174_run8_eq (box17503_10_gram174_run16_eq))

def box17503_10_gram174 : Tree 11 := .close 20 0x321021a932a8927682a572a5a28582a021a0a980904397a175a14381a251a98051a884a1a381a081
private theorem box17503_10_gram174_checked : box17503_10_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram172_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram174_run (by decide +kernel)

def box17503_10_gram172 : Tree 11 := .split 9 0x51839083938153a8918484a1a081a341a041 8 10 (-161370278254331) box17503_10_gram173 box17503_10_gram174
private theorem box17503_10_gram172_checked : box17503_10_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram171_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram172_run box17503_10_gram172_left_eq box17503_10_gram172_right_eq box17503_10_gram173_checked box17503_10_gram174_checked

private def box17503_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram171_right.bind (run row17503Orientation.signs 8 0x518353a8a381a341a041403190839381438184a1a371))).map Grid.toRows)
private def box17503_10_gram175_run0 : Option (Grid 11) := box17503_10_gram175_run0Rows.map Grid.ofRows
private theorem box17503_10_gram175_run0_eq : (box17503_10_gram171_right.bind (run row17503Orientation.signs 8 0x518353a8a381a341a041403190839381438184a1a371)) = box17503_10_gram175_run0 := by decide +kernel

private def box17503_10_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram175_run0.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_10_gram175_run8 : Option (Grid 11) := box17503_10_gram175_run8Rows.map Grid.ofRows
private theorem box17503_10_gram175_run8_eq : (box17503_10_gram175_run0.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_10_gram175_run8 := by decide +kernel

private theorem box17503_10_gram175_run : box17503_10_gram171_right.bind (run row17503Orientation.signs 11 0x518353a8a381a341a041403190839381438184a1a371) = box17503_10_gram175_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x518353a8a381a341a041403190839381438184a1a371 box17503_10_gram175_run0_eq (box17503_10_gram175_run8_eq)

private def box17503_10_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram175_run8 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram175_left : Option (Grid 11) := box17503_10_gram175_leftRows.map Grid.ofRows
private theorem box17503_10_gram175_left_eq : splitChild? row17503Orientation.signs box17503_10_gram175_run8 0 0 8 10 (-161370278254331) false = box17503_10_gram175_left := by decide +kernel

private def box17503_10_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram175_run8 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram175_right : Option (Grid 11) := box17503_10_gram175_rightRows.map Grid.ofRows
private theorem box17503_10_gram175_right_eq : splitChild? row17503Orientation.signs box17503_10_gram175_run8 0 0 8 10 (-161370278254331) true = box17503_10_gram175_right := by decide +kernel

private def box17503_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram175_left.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a99276a251725121a082a597a175a1a251a98051a890a1512050a8918484a1a981a081))).map Grid.toRows)
private def box17503_10_gram176_run0 : Option (Grid 11) := box17503_10_gram176_run0Rows.map Grid.ofRows
private theorem box17503_10_gram176_run0_eq : (box17503_10_gram175_left.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a99276a251725121a082a597a175a1a251a98051a890a1512050a8918484a1a981a081)) = box17503_10_gram176_run0 := by decide +kernel

private def box17503_10_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram176_run0.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a99276a251725121a082a597a175a1a251a980))).map Grid.toRows)
private def box17503_10_gram176_run8 : Option (Grid 11) := box17503_10_gram176_run8Rows.map Grid.ofRows
private theorem box17503_10_gram176_run8_eq : (box17503_10_gram176_run0.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a99276a251725121a082a597a175a1a251a980)) = box17503_10_gram176_run8 := by decide +kernel

private def box17503_10_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram176_run8.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a99276))).map Grid.toRows)
private def box17503_10_gram176_run16 : Option (Grid 11) := box17503_10_gram176_run16Rows.map Grid.ofRows
private theorem box17503_10_gram176_run16_eq : (box17503_10_gram176_run8.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a99276)) = box17503_10_gram176_run16 := by decide +kernel

private def box17503_10_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram176_run16.bind (run row17503Orientation.signs 1 0x8132))).map Grid.toRows)
private def box17503_10_gram176_run24 : Option (Grid 11) := box17503_10_gram176_run24Rows.map Grid.ofRows
private theorem box17503_10_gram176_run24_eq : (box17503_10_gram176_run16.bind (run row17503Orientation.signs 1 0x8132)) = box17503_10_gram176_run24 := by decide +kernel

private theorem box17503_10_gram176_run : box17503_10_gram175_left.bind (run row17503Orientation.signs 25 0x813232818231218082302130321021a99276a251725121a082a597a175a1a251a98051a890a1512050a8918484a1a981a081) = box17503_10_gram176_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x813232818231218082302130321021a99276a251725121a082a597a175a1a251a98051a890a1512050a8918484a1a981a081 box17503_10_gram176_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x813232818231218082302130321021a99276a251725121a082a597a175a1a251a980 box17503_10_gram176_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x813232818231218082302130321021a99276 box17503_10_gram176_run16_eq (box17503_10_gram176_run24_eq)))

def box17503_10_gram176 : Tree 11 := .close 25 0x813232818231218082302130321021a99276a251725121a082a597a175a1a251a98051a890a1512050a8918484a1a981a081
private theorem box17503_10_gram176_checked : box17503_10_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram175_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram176_run (by decide +kernel)

private def box17503_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram175_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28582a097a1a25121a0a98075a1a25151a89184a081))).map Grid.toRows)
private def box17503_10_gram177_run0 : Option (Grid 11) := box17503_10_gram177_run0Rows.map Grid.ofRows
private theorem box17503_10_gram177_run0_eq : (box17503_10_gram175_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28582a097a1a25121a0a98075a1a25151a89184a081)) = box17503_10_gram177_run0 := by decide +kernel

private def box17503_10_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram177_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28582a097a1))).map Grid.toRows)
private def box17503_10_gram177_run8 : Option (Grid 11) := box17503_10_gram177_run8Rows.map Grid.ofRows
private theorem box17503_10_gram177_run8_eq : (box17503_10_gram177_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28582a097a1)) = box17503_10_gram177_run8 := by decide +kernel

private def box17503_10_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram177_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_10_gram177_run16 : Option (Grid 11) := box17503_10_gram177_run16Rows.map Grid.ofRows
private theorem box17503_10_gram177_run16_eq : (box17503_10_gram177_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_10_gram177_run16 := by decide +kernel

private theorem box17503_10_gram177_run : box17503_10_gram175_right.bind (run row17503Orientation.signs 17 0x312021a932a8927682a572a5a28582a097a1a25121a0a98075a1a25151a89184a081) = box17503_10_gram177_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312021a932a8927682a572a5a28582a097a1a25121a0a98075a1a25151a89184a081 box17503_10_gram177_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a932a8927682a572a5a28582a097a1 box17503_10_gram177_run8_eq (box17503_10_gram177_run16_eq))

def box17503_10_gram177 : Tree 11 := .close 17 0x312021a932a8927682a572a5a28582a097a1a25121a0a98075a1a25151a89184a081
private theorem box17503_10_gram177_checked : box17503_10_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram175_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram177_run (by decide +kernel)

def box17503_10_gram175 : Tree 11 := .split 11 0x518353a8a381a341a041403190839381438184a1a371 8 10 (-161370278254331) box17503_10_gram176 box17503_10_gram177
private theorem box17503_10_gram175_checked : box17503_10_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram171_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram175_run box17503_10_gram175_left_eq box17503_10_gram175_right_eq box17503_10_gram176_checked box17503_10_gram177_checked

def box17503_10_gram171 : Tree 11 := .split 4 0x4031438184a18031 1 10 (61167687849076) box17503_10_gram172 box17503_10_gram175
private theorem box17503_10_gram171_checked : box17503_10_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram165_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram171_run box17503_10_gram171_left_eq box17503_10_gram171_right_eq box17503_10_gram172_checked box17503_10_gram175_checked

def box17503_10_gram165 : Tree 11 := .split 1 0x53a8 1 8 (126034387028458) box17503_10_gram166 box17503_10_gram171
private theorem box17503_10_gram165_checked : box17503_10_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram147_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram165_run box17503_10_gram165_left_eq box17503_10_gram165_right_eq box17503_10_gram166_checked box17503_10_gram171_checked

def box17503_10_gram147 : Tree 11 := .split 0 0x0 8 10 (-173895602054987) box17503_10_gram148 box17503_10_gram165
theorem box17503_10_gram147_checked : box17503_10_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram146_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram147_run box17503_10_gram147_left_eq box17503_10_gram147_right_eq box17503_10_gram148_checked box17503_10_gram165_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
